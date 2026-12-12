#
# Gramps - a GTK+/GNOME based genealogy program
#
# Copyright (C) 2010      Jakim Friant
#
# This program is free software; you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation; either version 2 of the License, or
# (at your option) any later version.
#
# This program is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program; if not, write to the Free Software
# Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA.
#

# $Id$

"""Reports/Graphical Reports/Pedigree Chart"""

# Based in part on the following ancestry charts:
# http://www.kbyu.org/ancestors
# http://www.legacyfamilytree.com/_images/GVPedChrt.gif

#------------------------------------------------------------------------
#
# standard python modules
#
#------------------------------------------------------------------------
from collections import deque

#------------------------------------------------------------------------
#
# gramps modules
#
#------------------------------------------------------------------------
from gramps.gen.display.name import displayer as name_displayer
from gramps.gen.display.place import displayer as place_displayer
from gramps.gen.utils.symbols import Symbols
from gramps.gen.utils.db import (
    get_birth_or_fallback,
    get_death_or_fallback,
    get_marriage_or_fallback,
)
import gramps.gen.datehandler
from gramps.gen.lib import ChildRefType, EventType
from gramps.gen.plug import docgen
from gramps.gen.plug.report import Report, MenuReportOptions
from gramps.gen.plug.docgen import fontscale, IndexMark, INDEX_TYPE_TOC
from gramps.gen.plug.menu import BooleanOption, NumberOption, PersonOption
from gramps.gen.plug.report.utils import pt2cm, cm2pt
from gramps.gen.errors import ReportError
from gramps.gen.const import GRAMPS_LOCALE as glocale
try:
    _trans = glocale.get_addon_translator(__file__)
except ValueError:
    _trans = glocale.translation
_ = _trans.gettext

import _matrixops as np

# TODO: configurable page generation ?
_LINKS_BEGIN = 8
_PEOPLE_PER_PAGE = 15
_MIN_PERSON_LIMIT = 1
_GENERATIONS_PER_PAGE = 4
_MAX_INDEX_PER_PAGE = 2**_GENERATIONS_PER_PAGE
_MAX_PAGES = 1000
_PLACEHOLDER = ''
_OUTPUT_FORMATS = {"pdf": True, "ps": True}
_ARROW = np.matrix([[-0.5 ,  0.55],
                    [ 0.0 ,  0.55],
                    [ 0.0 ,  0.75],
                    [ 0.5 ,  0.25],
                    [ 0.0 , -0.25],
                    [ 0.0 , -0.05],
                    [-0.5 , -0.05],
                    [-0.5 ,  0.55]])
_FLIPPED_ARROW = _ARROW * np.matrix([[-1, 0], [0, 1]])
_SOURCE_ARROW_OFFSET = 2 # cm
_LINE_X_OFFSET = 1 # cm
_GUTTER_SIZE = 0.25 # cm

def PageCounter(initial_value=0):
    """A generator to return sequential page numbers."""
    v = initial_value
    while v < initial_value + _MAX_PAGES:
        yield v
        v += 1

#------------------------------------------------------------------------
#
# PageLinks class
#
#------------------------------------------------------------------------
class PageLinks:
    """
    Manages a two-way index for the person handle and a corresponding page link
    that lists the index where this person's tree resumes.

    """
    def __init__(self, depth, max_generations):
        """
        Create the indexes for each person handle and page link.

        depth: used to track the number of subsequent pages to determine when
               we reach the generation limit.

        """
        self._index_by_handle = dict()
        self._index_by_page = dict()
        self._pages_to_generate = dict()
        self.depth = depth
        self.gen_limit = max_generations - (depth * _GENERATIONS_PER_PAGE)

    def add(self, person_handle, current_page, link_to_page, queue_page=True):
        """
        Add a new person and page link to the set of indexes.

        queue_page: True if a new page must be generated for link_to_page,
                    False if linking to an already scheduled/printed page.

        """
        self._index_by_handle[person_handle] = (current_page, link_to_page)
        self._index_by_page[link_to_page] = person_handle
        if queue_page:
            self._pages_to_generate[link_to_page] = person_handle

    def __str__(self):
        """Return a string with the person handles sorted by page order."""
        links_out = self.handlesByPage()
        return repr(links_out)

    def empty(self):
        """Return true if the length of the primary index is 0."""
        return len(self._index_by_handle) > 0

    def handlesByPage(self):
        """Return a list of person handles that require new pages, in page order."""
        return [self._pages_to_generate[k] for k in sorted(self._pages_to_generate.keys())]

    def getHandle(self, page):
        """Return a person handle for the given page number."""
        return self._index_by_page[page]

    def getSourcePage(self, p_handle):
        """Return the source page number for the given handle."""
        return self._index_by_handle[p_handle][0]

    def getSource(self, p_handle):
        """Return a string with the page number for the given person handle."""
        if p_handle in self._index_by_handle:
            source_text = str(self._index_by_handle[p_handle][0])
        else:
            source_text = ""
        return source_text

    def getLinkPage(self, p_handle):
        """Return the page number that this person handle is linked to"""
        return self._index_by_handle[p_handle][1]

    def getLink(self, p_handle):
        """Return a string with the link page number if the page limit has not been reached"""
        if self.gen_limit > _MIN_PERSON_LIMIT and p_handle in self._index_by_handle:
            link_text = str(self._index_by_handle[p_handle][1])
        else:
            link_text = ""
        return link_text

#------------------------------------------------------------------------
#
# PersonBox class
#
#------------------------------------------------------------------------
class PersonBox:
    """Represents an entry on the pedigree chart"""
    def __init__(self, index, person_handle, report, page_link = None, family_handle = None):
        """Initialize the class members.

        index - the person's place in the chart (1-15)
        person_handle - the database identifier for this person
        report - a reference to the report object (used to find page dimensions)
        page_link - NOT USED
        family_handle - the database identifier for the person's family

        """
        self.index = index
        self.person_handle = person_handle
        self.report = report
        self.page_link = page_link
        self.family_handle = family_handle

        self.title_style = 'PC-box_title' if _OUTPUT_FORMATS.get(report.format_name) else 'PC-box'
        self.content_style = 'PC-box'

        self.relationship_style = 'PC-line'

        self.person = None

        self.name = self.content = None
        self.box_height = None

    def getPersonRecord(self):
        """Return the person record using report-level cache."""
        if self.person is None:
            cache = self.report.person_cache
            if self.person_handle not in cache:
                cache[self.person_handle] = self.report.database.get_person_from_handle(
                    self.person_handle
                )
            self.person = cache[self.person_handle]
        return self.person

    def familyContinues(self, get_parents_handle):
        """Return true if this person has a primary family with at least a father or a mother"""
        family_handle = self.getPersonRecord().get_main_parents_family_handle()
        father_handle = mother_handle = None
        if family_handle:
            father_handle, mother_handle = get_parents_handle(family_handle)
        return family_handle is not None and (father_handle is not None or mother_handle is not None)

    def _getName(self):
        """Return the name formatted according to the user preferences.

        The length of the name is checked, and it will be trimmed if necessary.

        """
        name = name_displayer.display(self.person)
        if len(name) * 0.25 < self.report.max_box_size:
            return name
        width = cm2pt(self.report.max_box_size)
        return fontscale.string_trim(self.report.get_font(self.title_style), name, width)

    def _getDateAndPlace(self, event):
        date = place = None
        if event is not None:
            date = gramps.gen.datehandler.get_date(event)
            place_handle = event.get_place_handle()
            if place_handle:
                place = place_displayer.display_event(self.report.database, event)
        return date, place

    def _makeContent(self, prefix, date, place):
        """Return a string formatted according to the user preferences.

        The length of the text is checked, and it will be trimmed if necessary.

        """
        separator1 = ' ' if date is not None or place is not None else ''
        separator2 = ' ' if date is not None and place is not None else ''
        text = prefix + separator1 + (date or _PLACEHOLDER) + separator2 + (place or _PLACEHOLDER)
        if len(text) * 0.25 < self.report.max_box_size:
            return text
        width = cm2pt(self.report.max_box_size)
        return fontscale.string_trim(self.report.get_font(self.content_style), text, width)

    def getInformation(self, refresh=False):
        """Return a tuple with the name and content for this person.

        refresh - don't reuse cached information, re-read from the database
        """
        if self.name is None or self.content is None or refresh:
            cache_key = (self.person_handle, self.family_handle, self.isMother())
            if not refresh and cache_key in self.report.info_cache:
                self.name, self.content = self.report.info_cache[cache_key]
                return self.name, self.content

            person = self.getPersonRecord()
            if person is None:
                return "ERROR", ""

            self.name = self._getName()
            db = self.report.database
            syms = self.report.event_symbols

            b_evt = get_birth_or_fallback(db, person)
            date, place = self._getDateAndPlace(b_evt)
            birth_sym = (
                syms.get(int(b_evt.get_type()), syms[EventType.BIRTH])
                if b_evt is not None
                else syms[EventType.BIRTH]
            )
            self.content = self._makeContent(birth_sym, date, place)

            if not self.isMother():
                # Note: we don't repeat this information for the mother
                # Check for a marriage event
                m_evt = None
                if self.family_handle is not None:
                    family = db.get_family_from_handle(self.family_handle)
                    if family:
                        m_evt = get_marriage_or_fallback(db, family)
                date, place = self._getDateAndPlace(m_evt)
                self.content += "\n" + self._makeContent(
                    syms[EventType.MARRIAGE], date, place
                )

            d_evt = get_death_or_fallback(db, person)
            date, place = self._getDateAndPlace(d_evt)
            death_sym = (
                syms.get(int(d_evt.get_type()), syms[EventType.DEATH])
                if d_evt is not None
                else syms[EventType.DEATH]
            )
            self.content += "\n" + self._makeContent(death_sym, date, place)

            self.report.info_cache[cache_key] = (self.name, self.content)

        return self.name, self.content

    def getPos(self):
        """Return precalculated coordinates that are determined by the person's index"""
        # person's index determines which box they occupy on the page
        if self.index in self.report.coordinates:
            coord = self.report.coordinates[self.index]
        else:
            coord = None
        return coord

    def getSize(self, style, text):
        """
        Return a tuple with the height and width this person will occupy on the page
        """
        w = self.report.max_box_size
        lines = len(text.split("\n"))
        h = self.report.get_font_height(style) * 1.4 * lines
        return (w, h)

    def getDescendant(self):
        """
        Return the index of this person's descendant (one level up).
        """
        if self.isMother():
            descendant_index = (self.index - 1) / 2
        else:
            descendant_index = self.index / 2
        return descendant_index

    def isMother(self):
        """Return true if the previously generated index number is odd.

        Used to determine which way to draw lines and how to get back
        to the descendant.

        """
        result = self.index % 2 != 0
        return result

    def getRelationshipStyle(self, descendant_handle):
        """Returns a line style based on the birth status of this person.

        The check for birth status is based on the code from the
        GraphView add-on.
        """
        rel_style = 'PC-line'
        if self.person is None:
            return rel_style
        rel = None
        for family_handle in self.person.get_family_handle_list():
            family = self.report.database.get_family_from_handle(family_handle)
            for child_ref in family.get_child_ref_list():
                if child_ref.ref == descendant_handle:
                    if self.isMother():
                        rel = child_ref.mrel
                    else:
                        rel = child_ref.frel
                    break
        if rel is not None:
            if rel != ChildRefType.BIRTH:
                rel_style = 'PC-adopted_line'
        return rel_style

#------------------------------------------------------------------------
#
# PedigreeChart report
#
#------------------------------------------------------------------------
class PedigreeChart(Report):
    """Create an ancestor tree suitable for printing"""

    def __init__(self, database, options, user):
        """
        Initialize the report class.

        database        - the GRAMPS database instance
        options         - instance of the Options class for this report
        user            - a gramps.gen.user.User() instance

        """

        Report.__init__(self, database, options, user)

        menu = options.menu

        # BUG: somehow when calculating if we've reached the max
        # generations limit the report is stopping at one generation
        # before the max requested, so I'm bumping this up by one to
        # compensate until I find where the calculation is wrong.
        self.max_generations = menu.get_option_by_name('maxgen').get_value() + 1

        self.person_cache = {}
        self._family_parents_cache = {}
        self.info_cache = {}
        self._font_cache = {}
        self._font_height_cache = {}

        pid = menu.get_option_by_name('pid').get_value()
        self.center_person = database.get_person_from_gramps_id(pid)
        if self.center_person is None:
            raise ReportError(_("Person %s is not in the Database") % pid )

        self.show_parent_tags = menu.get_option_by_name('showcaptions').get_value()
        self.show_footer = menu.get_option_by_name('showfooter').get_value()

        # These now get calculated when the report is generated
        self.parent_tag_len = 0
        self.parent_tag_height = 0

        name = name_displayer.display_formal(self.center_person)
        self.title = _("Pedigree Chart for %s") % name

        self.map = {}
        self.page_number = PageCounter(1)
        self.page_link_counter = PageCounter(2)
        self.generation_index = 1

        # Deduplication tracking for pedigree collapse (shared ancestors):
        # printed_pages maps person_handle -> (assigned_page_num, gen_limit_used)
        # source_pages maps target_page_num -> list of source page numbers linking to it
        self.printed_pages = {}
        self.source_pages = {}

        page_width = self.doc.get_usable_width()
        page_height = self.doc.get_usable_height()

        self.columns = [_GUTTER_SIZE,
            page_width *  6 / 40,
            page_width * 12 / 40,
            page_width * 25 / 40,
            page_width * 32 / 40
            ]

        self.format_name = options.handler.format_name
        self.source_arrow_link_x = 0.3 if self.format_name == "odt" else 0.5

        # The third column (index 2) has the smallest space available, so I
        # base the box sizes on it.
        self.max_box_size = self.columns[3] - self.columns[2] - _GUTTER_SIZE

        self.coordinates = { 1: (self.columns[0], page_height * 32 / 64),
                        # second generation
                        2: (self.columns[1], page_height * 16 / 64),
                        3: (self.columns[1], page_height * 48 / 64),
                        # third generation
                        4: (self.columns[2], page_height * 8 / 64),
                        5: (self.columns[2], page_height * 24 / 64),
                        6: (self.columns[2], page_height * 40 / 64),
                        7: (self.columns[2], page_height * 56 / 64),
                        # fourth generation
                        8: (self.columns[3], page_height * 4 / 64),    #  3/64
                        9: (self.columns[3], page_height * 13 / 64),   # 15/64
                        10: (self.columns[3], page_height * 20 / 64),  # 20/64
                        11: (self.columns[3], page_height * 28 / 64),  # 30
                        12: (self.columns[3], page_height * 36 / 64),  # 35
                        13: (self.columns[3], page_height * 45 / 64),  # 47
                        14: (self.columns[3], page_height * 52 / 64),  # 51
                        15: (self.columns[3], page_height * 60 / 64)   # 60
        }

        self._prepare_symbols()

    def _prepare_symbols(self):
        symbols = Symbols()
        get_symbol_fallback = symbols.get_symbol_fallback
        baptism_sym = get_symbol_fallback(symbols.SYMBOL_BAPTISM)
        self.event_symbols = {
            EventType.BIRTH: get_symbol_fallback(symbols.SYMBOL_BIRTH),
            EventType.BAPTISM: baptism_sym,
            EventType.CHRISTEN: baptism_sym,
            EventType.MARRIAGE: get_symbol_fallback(symbols.SYMBOL_MARRIAGE),
            EventType.DEATH: symbols.get_death_symbol_fallback(
                symbols.DEATH_SYMBOL_LATIN_CROSS
            ),
            EventType.BURIAL: get_symbol_fallback(symbols.SYMBOL_BURIED),
            EventType.CREMATION: get_symbol_fallback(symbols.SYMBOL_CREMATED),
        }

    def _record_source_page(self, target_page, source_page):
        """Record that source_page has an outgoing link to target_page."""
        if target_page not in self.source_pages:
            self.source_pages[target_page] = []
        if source_page not in self.source_pages[target_page]:
            self.source_pages[target_page].append(source_page)

    def write_report(self):
        """
        Create the report for the selected person in two passes:
          1) Plan all pages and collect every forward/backward page link.
          2) Render each planned page with complete source-page back-arrows.
        """
        # Calculate the base size for locating each set of parents on the page
        self.parent_tag_len = pt2cm(self.doc.string_width(self.get_font('PC-box'), _("Mother")))
        self.parent_tag_height = self.get_font_height('PC-box')

        self.printed_pages = {}
        self.source_pages = {}
        self.page_number = PageCounter(1)
        self.page_link_counter = PageCounter(2)

        try:
            center_handle = self.center_person.get_handle()
            self.printed_pages[center_handle] = (1, self.max_generations)

            # Pass 1: Discover all pages and populate self.source_pages completely
            planned_pages = []
            page_queue = deque([(center_handle, 0)])
            while len(page_queue) > 0:
                person_handle, depth = page_queue.popleft()
                page_spec = self._plan_page(person_handle, depth)
                if page_spec is not None:
                    planned_pages.append(page_spec)
                    for next_handle in page_spec["page_links"].handlesByPage():
                        page_queue.append((next_handle, depth + 1))

            # Pass 2: Render all pages with a single smooth 0% -> 100% progress bar
            self._user.begin_progress(
                _("Pedigree Chart"),
                _("Generating %d pages...") % len(planned_pages),
                len(planned_pages),
            )
            try:
                for page_spec in planned_pages:
                    self._render_page(page_spec)
                    self._user.step_progress()
            finally:
                self._user.end_progress()
        finally:
            self.person_cache.clear()
            self._family_parents_cache.clear()
            self.info_cache.clear()
            self._font_cache.clear()
            self._font_height_cache.clear()

    def _plan_page(self, person_handle, depth=0):
        """Plan a single page's tree and outgoing links without drawing."""
        current_page = next(self.page_number)
        self.map = {}
        gen_limit = self.max_generations - (depth * _GENERATIONS_PER_PAGE)
        self._get_parents(person_handle, 1, gen_limit)

        page_links = PageLinks(depth + 1, self.max_generations)
        next_gen_limit = page_links.gen_limit

        # we only want to print the page if it shows more than one person
        if gen_limit <= _MIN_PERSON_LIMIT:
            return None


        # create links to subsequent pages, if we haven't reached the generation limit
        # TODO: clickable page links for PDF document ?
        if next_gen_limit > _MIN_PERSON_LIMIT:
            for i in range(_LINKS_BEGIN, _PEOPLE_PER_PAGE + 1):
                if i in self.map:
                    p_handle = self.map[i].person_handle
                    if self.map[i].familyContinues(self.get_parents_handle):
                        existing = self.printed_pages.get(p_handle)
                        if existing is not None and existing[1] >= next_gen_limit:
                            target_page = existing[0]
                            page_links.add(p_handle, current_page, target_page, queue_page=False)
                            self._record_source_page(target_page, current_page)
                        else:
                            target_page = next(self.page_link_counter)
                            self.printed_pages[p_handle] = (target_page, next_gen_limit)
                            page_links.add(p_handle, current_page, target_page, queue_page=True)
                            self._record_source_page(target_page, current_page)

        return {
            "current_page": current_page,
            "map": self.map,
            "page_links": page_links,
        }

    def _render_page(self, page_spec):
        """Render a planned page to the document."""
        current_page = page_spec["current_page"]
        self.map = page_spec["map"]
        page_links = page_spec["page_links"]

        self.doc.start_page()
        if current_page == 1:
            mark = IndexMark(self.title, INDEX_TYPE_TOC, 1)
            self.doc.center_text('PC-title', self.title,
                                 self.doc.get_usable_width() / 2, 0, mark=mark)
        else:
            self.doc.center_text('PC-title', self.title,
                                 self.doc.get_usable_width() / 2, 0)

        # Print links back to all source pages that point to current_page
        all_sources = sorted(self.source_pages.get(current_page, []))
        if all_sources:
            source_text = ", ".join(str(p) for p in all_sources)
            self._draw_source_arrow(source_text)

        is_format_valid = _OUTPUT_FORMATS.get(self.format_name)
        for index in sorted(self.map.keys()):
            person_box = self.map[index]
            (x, y) = person_box.getPos()
            h = None

            # TODO: somehow extend this to all output formats allowing distinct style for names line
            if is_format_valid:
                person_name, person_content = person_box.getInformation()
                title_style, content_style = person_box.title_style, person_box.content_style

                (tw, th) = person_box.getSize(title_style, person_name)
                (w, h) = person_box.getSize(content_style, person_content)
                h = th + h

                self.doc.draw_box(content_style, '', x, y, w, h)
                self.doc.draw_text(title_style, person_name, x + 0.1, y + 0.07)
                self.doc.draw_text(content_style, person_content, x + 0.2, y + th + 0.06)
            else:
                person_name, person_content = person_box.getInformation()
                content_style = person_box.content_style

                text = person_name + "\n" + person_content
                (w, h) = person_box.getSize(content_style, text)

                self.doc.draw_box(content_style, text, x, y, w, h)

            person_box.box_height = h

            link_text = page_links.getLink(person_box.person_handle)
            if link_text != "":
                self._draw_link_arrow(link_text, y, h)

            if x > self.columns[0]:
                descendant = self.map[person_box.getDescendant()]
                (dx, dy) = descendant.getPos()
                dh = descendant.box_height
                if dh is None:
                    descendant_name, descendant_content = descendant.getInformation()
                    if is_format_valid:
                        (dtw, dth) = descendant.getSize(descendant.title_style, descendant_name)
                        (dw, dh) = descendant.getSize(descendant.content_style, descendant_content)
                        dh = dth + dh
                    else:
                        text = descendant_name + "\n" + descendant_content
                        (dw, dh) = descendant.getSize(descendant.content_style, text)

                x1 = x
                y1 = y + h / 2
                x2 = dx + _LINE_X_OFFSET
                if person_box.isMother():
                    y2 = dy + dh
                else:
                    y2 = dy

                line_style = person_box.getRelationshipStyle(descendant.person_handle)
                self.doc.draw_line(line_style, x1, y1, x2, y1)
                self.doc.draw_line(line_style, x2, y2, x2, y1)

                if self.show_parent_tags:
                    if person_box.isMother():
                        tx = x - self.parent_tag_len
                        ty = y + (self.parent_tag_height * 3)
                        self.doc.draw_text('PC-caption', _('Mother'), tx, ty)
                    else:
                        tx = x - self.parent_tag_len
                        self.doc.draw_text('PC-caption', _('Father'), tx, y)

        if self.show_footer:
            footer = _("Page %d") % current_page
            footer_top = self.doc.get_usable_height() - self.get_font_height('PC-box') * 1.2
            self.doc.draw_text('PC-box', footer, 0, footer_top)

        self.doc.end_page()

    def get_parents_handle(self, family_handle):
        """Return (father_handle, mother_handle) with in-memory caching."""
        if family_handle not in self._family_parents_cache:
            family = self.database.get_family_from_handle(family_handle)
            self._family_parents_cache[family_handle] = (
                family.get_father_handle(),
                family.get_mother_handle(),
            )
        return self._family_parents_cache[family_handle]

    def _get_parents(self, person_handle, index, gen_limit, person_relationship=None):
        """
        Generate a list of the person's parents and their parents
        recursively up to max_generations.

        person_handle: the center person
        index: the current index position of this person
        gen_limit: maximum number of generations for this page
        person_relationship: the family_handle that connects this person their spouse (used to get the marriage event for this person)

        This function is based on AncestorTree.apply_filter().

        """
        if (not person_handle) or (index >= _MAX_INDEX_PER_PAGE) or (index >= 2**gen_limit):
            return

        self.map[index] = PersonBox(index, person_handle, self, family_handle=person_relationship)

        person = self.map[index].getPersonRecord()
        family_handle = person.get_main_parents_family_handle()
        if family_handle:
            father_handle, mother_handle = self.get_parents_handle(family_handle)
            self._get_parents(father_handle, index * 2, gen_limit, family_handle)
            self._get_parents(mother_handle, index * 2 + 1, gen_limit, family_handle)

    # helper function from FamilyTree by Reinhard Mueller
    def get_font_height(self, style_name):
        if style_name not in self._font_height_cache:
            self._font_height_cache[style_name] = pt2cm(self.get_font(style_name).get_size())
        return self._font_height_cache[style_name]

    # helper function from FamilyTree by Reinhard Mueller
    def get_font(self, style_name):
        """Return cached FontStyle object to avoid repeated stylesheet lookups."""
        if style_name not in self._font_cache:
            style_sheet = self.doc.get_style_sheet()
            draw_style = style_sheet.get_draw_style(style_name)
            paragraph_style_name = draw_style.get_paragraph_style()
            paragraph_style = style_sheet.get_paragraph_style(paragraph_style_name)
            self._font_cache[style_name] = paragraph_style.get_font()
        return self._font_cache[style_name]

    def _draw_page_arrow(self, page_num_text, anchor_x, top_y, direction=1):
        """Draw the unstretched original _ARROW with a single page number inside.

        direction: +1 for forward (right-pointing), -1 for backward (left-pointing)
        """
        if direction > 0:
            path = _ARROW + np.matrix([anchor_x, top_y])
            text_x = anchor_x - 0.45
        else:
            path = _FLIPPED_ARROW + np.matrix([anchor_x, top_y])
            w = round(pt2cm(self.doc.string_width(self.get_font('PC-box'), page_num_text)), 1)
            text_x = anchor_x + 0.75 - w - 0.01

        self.doc.draw_path('PC-line', path.A)
        self.doc.draw_text('PC-box', page_num_text, text_x, top_y + 0.06)

    def _draw_source_arrow(self, link_text):
        """Draw unstretched backward arrows on A4 Landscape with a 0.12 cm gap:
          - Up to 5 arrows stack downward below Box 1 (above Footer)
          - Up to 6 arrows stack upward above Box 1 (below Title)
          - Any 12th+ source pages wrap cleanly within the 1.25 cm left strip
        """
        base_x = self.source_arrow_link_x
        usable_h = self.doc.get_usable_height()
        font_h = self.get_font_height('PC-box')
        step_y = 1.12  # 1.00 cm arrow height + 0.12 cm clean whitespace gap

        # Zone 1: Below Box 1 down to Footer
        below_start_y = usable_h / 2 + _SOURCE_ARROW_OFFSET + font_h
        max_below = max(1, int((usable_h - below_start_y - font_h * 2.5) // step_y))

        # Zone 2: Above Box 1 up to Title
        above_bottom_y = (usable_h / 2) - 1.15
        title_bottom_y = self.get_font_height('PC-title') + 0.65
        max_above = max(0, int((above_bottom_y - title_bottom_y) // step_y) + 1)

        pages = link_text.split(", ")
        below_pages = pages[:max_below]
        above_pages = pages[max_below : max_below + max_above]
        overflow_pages = pages[max_below + max_above :]

        for idx, page_num in enumerate(below_pages):
            self._draw_page_arrow(
                page_num,
                base_x,
                below_start_y + idx * step_y,
                direction=-1,
            )

        for idx, page_num in enumerate(above_pages):
            self._draw_page_arrow(
                page_num,
                base_x,
                above_bottom_y - idx * step_y,
                direction=-1,
            )

        # Overflow (12th+ source pages): wrap strictly left of the 1.25 cm vertical line
        if overflow_pages:
            caption_font = self.get_font('PC-caption')
            caption_h = self.get_font_height('PC-caption') * 1.15
            max_strip_w = (self.columns[0] + _LINE_X_OFFSET) - 0.15
            lines, cur = [], "+ " + overflow_pages[0]
            for p in overflow_pages[1:]:
                cand = f"{cur}, {p}"
                if pt2cm(self.doc.string_width(caption_font, cand)) <= max_strip_w:
                    cur = cand
                else:
                    lines.append(cur)
                    cur = p
            lines.append(cur)

            start_overflow_y = usable_h - font_h * 1.5 - (len(lines) * caption_h)
            for row, ln in enumerate(lines):
                self.doc.draw_text('PC-caption', ln, 0.0, start_overflow_y + row * caption_h)

    def _draw_link_arrow(self, link_text, y, h):
        """Draw the classic unstretched forward arrow pointing to the next page."""
        link_x = self.doc.get_usable_width() - 0.5
        link_y = y + h / 2
        self._draw_page_arrow(link_text, link_x, link_y, direction=1)

#------------------------------------------------------------------------
#
# PedigreeChartOptions
#
#------------------------------------------------------------------------
class PedigreeChartOptions(MenuReportOptions):
    """
    Defines options and provides handling interface.
    """

    def __init__(self, name, dbase):
        self.__db = dbase
        self.__pid = None
        MenuReportOptions.__init__(self, name, dbase)

    def get_subject(self):
        """Return a string that describes the subject of the report."""
        if self.__pid is not None:
            gid = self.__pid.get_value()
            person = self.__db.get_person_from_gramps_id(gid)
            return name_displayer.display(person)
        else:
            return ""

    def add_menu_options(self, menu):
        """Add the menu options to the report dialog"""

        category_name = _("Tree Options")

        self.__pid = PersonOption(_("Center Person"))
        self.__pid.set_help(_("The center person for the tree"))
        menu.add_option(category_name, "pid", self.__pid)

        max_gen = NumberOption(_("Generations"), 10, 1, 50)
        max_gen.set_help(_("The number of generations to include in the tree"))
        menu.add_option(category_name, "maxgen", max_gen)

        show_captions = BooleanOption(_("Show Mother/Father captions"), False)
        show_captions.set_help(_("Show the title of mother or father beside each ancestor's box."))
        menu.add_option(category_name, "showcaptions", show_captions)

        show_footer = BooleanOption(_("Show page numbers"), True)
        show_footer.set_help(_("Add a footer on every page with the page number and date printed."))
        menu.add_option(category_name, "showfooter", show_footer)

    def make_default_style(self, default_style):
        """Make the default output style for the Ancestor Tree."""

        ## Paragraph Styles:
        f = docgen.FontStyle()
        f.set_size(9)
        f.set_type_face(docgen.FONT_SANS_SERIF)
        p = docgen.ParagraphStyle()
        p.set_font(f)
        p.set_description(_('The basic style used for the text display.'))
        default_style.add_paragraph_style("PC-Normal", p)

        f = docgen.FontStyle()
        f.set_size(16)
        f.set_type_face(docgen.FONT_SANS_SERIF)
        p = docgen.ParagraphStyle()
        p.set_font(f)
        p.set_alignment(docgen.PARA_ALIGN_CENTER)
        p.set_description(_('The basic style used for the title display.'))
        default_style.add_paragraph_style("PC-Title", p)

        f = docgen.FontStyle()
        f.set_size(9)
        f.set_type_face(docgen.FONT_SANS_SERIF)
        f.set_bold(1)
        p = docgen.ParagraphStyle()
        p.set_font(f)
        p.set_description(_('Style used for names (only for PDF document and PostScript).'))
        default_style.add_paragraph_style("PC-Name", p)

        f = docgen.FontStyle()
        f.set_size(8)
        f.set_type_face(docgen.FONT_SANS_SERIF)
        f.set_italic(1)
        p = docgen.ParagraphStyle()
        p.set_font(f)
        p.set_description(_('Style used for labels and captions.'))
        default_style.add_paragraph_style("PC-Caption", p)

        g = docgen.GraphicsStyle()
        g.set_paragraph_style("PC-Name")
        g.set_color((0, 0, 0))
        g.set_fill_color((255, 255, 255))
        g.set_line_width(0)
        default_style.add_draw_style("PC-box_title", g)

        g = docgen.GraphicsStyle()
        g.set_paragraph_style("PC-Normal")
        #g.set_shadow(1, 0.2)
        g.set_fill_color((255, 255, 255))
        default_style.add_draw_style("PC-box", g)

        g = docgen.GraphicsStyle()
        g.set_paragraph_style("PC-Title")
        g.set_color((0, 0, 0))
        g.set_fill_color((255, 255, 255))
        g.set_line_width(0)
        default_style.add_draw_style("PC-title", g)

        g = docgen.GraphicsStyle()
        g.set_paragraph_style("PC-Caption")
        g.set_color((0, 0, 0))
        g.set_fill_color((255, 255, 255))
        g.set_line_width(0)
        default_style.add_draw_style("PC-caption", g)

        g = docgen.GraphicsStyle()
        default_style.add_draw_style("PC-line", g)

        g = docgen.GraphicsStyle()
        g.set_line_style(docgen.DOTTED)
        default_style.add_draw_style("PC-adopted_line", g)
