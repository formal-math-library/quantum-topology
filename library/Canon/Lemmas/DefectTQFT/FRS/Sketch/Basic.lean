/-
Ribbon diagrams whose ribbons are graphs over the height.
-/
import Canon.RibbonGraph.Diagram
import Canon.Lemmas.RibbonGraph.Centred

/-!
# Sketches

A sketch gives ribbons which rise, each the graph over an interval of heights of a place and a
depth, and upright rectangles in the plane of the centres, which their ribbons enter from below
and leave upwards.  Between two cuts, heights at which all ribbons stand vertically in that plane
and no rectangle and no end lies, a sketch is a ribbon diagram in the cube.

## Main definitions

* `DefectTQFT.FRS.GraphSketch C`: sketches.
* `DefectTQFT.FRS.GraphSketch.IsCut`: cuts.
* `DefectTQFT.FRS.GraphSketch.precomp`: a sketch over rescaled heights.
* `DefectTQFT.FRS.GraphSketch.row`: the boundary at a cut.
* `DefectTQFT.FRS.GraphSketch.diagram`: the diagram between two cuts.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Rising ribbons and upright rectangles: the ribbon `r` stands at the place `path r h`, in the
depth `depth r h`, at each height `h` between `start r` and `finish r`. -/
structure GraphSketch where
  /-- The ribbons. -/
  Ribbon : Type
  /-- The rectangles. -/
  Coupon : Type
  [fintypeRibbon : Fintype Ribbon]
  [fintypeCoupon : Fintype Coupon]
  /-- The place of a ribbon at each height. -/
  path : Ribbon → ℝ → ℝ
  /-- The depth of a ribbon at each height. -/
  depth : Ribbon → ℝ → ℝ
  /-- The height at which a ribbon starts. -/
  start : Ribbon → ℝ
  /-- The height at which it ends. -/
  finish : Ribbon → ℝ
  /-- The colour of a ribbon. -/
  colour : Ribbon → C
  /-- The left side of a rectangle. -/
  left : Coupon → ℝ
  /-- The right side of a rectangle. -/
  right : Coupon → ℝ
  /-- The height of its bottom base. -/
  bot : Coupon → ℝ
  /-- The height of its top base. -/
  top : Coupon → ℝ
  /-- The ribbons entering a rectangle, from left to right. -/
  below : Coupon → List Ribbon
  /-- The ribbons leaving it, from left to right. -/
  above : Coupon → List Ribbon
  /-- Its morphism. -/
  morph : ∀ c, tensorList ((below c).map colour) ⟶ tensorList ((above c).map colour)
  contDiff_path : ∀ r, ContDiff ℝ ∞ (path r)
  contDiff_depth : ∀ r, ContDiff ℝ ∞ (depth r)
  start_lt_finish : ∀ r, start r < finish r
  point_mem : ∀ r, ∀ h ∈ Icc (start r) (finish r), (depth r h, path r h) ∈ openSquare
  apart : ∀ r r', ∀ h ∈ Icc (start r) (finish r), h ∈ Icc (start r') (finish r') →
    depth r h = depth r' h → path r h = path r' h → r = r'
  left_pos : ∀ c, 0 < left c
  left_lt_right : ∀ c, left c < right c
  right_lt_one : ∀ c, right c < 1
  bot_lt_top : ∀ c, bot c < top c
  rect_disjoint : ∀ c c', c ≠ c' →
    right c < left c' ∨ right c' < left c ∨ top c < bot c' ∨ top c' < bot c
  avoid : ∀ r c, ∀ h ∈ Icc (start r) (finish r), h ∈ Icc (bot c) (top c) → depth r h = 1 / 2 →
    path r h ∈ Icc (left c) (right c) →
      (r ∈ below c ∧ h = finish r) ∨ (r ∈ above c ∧ h = start r)
  finish_below : ∀ c, ∀ r ∈ below c, finish r = bot c ∧ depth r (bot c) = 1 / 2 ∧
    deriv (depth r) (bot c) = 0 ∧ path r (bot c) ∈ Ioo (left c) (right c)
  start_above : ∀ c, ∀ r ∈ above c, start r = top c ∧ depth r (top c) = 1 / 2 ∧
    deriv (depth r) (top c) = 0 ∧ path r (top c) ∈ Ioo (left c) (right c)
  below_sorted : ∀ c, (below c).Pairwise fun r r' => path r (bot c) < path r' (bot c)
  above_sorted : ∀ c, (above c).Pairwise fun r r' => path r (top c) < path r' (top c)

variable {C}

namespace GraphSketch

variable (S : GraphSketch C)

instance : Fintype S.Ribbon := S.fintypeRibbon

instance : Fintype S.Coupon := S.fintypeCoupon

/-- At the height `a` the ribbons stand vertically in the plane of the centres; no rectangle and
no end of a ribbon lies there. -/
structure IsCut (a : ℝ) : Prop where
  ends : ∀ r, S.start r ≠ a ∧ S.finish r ≠ a
  rects : ∀ c, a ∉ Icc (S.bot c) (S.top c)
  vertical : ∀ r, S.start r < a → a < S.finish r → S.depth r a = 1 / 2 ∧
    ∀ᶠ h in 𝓝 a, S.path r h = S.path r a ∧ S.depth r h = S.depth r a

/-- Two cuts between which every end of a ribbon lies on a rectangle. -/
structure IsWindow (a b : ℝ) : Prop where
  lt : a < b
  low : S.IsCut a
  high : S.IsCut b
  attached_start : ∀ r, a < S.start r → S.start r < b → ∃ c, r ∈ S.above c
  attached_finish : ∀ r, a < S.finish r → S.finish r < b → ∃ c, r ∈ S.below c

/-- The sketch read over the heights which the increasing map `e` takes to its own. -/
@[simps]
def precomp (e : ℝ ≃o ℝ) (he : ContDiff ℝ ∞ e) : GraphSketch C where
  Ribbon := S.Ribbon
  Coupon := S.Coupon
  path r h := S.path r (e h)
  depth r h := S.depth r (e h)
  start r := e.symm (S.start r)
  finish r := e.symm (S.finish r)
  colour := S.colour
  left := S.left
  right := S.right
  bot c := e.symm (S.bot c)
  top c := e.symm (S.top c)
  below := S.below
  above := S.above
  morph := S.morph
  contDiff_path r := (S.contDiff_path r).comp he
  contDiff_depth r := (S.contDiff_depth r).comp he
  start_lt_finish r := e.symm.strictMono (S.start_lt_finish r)
  point_mem r h hh := S.point_mem r (e h) ⟨e.symm_apply_le.1 hh.1, e.le_symm_apply.1 hh.2⟩
  apart r r' h hh hh' := S.apart r r' (e h) ⟨e.symm_apply_le.1 hh.1, e.le_symm_apply.1 hh.2⟩
    ⟨e.symm_apply_le.1 hh'.1, e.le_symm_apply.1 hh'.2⟩
  left_pos := S.left_pos
  left_lt_right := S.left_lt_right
  right_lt_one := S.right_lt_one
  bot_lt_top c := e.symm.strictMono (S.bot_lt_top c)
  rect_disjoint c c' hne := (S.rect_disjoint c c' hne).imp_right fun h =>
    h.imp_right fun h => h.imp (fun h => e.symm.strictMono h) fun h => e.symm.strictMono h
  avoid r c h hh hc hd hp := by
    rcases S.avoid r c (e h) ⟨e.symm_apply_le.1 hh.1, e.le_symm_apply.1 hh.2⟩
      ⟨e.symm_apply_le.1 hc.1, e.le_symm_apply.1 hc.2⟩ hd hp with ⟨hm, hh⟩ | ⟨hm, hh⟩
    · exact Or.inl ⟨hm, by rw [← hh, e.symm_apply_apply]⟩
    · exact Or.inr ⟨hm, by rw [← hh, e.symm_apply_apply]⟩
  finish_below c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := S.finish_below c r hr
    simp only [h1, e.apply_symm_apply, h2, h4, and_true, true_and]
    show deriv (S.depth r ∘ e) (e.symm (S.bot c)) = 0
    rw [deriv_comp (e.symm (S.bot c)) ((S.contDiff_depth r).differentiable (by simp) _)
      (he.differentiable (by simp) _), e.apply_symm_apply, h3, zero_mul]
  start_above c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := S.start_above c r hr
    simp only [h1, e.apply_symm_apply, h2, h4, and_true, true_and]
    show deriv (S.depth r ∘ e) (e.symm (S.top c)) = 0
    rw [deriv_comp (e.symm (S.top c)) ((S.contDiff_depth r).differentiable (by simp) _)
      (he.differentiable (by simp) _), e.apply_symm_apply, h3, zero_mul]
  below_sorted c := by simpa using S.below_sorted c
  above_sorted c := by simpa using S.above_sorted c

/-- The cuts of a sketch read over rescaled heights. -/
theorem isCut_precomp {e : ℝ ≃o ℝ} {he : ContDiff ℝ ∞ e} {a : ℝ} (h : S.IsCut (e a)) :
    (S.precomp e he).IsCut a where
  ends r := ⟨fun h' => (h.ends r).1 (e.symm_apply_eq.1 h'),
    fun h' => (h.ends r).2 (e.symm_apply_eq.1 h')⟩
  rects c h' := h.rects c ⟨e.symm_apply_le.1 h'.1, e.le_symm_apply.1 h'.2⟩
  vertical r h1 h2 :=
    ⟨(h.vertical r (e.symm_apply_lt.1 h1) (e.lt_symm_apply.1 h2)).1,
      (he.continuous.tendsto a).eventually
        (h.vertical r (e.symm_apply_lt.1 h1) (e.lt_symm_apply.1 h2)).2⟩

/-- The windows of a sketch read over rescaled heights. -/
theorem isWindow_precomp {e : ℝ ≃o ℝ} {he : ContDiff ℝ ∞ e} {a b : ℝ}
    (h : S.IsWindow (e a) (e b)) : (S.precomp e he).IsWindow a b where
  lt := e.lt_iff_lt.1 h.lt
  low := S.isCut_precomp h.low
  high := S.isCut_precomp h.high
  attached_start r h1 h2 := h.attached_start r (e.lt_symm_apply.1 h1) (e.symm_apply_lt.1 h2)
  attached_finish r h1 h2 := h.attached_finish r (e.lt_symm_apply.1 h1) (e.symm_apply_lt.1 h2)

/-- The ribbons which pass the height `a`. -/
abbrev RowRibbon (a : ℝ) : Type :=
  {r : S.Ribbon // S.start r < a ∧ a < S.finish r}

/-- The points of the ribbons at a cut. -/
def row (a : ℝ) (ha : S.IsCut a) : Boundary C where
  pts := range fun r : S.RowRibbon a =>
    ((1 / 2, S.path r.1 a), (1, 0), S.colour r.1, true)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨⟨r, hr⟩, rfl⟩
    have h := S.point_mem r a ⟨hr.1.le, hr.2.le⟩
    rwa [(ha.vertical r hr.1 hr.2).1] at h
  framing_ne_zero := by
    rintro _ ⟨r, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨⟨r, hr⟩, rfl⟩ _ ⟨⟨r', hr'⟩, rfl⟩ h
    obtain rfl := S.apart r r' a ⟨hr.1.le, hr.2.le⟩ ⟨hr'.1.le, hr'.2.le⟩
      (by rw [(ha.vertical r hr.1 hr.2).1, (ha.vertical r' hr'.1 hr'.2).1])
      (Prod.mk.inj h).2
    rfl

theorem isCentred_row (a : ℝ) (ha : S.IsCut a) : (S.row a ha).IsCentred := by
  rintro _ ⟨r, rfl⟩
  exact ⟨rfl, rfl⟩

/-- The ribbons between the heights `a` and `b`. -/
abbrev SpanRibbon (a b : ℝ) : Type :=
  {r : S.Ribbon // S.start r < b ∧ a < S.finish r}

/-- The rectangles between the heights `a` and `b`. -/
abbrev SpanCoupon (a b : ℝ) : Type :=
  {c : S.Coupon // a < S.bot c ∧ S.top c < b}

/-- The height at the time `s` of a ribbon cut off at `a` and `b`. -/
def timeHeight (a b : ℝ) (r : S.Ribbon) (s : ℝ) : ℝ :=
  max a (S.start r) + (min b (S.finish r) - max a (S.start r)) * s

/-- The height at which a ribbon passes the time `s` of a window, stretched to the cube. -/
def cubePoint (a b : ℝ) (r : S.Ribbon) (h : ℝ) : ℝ × ℝ × ℝ :=
  (S.depth r h, S.path r h, (h - a) / (b - a))

/-- The direction of a ribbon at a height, stretched to the cube. -/
def cubeSpeed (a b : ℝ) (r : S.Ribbon) (h : ℝ) : ℝ × ℝ × ℝ :=
  (deriv (S.depth r) h, deriv (S.path r) h, (b - a)⁻¹)

theorem hasDerivAt_cubePoint (a b : ℝ) (r : S.Ribbon) (h : ℝ) :
    HasDerivAt (S.cubePoint a b r) (S.cubeSpeed a b r h) h :=
  (((S.contDiff_depth r).differentiable (by simp) h).hasDerivAt).prodMk
    ((((S.contDiff_path r).differentiable (by simp) h).hasDerivAt).prodMk
      ((((hasDerivAt_id h).sub_const a).div_const (b - a)).congr_deriv (one_div _)))

theorem span_lt {a b : ℝ} (hab : a < b) {r : S.Ribbon} (hr : S.start r < b ∧ a < S.finish r) :
    max a (S.start r) < min b (S.finish r) :=
  max_lt_iff.2 ⟨lt_min hab hr.2, lt_min hr.1 (S.start_lt_finish r)⟩

theorem deriv_strand {a b : ℝ} (r : S.Ribbon) (s : ℝ) :
    deriv (fun s => S.cubePoint a b r (S.timeHeight a b r s)) s =
      (min b (S.finish r) - max a (S.start r)) • S.cubeSpeed a b r (S.timeHeight a b r s) :=
  ((S.hasDerivAt_cubePoint a b r _).scomp s
    ((((hasDerivAt_id s).const_mul _).const_add _).congr_deriv (mul_one _))).deriv

theorem timeHeight_mem {a b : ℝ} (hab : a < b) (r : S.SpanRibbon a b) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    S.timeHeight a b r s ∈ Icc (max a (S.start r)) (min b (S.finish r)) := by
  have := S.span_lt hab r.2
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) hs.1), by
    have := mul_le_of_le_one_right
      (show 0 ≤ min b (S.finish r) - max a (S.start r) by linarith) hs.2
    simp only [timeHeight]
    linarith⟩

theorem timeHeight_eq_iff {a b : ℝ} (hab : a < b) (r : S.SpanRibbon a b) {s : ℝ} :
    (S.timeHeight a b r s = max a (S.start r) ↔ s = 0) ∧
      (S.timeHeight a b r s = min b (S.finish r) ↔ s = 1) := by
  have := S.span_lt hab r.2
  constructor <;> constructor <;> intro h
  · simp only [timeHeight, add_eq_left, mul_eq_zero] at h
    exact h.resolve_left (by linarith)
  · simp [timeHeight, h]
  · simp only [timeHeight] at h
    exact mul_left_cancel₀ (show min b (S.finish r) - max a (S.start r) ≠ 0 by linarith)
      (by linarith)
  · simp [timeHeight, h]

/-- A ribbon of a rectangle in a window is in the window. -/
theorem below_mem {a b : ℝ} {c : S.Coupon} (hc : a < S.bot c ∧ S.top c < b) {r : S.Ribbon}
    (hr : r ∈ S.below c) : S.start r < b ∧ a < S.finish r := by
  have h := (S.finish_below c r hr).1
  exact ⟨by linarith [S.start_lt_finish r, S.bot_lt_top c, hc.2], h ▸ hc.1⟩

theorem above_mem {a b : ℝ} {c : S.Coupon} (hc : a < S.bot c ∧ S.top c < b) {r : S.Ribbon}
    (hr : r ∈ S.above c) : S.start r < b ∧ a < S.finish r := by
  have h := (S.start_above c r hr).1
  exact ⟨h ▸ hc.2, by linarith [S.start_lt_finish r, S.bot_lt_top c, hc.1]⟩

theorem below_unique {c c' : S.Coupon} {r : S.Ribbon} (hr : r ∈ S.below c)
    (hr' : r ∈ S.below c') : c = c' := by
  obtain ⟨e, -, -, m⟩ := S.finish_below c r hr
  obtain ⟨e', -, -, m'⟩ := S.finish_below c' r hr'
  by_contra hne
  rw [show S.bot c' = S.bot c from e'.symm.trans e] at m'
  rcases S.rect_disjoint c c' hne with h | h | h | h <;>
    linarith [m.1, m.2, m'.1, m'.2, S.bot_lt_top c, S.bot_lt_top c', e, e']

theorem above_unique {c c' : S.Coupon} {r : S.Ribbon} (hr : r ∈ S.above c)
    (hr' : r ∈ S.above c') : c = c' := by
  obtain ⟨e, -, -, m⟩ := S.start_above c r hr
  obtain ⟨e', -, -, m'⟩ := S.start_above c' r hr'
  by_contra hne
  rw [show S.top c' = S.top c from e'.symm.trans e] at m'
  rcases S.rect_disjoint c c' hne with h | h | h | h <;>
    linarith [m.1, m.2, m'.1, m'.2, S.bot_lt_top c, S.bot_lt_top c', e, e']

theorem below_nodup (c : S.Coupon) : (S.below c).Nodup :=
  (S.below_sorted c).imp fun h e => h.ne (congrArg (S.path · _) e)

theorem above_nodup (c : S.Coupon) : (S.above c).Nodup :=
  (S.above_sorted c).imp fun h e => h.ne (congrArg (S.path · _) e)

/-- The number of a ribbon of a window. -/
def ribbonNo (a b : ℝ) : S.SpanRibbon a b ≃ Fin (Fintype.card (S.SpanRibbon a b)) :=
  Fintype.equivFin _

/-- The number of a rectangle of a window. -/
def couponNo (a b : ℝ) : S.SpanCoupon a b ≃ Fin (Fintype.card (S.SpanCoupon a b)) :=
  Fintype.equivFin _

/-- The ribbons at a base of a rectangle of a window. -/
def baseRibbons {a b : ℝ} (c : S.SpanCoupon a b) : Bool → List (S.SpanRibbon a b)
  | false => (S.below c.1).attach.map fun r => ⟨r.1, S.below_mem c.2 r.2⟩
  | true => (S.above c.1).attach.map fun r => ⟨r.1, S.above_mem c.2 r.2⟩

theorem mem_baseRibbons {a b : ℝ} {c : S.SpanCoupon a b} {top : Bool} {r : S.SpanRibbon a b} :
    r ∈ S.baseRibbons c top ↔ r.1 ∈ cond top (S.above c.1) (S.below c.1) := by
  cases top <;> simp only [baseRibbons, List.mem_map, List.mem_attach, true_and, cond] <;>
    exact ⟨fun ⟨r', h⟩ => h ▸ r'.2, fun h => ⟨⟨r.1, h⟩, rfl⟩⟩

theorem map_baseRibbons {a b : ℝ} (c : S.SpanCoupon a b) (top : Bool) :
    (S.baseRibbons c top).map (fun r => r.1) = cond top (S.above c.1) (S.below c.1) := by
  cases top <;> simp only [baseRibbons, List.map_map, cond] <;>
    exact List.attach_map_subtype_val _

/-- The ribbon graph of a window. -/
def graph (a b : ℝ) : RibbonGraphB where
  ribbons := Fintype.card (S.SpanRibbon a b)
  coupons := Fintype.card (S.SpanCoupon a b)
  dir _ := true
  annular _ := false
  legs c top := (S.baseRibbons ((S.couponNo a b).symm c) top).map
    fun r => (S.ribbonNo a b r, !top)
  legs_nodup c top := by
    refine List.Nodup.map (fun r r' h => (S.ribbonNo a b).injective (Prod.mk.inj h).1) ?_
    refine List.Nodup.of_map (fun r => r.1) ?_
    rw [S.map_baseRibbons]
    cases top
    exacts [S.below_nodup _, S.above_nodup _]
  legs_disjoint c top c' top' hne z hz hz' := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
    obtain ⟨r', hr', he⟩ := List.mem_map.1 hz'
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain rfl : top' = top := by simpa using h2
    obtain rfl := (S.ribbonNo a b).injective h1
    rw [S.mem_baseRibbons] at hr hr'
    refine hne (Prod.ext ((S.couponNo a b).symm.injective (Subtype.ext ?_)) rfl)
    cases top'
    exacts [S.below_unique hr hr', S.above_unique hr hr']
  annular_not_leg _ _ _ _ h := absurd h Bool.false_ne_true

variable [RightRigidCategory C]

theorem baseColour_eq (a b : ℝ) (c : Fin (S.graph a b).coupons) (top : Bool) :
    (S.graph a b).baseColour (fun r => S.colour ((S.ribbonNo a b).symm r).1) c top =
      tensorList ((cond top (S.above ((S.couponNo a b).symm c).1)
        (S.below ((S.couponNo a b).symm c).1)).map S.colour) := by
  rw [← S.map_baseRibbons ((S.couponNo a b).symm c) top, List.map_map]
  refine congrArg tensorList (List.map_map.trans (List.map_congr_left fun r _ => ?_))
  cases top <;> simp [legColour, upward, graph]

variable {a b : ℝ} (h : S.IsWindow a b)

omit [RightRigidCategory C] in
/-- The ends of the ribbons of a window which are free. -/
theorem isFree_graph_iff (h : S.IsWindow a b) (r : S.SpanRibbon a b) (e : Bool) :
    (S.graph a b).IsFree (S.ribbonNo a b r, e) ↔ cond e (b < S.finish r) (S.start r < a) := by
  constructor
  · rintro ⟨-, hno⟩
    by_contra hcon
    cases e
    · have hlt : a < S.start r := lt_of_le_of_ne (not_lt.1 hcon) (h.low.ends r).1.symm
      obtain ⟨c, hc⟩ := h.attached_start r hlt r.2.1
      have ht := (S.start_above c r hc).1
      have hcw : a < S.bot c ∧ S.top c < b := by
        refine ⟨?_, ht ▸ r.2.1⟩
        by_contra hle
        exact h.low.rects c ⟨not_lt.1 hle, by linarith⟩
      refine hno (S.couponNo a b ⟨c, hcw⟩) true (List.mem_map.2 ⟨r, ?_, rfl⟩)
      rw [Equiv.symm_apply_apply]
      exact (S.mem_baseRibbons (top := true)).2 hc
    · have hlt : S.finish r < b := lt_of_le_of_ne (not_lt.1 hcon) (h.high.ends r).2
      obtain ⟨c, hc⟩ := h.attached_finish r r.2.2 hlt
      have ht := (S.finish_below c r hc).1
      have hcw : a < S.bot c ∧ S.top c < b := by
        refine ⟨ht ▸ r.2.2, ?_⟩
        by_contra hle
        exact h.high.rects c ⟨by linarith, not_lt.1 hle⟩
      refine hno (S.couponNo a b ⟨c, hcw⟩) false (List.mem_map.2 ⟨r, ?_, rfl⟩)
      rw [Equiv.symm_apply_apply]
      exact (S.mem_baseRibbons (top := false)).2 hc
  · intro hlt
    refine ⟨rfl, fun c top hm => ?_⟩
    obtain ⟨r', hr', he⟩ := List.mem_map.1 hm
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain rfl := (S.ribbonNo a b).injective h1
    have hm' := S.mem_baseRibbons.1 hr'
    have hc := ((S.couponNo a b).symm c).2
    cases top <;> subst h2
    · have := (S.finish_below _ _ hm').1
      simp only [Bool.not_false, cond] at hlt
      linarith [S.bot_lt_top ((S.couponNo a b).symm c).1]
    · have := (S.start_above _ _ hm').1
      simp only [Bool.not_true, cond] at hlt
      linarith [S.bot_lt_top ((S.couponNo a b).symm c).1]

/-- The square of a rectangle, stretched to the cube. -/
def cubeSquare (a b : ℝ) (c : S.Coupon) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, S.left c + (S.right c - S.left c) * q.1,
    (S.bot c + (S.top c - S.bot c) * q.2 - a) / (b - a))

omit [RightRigidCategory C] in
theorem fderiv_cubeSquare (a b : ℝ) (c : S.Coupon) (q v : ℝ × ℝ) :
    fderiv ℝ (S.cubeSquare a b c) q v =
      (0, (S.right c - S.left c) * v.1, (S.top c - S.bot c) / (b - a) * v.2) := by
  have h2 : HasFDerivAt (S.cubeSquare a b c)
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (((S.right c - S.left c) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((S.top c - S.bot c) / (b - a)) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
    refine (hasFDerivAt_const _ _).prodMk (((hasFDerivAt_fst.const_mul _).const_add _).prodMk ?_)
    exact ((((hasFDerivAt_snd (p := q)).const_mul (S.top c - S.bot c)).const_add
      (S.bot c)).sub_const a |>.mul_const (b - a)⁻¹).congr_fderiv (by ext <;> simp; ring)
  rw [h2.fderiv]
  rfl

omit [RightRigidCategory C] in
theorem cubeSquare_mem {a b : ℝ} (hab : a < b) {c : S.Coupon} (hc : a < S.bot c ∧ S.top c < b)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) : S.cubeSquare a b c q ∈ openCube := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  have := S.left_pos c
  have := S.right_lt_one c
  have := S.left_lt_right c
  have := S.bot_lt_top c
  refine ⟨⟨⟨by norm_num [cubeSquare], by norm_num [cubeSquare]⟩, ?_, ?_⟩, ?_, ?_⟩
  · simp only [cubeSquare]; nlinarith
  · simp only [cubeSquare]; nlinarith
  · exact div_pos (by nlinarith) (sub_pos.2 hab)
  · exact (div_lt_one (sub_pos.2 hab)).2 (by nlinarith)

include h in
omit [RightRigidCategory C] in
/-- A leg in a window is attached to its square. -/
theorem isLegAt_of_mem (c : S.SpanCoupon a b) (top : Bool) (r : S.SpanRibbon a b)
    (hr : r ∈ S.baseRibbons c top) :
    IsLegAt (fun s => S.cubePoint a b r (S.timeHeight a b r s)) (fun _ => (1, 0, 0))
      (S.cubeSquare a b c) (!top) top
      ((S.path r (cond top (S.top c.1) (S.bot c.1)) - S.left c.1) /
        (S.right c.1 - S.left c.1)) := by
  have hw : 0 < S.right c.1 - S.left c.1 := sub_pos.2 (S.left_lt_right c.1)
  have hh : 0 < S.top c.1 - S.bot c.1 := sub_pos.2 (S.bot_lt_top c.1)
  have hk : 0 < (b - a)⁻¹ := inv_pos.2 (sub_pos.2 h.lt)
  have hm := S.mem_baseRibbons.1 hr
  have hL := sub_pos.2 (S.span_lt h.lt r.2)
  have hT : S.timeHeight a b r (level (!top)) = cond top (S.top c.1) (S.bot c.1) := by
    cases top
    · obtain ⟨e, -⟩ := S.finish_below _ _ hm
      simp only [Bool.not_false, level, if_true, cond]
      rw [((S.timeHeight_eq_iff h.lt r).2).2 rfl, e,
        min_eq_right (by linarith [c.2.2])]
    · obtain ⟨e, -⟩ := S.start_above _ _ hm
      simp only [Bool.not_true, level, Bool.false_eq_true, if_false, cond]
      rw [((S.timeHeight_eq_iff h.lt r).1).2 rfl, e, max_eq_right (by linarith [c.2.1])]
  obtain ⟨hd, hd'⟩ : S.depth r (cond top (S.top c.1) (S.bot c.1)) = 1 / 2 ∧
      deriv (S.depth r) (cond top (S.top c.1) (S.bot c.1)) = 0 := by
    cases top
    · exact ⟨(S.finish_below _ _ hm).2.1, (S.finish_below _ _ hm).2.2.1⟩
    · exact ⟨(S.start_above _ _ hm).2.1, (S.start_above _ _ hm).2.2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [hT]
    simp only [cubePoint, cubeSquare, hd]
    cases top <;> simp [level] <;> field_simp [hw.ne'] <;> ring_nf
  · rw [S.deriv_strand, hT]
    set L := min b (S.finish r) - max a (S.start r)
    set p := deriv (S.path r) (cond top (S.top c.1) (S.bot c.1))
    refine ⟨-outward (!top) * L * p / (S.right c.1 - S.left c.1),
      L / (S.top c.1 - S.bot c.1), div_pos hL hh, ?_⟩
    rw [S.fderiv_cubeSquare, S.fderiv_cubeSquare]
    simp only [cubeSpeed, hd', Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk,
      add_zero, zero_add]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [p]
      field_simp
    · cases top <;> simp [outward] <;> field_simp
  · rw [S.fderiv_cubeSquare, S.fderiv_cubeSquare]
    simp only [det3]
    have : 0 < (S.right c.1 - S.left c.1) * ((S.top c.1 - S.bot c.1) / (b - a)) := by
      rw [div_eq_mul_inv]
      positivity
    linarith

/-- **The diagram between two cuts.** -/
def diagram : Diagram (S.row a h.low) (S.row b h.high) where
  graph := S.graph a b
  colouring :=
    { ribbon := fun r => S.colour ((S.ribbonNo a b).symm r).1
      coupon := fun c => eqToHom (S.baseColour_eq a b c false) ≫
        S.morph ((S.couponNo a b).symm c).1 ≫ eqToHom (S.baseColour_eq a b c true).symm }
  strand r s := S.cubePoint a b ((S.ribbonNo a b).symm r).1
    (S.timeHeight a b ((S.ribbonNo a b).symm r).1 s)
  framing _ _ := (1, 0, 0)
  plaque c := S.cubeSquare a b ((S.couponNo a b).symm c).1
  boundary_covered top z hz := by
    cases top
    · obtain ⟨⟨r, hr⟩, rfl⟩ := hz
      set r' : S.SpanRibbon a b := ⟨r, hr.1.trans h.lt, hr.2⟩
      refine ⟨(S.ribbonNo a b r', false), (S.isFree_graph_iff h r' false).2 hr.1, ?_⟩
      simp [cubePoint, timeHeight, level, r', max_eq_left hr.1.le, (h.low.vertical r hr.1 hr.2).1]
    · obtain ⟨⟨r, hr⟩, rfl⟩ := hz
      set r' : S.SpanRibbon a b := ⟨r, hr.1, h.lt.trans hr.2⟩
      refine ⟨(S.ribbonNo a b r', true), (S.isFree_graph_iff h r' true).2 hr.2, ?_⟩
      simp [cubePoint, timeHeight, level, r', min_eq_left hr.2.le, sub_ne_zero.2 h.lt.ne',
        (h.high.vertical r hr.1 hr.2).1]
  plaque_upward c q _ := by
    rw [S.fderiv_cubeSquare]
    simpa using div_pos (sub_pos.2 (S.bot_lt_top ((S.couponNo a b).symm c).1)) (sub_pos.2 h.lt)
  strand_contDiff r := by
    have hT : ContDiff ℝ ∞ (S.timeHeight a b ((S.ribbonNo a b).symm r).1) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    exact ((S.contDiff_depth _).comp hT).prodMk (((S.contDiff_path _).comp hT).prodMk
      ((hT.sub contDiff_const).div_const _))
  framing_contDiff _ := contDiff_const
  plaque_contDiff c := by unfold cubeSquare; fun_prop
  framing_independent r s _ := by
    have hL := sub_pos.2 (S.span_lt h.lt ((S.ribbonNo a b).symm r).2)
    have hk : (b - a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 h.lt.ne')
    rw [S.deriv_strand, LinearIndependent.pair_iff]
    intro x y e
    simp only [cubeSpeed, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk,
      add_zero, Prod.mk_eq_zero, mul_eq_zero] at e
    have hx : x = 0 := e.2.2.resolve_right fun h' => h'.elim hL.ne' hk
    exact ⟨hx, by simpa [hx] using e.1⟩
  plaque_immersion c q _ := fun v w e => by
    rw [S.fderiv_cubeSquare, S.fderiv_cubeSquare] at e
    simp only [Prod.mk.injEq, true_and] at e
    have hw := sub_pos.2 (S.left_lt_right ((S.couponNo a b).symm c).1)
    have hh := div_pos (sub_pos.2 (S.bot_lt_top ((S.couponNo a b).symm c).1)) (sub_pos.2 h.lt)
    exact Prod.ext (mul_left_cancel₀ hw.ne' e.1) (mul_left_cancel₀ hh.ne' e.2)
  annular_periodic r hr := absurd hr Bool.false_ne_true
  strand_injective r r' s s' hs hs' e := by
    obtain ⟨r, rfl⟩ := (S.ribbonNo a b).surjective r
    obtain ⟨r', rfl⟩ := (S.ribbonNo a b).surjective r'
    simp only [cubePoint, Equiv.symm_apply_apply, Prod.mk.injEq,
      div_left_inj' (sub_ne_zero.2 h.lt.ne'), sub_left_inj] at e
    obtain ⟨e1, e2, e3⟩ := e
    have m := S.timeHeight_mem h.lt r hs
    have m' := S.timeHeight_mem h.lt r' hs'
    rw [← e3] at m' e1 e2
    obtain rfl : r = r' := Subtype.ext (S.apart r r' _
      ⟨(le_max_right _ _).trans m.1, m.2.trans (min_le_right _ _)⟩
      ⟨(le_max_right _ _).trans m'.1, m'.2.trans (min_le_right _ _)⟩ e1 e2)
    have hL := sub_pos.2 (S.span_lt h.lt r.2)
    exact ⟨rfl, Or.inl (mul_left_cancel₀ hL.ne' (add_left_cancel e3))⟩
  plaque_injective c c' q q' hq hq' e := by
    obtain ⟨c, rfl⟩ := (S.couponNo a b).surjective c
    obtain ⟨c', rfl⟩ := (S.couponNo a b).surjective c'
    simp only [Equiv.symm_apply_apply, cubeSquare, Prod.mk.injEq, true_and,
      div_left_inj' (sub_ne_zero.2 h.lt.ne'), sub_left_inj] at e
    obtain rfl : c = c' := by
      by_contra hne
      have b1 := S.left_lt_right c.1
      have b2 := S.left_lt_right c'.1
      have b3 := S.bot_lt_top c.1
      have b4 := S.bot_lt_top c'.1
      rcases S.rect_disjoint c.1 c'.1 (fun e' => hne (Subtype.ext e')) with hh | hh | hh | hh <;>
        nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2, hq'.1.1, hq'.1.2, hq'.2.1, hq'.2.2]
    exact ⟨rfl, Prod.ext (mul_left_cancel₀ (sub_ne_zero.2 (S.left_lt_right c.1).ne')
      (add_left_cancel e.1)) (mul_left_cancel₀ (sub_ne_zero.2 (S.bot_lt_top c.1).ne')
      (add_left_cancel e.2))⟩
  strand_plaque r c s q hs hq e := by
    obtain ⟨r, rfl⟩ := (S.ribbonNo a b).surjective r
    obtain ⟨c, rfl⟩ := (S.couponNo a b).surjective c
    simp only [Equiv.symm_apply_apply, cubePoint, cubeSquare, Prod.mk.injEq,
      div_left_inj' (sub_ne_zero.2 h.lt.ne'), sub_left_inj] at e
    obtain ⟨e1, e2, e3⟩ := e
    have m := S.timeHeight_mem h.lt r hs
    have := S.left_lt_right c.1
    have := S.bot_lt_top c.1
    have hlegs : ∀ top, r.1 ∈ cond top (S.above c.1) (S.below c.1) →
        (S.ribbonNo a b r, !top) ∈ (S.graph a b).legs (S.couponNo a b c) top := fun top ht =>
      List.mem_map.2 ⟨r, by rw [Equiv.symm_apply_apply]; exact S.mem_baseRibbons.2 ht, rfl⟩
    rcases S.avoid r c.1 _ ⟨(le_max_right _ _).trans m.1, m.2.trans (min_le_right _ _)⟩
      ⟨by rw [e3]; nlinarith [hq.2.1], by rw [e3]; nlinarith [hq.2.2]⟩ e1
      ⟨by rw [e2]; nlinarith [hq.1.1], by rw [e2]; nlinarith [hq.1.2]⟩ with ⟨hm, hh⟩ | ⟨hm, hh⟩
    · obtain ⟨ef, -⟩ := S.finish_below _ _ hm
      refine ⟨true, false, hlegs false hm, ((S.timeHeight_eq_iff h.lt r).2).1
        (le_antisymm m.2 ((min_le_right _ _).trans hh.ge)), ?_⟩
      rw [hh, ef] at e3
      simp only [level, Bool.false_eq_true, if_false]
      exact (mul_eq_zero.1 (show (S.top c.1 - S.bot c.1) * q.2 = 0 by linarith)).resolve_left
        (by linarith)
    · obtain ⟨ef, -⟩ := S.start_above _ _ hm
      refine ⟨false, true, hlegs true hm, ((S.timeHeight_eq_iff h.lt r).1).1
        (le_antisymm (hh.le.trans (le_max_right _ _)) m.1), ?_⟩
      rw [hh, ef] at e3
      simp only [level, if_true]
      exact mul_left_cancel₀ (show S.top c.1 - S.bot c.1 ≠ 0 by linarith) (by linarith)
  legs_attached c top := by
    obtain ⟨c, rfl⟩ := (S.couponNo a b).surjective c
    have hw : 0 < S.right c.1 - S.left c.1 := sub_pos.2 (S.left_lt_right c.1)
    refine ⟨(S.baseRibbons c top).map fun r : S.SpanRibbon a b =>
      (S.path r.1 (cond top (S.top c.1) (S.bot c.1)) - S.left c.1) /
        (S.right c.1 - S.left c.1), ?_, ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      have hp : ((S.baseRibbons c top).map fun r => r.1).Pairwise fun r r' =>
          S.path r (cond top (S.top c.1) (S.bot c.1)) <
            S.path r' (cond top (S.top c.1) (S.bot c.1)) := by
        rw [S.map_baseRibbons]
        cases top
        exacts [S.below_sorted c.1, S.above_sorted c.1]
      exact (List.pairwise_map.1 hp).imp fun hlt => (div_lt_div_iff_of_pos_right hw).2 (by linarith)
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      have hm := S.mem_baseRibbons.1 hr
      obtain ⟨h1, h2⟩ : S.path r (cond top (S.top c.1) (S.bot c.1)) ∈
          Ioo (S.left c.1) (S.right c.1) := by
        cases top
        exacts [(S.finish_below _ _ hm).2.2.2, (S.start_above _ _ hm).2.2.2]
      exact ⟨div_pos (by linarith) hw, (div_lt_one hw).2 (by linarith)⟩
    · show List.Forall₂ _ ((S.baseRibbons ((S.couponNo a b).symm (S.couponNo a b c)) top).map _) _
      rw [Equiv.symm_apply_apply]
      refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun r hr => ?_))
      simpa only [Equiv.symm_apply_apply] using S.isLegAt_of_mem h c top r hr
  plaque_mem_openCube c q hq := S.cubeSquare_mem h.lt ((S.couponNo a b).symm c).2 hq
  strand_mem_openCube r s hs hfree := by
    obtain ⟨r, rfl⟩ := (S.ribbonNo a b).surjective r
    rw [Equiv.symm_apply_apply]
    have m := S.timeHeight_mem h.lt r hs
    refine ⟨S.point_mem r _ ⟨(le_max_right _ _).trans m.1, m.2.trans (min_le_right _ _)⟩,
      div_pos (sub_pos.2 ?_) (sub_pos.2 h.lt), (div_lt_one (sub_pos.2 h.lt)).2
      (sub_lt_sub_right ?_ a)⟩
    · refine lt_of_le_of_ne ((le_max_left _ _).trans m.1) fun e => ?_
      have hmax : max a (S.start r) = a := le_antisymm (m.1.trans e.ge) (le_max_left _ _)
      exact hfree false ((S.isFree_graph_iff h r false).2 (lt_of_le_of_ne
        (max_eq_left_iff.1 hmax) (h.low.ends r).1))
        (((S.timeHeight_eq_iff h.lt r).1).1 (e.symm.trans hmax.symm))
    · refine lt_of_le_of_ne (m.2.trans (min_le_left _ _)) fun e => ?_
      have hmin : min b (S.finish r) = b := le_antisymm (min_le_left _ _) (e.ge.trans m.2)
      exact hfree true ((S.isFree_graph_iff h r true).2 (lt_of_le_of_ne
        (min_eq_left_iff.1 hmin) (h.high.ends r).2.symm))
        (((S.timeHeight_eq_iff h.lt r).2).1 (e.trans hmin.symm))
  free_end := by
    rintro ⟨r, e⟩ hb
    obtain ⟨r, rfl⟩ := (S.ribbonNo a b).surjective r
    have hc := (S.isFree_graph_iff h r e).1 hb
    cases e
    · have hr : S.start r < a ∧ a < S.finish r := ⟨hc, r.2.2⟩
      have hev := (h.low.vertical r hr.1 hr.2)
      have h0 : S.timeHeight a b r 0 = a := by simp [timeHeight, max_eq_left hr.1.le]
      have hn : Tendsto (S.timeHeight a b r) (𝓝[Icc 0 1] 0) (𝓝 a) := by
        conv_rhs => rw [← h0]
        exact ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine ⟨false, _, ⟨⟨r, hr⟩, rfl⟩, by simp, by simp [upward, graph], ?_, ?_, ?_⟩
      · simp [cubePoint, level, h0, hev.1]
      · simp
      · simp only [level, Bool.false_eq_true, if_false, Equiv.symm_apply_apply]
        exact (hn.eventually hev.2).mono fun s hs =>
          ⟨by simp [cubePoint, hs.2, hev.1], by simp [cubePoint, hs.1], trivial⟩
    · have hr : S.start r < b ∧ b < S.finish r := ⟨r.2.1, hc⟩
      have hev := (h.high.vertical r hr.1 hr.2)
      have h0 : S.timeHeight a b r 1 = b := by simp [timeHeight, min_eq_left hr.2.le]
      have hn : Tendsto (S.timeHeight a b r) (𝓝[Icc 0 1] 1) (𝓝 b) := by
        conv_rhs => rw [← h0]
        exact ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 1).mono_left
          nhdsWithin_le_nhds
      refine ⟨true, _, ⟨⟨r, hr⟩, rfl⟩, by simp, by simp [upward, graph], ?_, ?_, ?_⟩
      · simp [cubePoint, level, h0, hev.1, sub_ne_zero.2 h.lt.ne']
      · simp
      · simp only [level, if_true, Equiv.symm_apply_apply]
        exact (hn.eventually hev.2).mono fun s hs =>
          ⟨by simp [cubePoint, hs.2, hev.1], by simp [cubePoint, hs.1], trivial⟩

end GraphSketch

end DefectTQFT.FRS

end
