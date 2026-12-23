/-
The two strands of a crossing, drawn at different heights.
-/
import Canon.Lemmas.Checks.ImmersedDiagram.Charts
import Canon.Lemmas.MarkedSurface.OpenArcCover
import Canon.Lemmas.MarkedSurface.SphereDiagrams

/-!
# The strands of a curve diagram at different heights

Over a curve diagram `K` in `S` lies a subset of `S × ℝ` without crossings: the vertical strand of
each crossing is lifted to the height `1` at the crossing, which falls off to zero along the
strand.

* `Checks.ImmersedDiagram.exists_crossCharts`: disjoint charts at the crossings.
* `Checks.ImmersedDiagram.CrossCharts.lift`: the lifted diagram.
* `Checks.ImmersedDiagram.CrossCharts.isCompact_lift`: it is compact.
* `Checks.ImmersedDiagram.CrossCharts.mem_lift_iff`: off the crossings it is a graph.
-/

open Set Topology Filter MarkedSurface

noncomputable section

namespace Checks.ImmersedDiagram

variable {S : Type*} [TopologicalSpace S] {M K : Set S} {ι : Type*}

/-- Disjoint charts at the crossings of the diagram `K`, onto the plane, in which `K` is the cross;
they contain no marked point of `K`. -/
structure CrossCharts (M K : Set S) (ι : Type*) where
  /-- The charts. -/
  chart : ι → OpenPartialHomeomorph S ℂ
  /-- Each chart is onto the plane. -/
  target_eq : ∀ c, (chart c).target = univ
  /-- The charts are disjoint. -/
  disjoint : Pairwise fun c d => Disjoint (chart c).source (chart d).source
  /-- In each chart the diagram is the cross. -/
  mem_iff : ∀ c, ∀ x ∈ (chart c).source, (x ∈ K ↔ chart c x ∈ cross)
  /-- No marked point of the diagram lies in a chart. -/
  notMem : ∀ c, ∀ x ∈ (chart c).source, x ∈ K → x ∉ M
  /-- The crossings are the centres of the charts. -/
  isCrossing_iff : ∀ p, IsCrossing M K p ↔ ∃ c, p ∈ (chart c).source ∧ chart c p = 0

/-- A curve diagram on a Hausdorff space has disjoint charts at its crossings, with any property
that charts onto the plane can have over arbitrarily small neighbourhoods of a crossing. -/
theorem exists_crossCharts [T2Space S] (hK : IsCurveDiagram M K)
    {P : OpenPartialHomeomorph S ℂ → Prop}
    (hP : ∀ p, IsCrossing M K p → ∀ O, IsOpen O → p ∈ O → ∃ e : OpenPartialHomeomorph S ℂ,
      e.source ⊆ O ∧ p ∈ e.source ∧ e p = 0 ∧ (∀ x ∈ e.source, (x ∈ K ↔ e x ∈ cross)) ∧
        e.target = univ ∧ P e) :
    ∃ (n : ℕ) (C : CrossCharts M K (Fin n)), ∀ c, P (C.chart c) := by
  have hC := hK.finite_crossings
  obtain ⟨U, hU, hUd⟩ := (hC.union hK.finite_marked).t2_separation
  choose e heU hpe hp0 heK het heP using fun p : {p // IsCrossing M K p} =>
    hP p p.2 (U p) (hU p).2 (hU p).1
  have : Finite {p // IsCrossing M K p} := hC
  obtain ⟨n, ⟨a⟩⟩ := Finite.exists_equiv_fin {p // IsCrossing M K p}
  have hne : ∀ p : {p // IsCrossing M K p}, ∀ x ∈ (e p).source, x ∈ K → x ∉ M :=
    fun p x hx hxK hxM => disjoint_left.1 (hUd (Or.inl p.2) (Or.inr ⟨hxK, hxM⟩)
      fun h => p.2.2.1 (h ▸ hxM)) (heU p hx) (hU x).1
  refine ⟨n, ⟨fun c => e (a.symm c), fun c => het _, fun c d hcd => ?_, fun c => heK _,
    fun c => hne _, fun p => ⟨fun hp => ⟨a ⟨p, hp⟩, ?_, ?_⟩, ?_⟩⟩, fun c => heP _⟩
  · exact (hUd (Or.inl (a.symm c).2) (Or.inl (a.symm d).2) fun h => hcd
      (a.symm.injective (Subtype.ext h))).mono (heU _) (heU _)
  · simpa using hpe ⟨p, hp⟩
  · simpa using hp0 ⟨p, hp⟩
  · rintro ⟨c, hpc, h0⟩
    rw [(e (a.symm c)).injOn hpc (hpe _) (h0.trans (hp0 _).symm)]
    exact (a.symm c).2

namespace CrossCharts

variable [Fintype ι] (C : CrossCharts M K ι)

/-- The sum over the charts of a function read in the charts is its value in the one chart that
contains the point. -/
theorem sum_extendZero (g : ℂ → ℝ) {c : ι} {x : S} (hx : x ∈ (C.chart c).source) :
    ∑ d, extendZero (C.chart d) g x = g (C.chart c x) := by
  rw [Finset.sum_eq_single c (fun d _ hd => extendZero_of_notMem fun h =>
    disjoint_left.1 (C.disjoint hd) h hx) fun h => absurd (Finset.mem_univ c) h,
    extendZero_of_mem hx]

/-- At a point outside all charts the sum over the charts is zero. -/
theorem sum_extendZero_of_forall (g : ℂ → ℝ) {x : S} (hx : ∀ c, x ∉ (C.chart c).source) :
    ∑ d, extendZero (C.chart d) g x = 0 :=
  Finset.sum_eq_zero fun d _ => extendZero_of_notMem (hx d)

/-- The height of the lifted strands: one at the crossings, positive in the charts, zero outside. -/
def height (x : S) : ℝ := ∑ c, extendZero (C.chart c) (fun z => (1 + ‖z‖)⁻¹) x

/-- The height of the diagram away from the crossings. -/
def level (x : S) : ℝ :=
  ∑ c, extendZero (C.chart c) (fun z => (1 + ‖z‖)⁻¹ * (|z.im| / ‖z‖)) x

/-- In a chart the height at the coordinate `z` is `(1 + ‖z‖)⁻¹`. -/
theorem height_of_mem {c : ι} {x : S} (hx : x ∈ (C.chart c).source) :
    C.height x = (1 + ‖C.chart c x‖)⁻¹ := C.sum_extendZero _ hx

/-- In the charts the height is positive. -/
theorem height_pos {c : ι} {x : S} (hx : x ∈ (C.chart c).source) : 0 < C.height x := by
  rw [C.height_of_mem hx]
  positivity

private theorem tendsto_inv : Tendsto (fun z : ℂ => (1 + ‖z‖)⁻¹) (cocompact ℂ) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_norm_cocompact_atTop)

/-- The height is continuous. -/
theorem continuous_height [T2Space S] : Continuous C.height :=
  continuous_finsetSum _ fun c _ => continuous_iff_continuousAt.2 fun x =>
    continuousAt_extendZero (C.target_eq c) tendsto_inv fun _ =>
      (continuous_const.add continuous_norm).continuousAt.inv₀
        (by positivity : (1 : ℝ) + ‖C.chart c x‖ ≠ 0)

/-- The height of the diagram is continuous away from the crossings. -/
theorem continuousAt_level [T2Space S] {x : S} (hx : ¬ IsCrossing M K x) :
    ContinuousAt C.level x := by
  refine tendsto_finsetSum _ fun c _ => continuousAt_extendZero (C.target_eq c)
    (squeeze_zero (fun z => by positivity) (fun z => ?_) tendsto_inv) fun hxc => ?_
  · refine mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (Complex.abs_im_le_norm z)
      (norm_nonneg z))
  · have h0 : ‖C.chart c x‖ ≠ 0 := fun h => hx ((C.isCrossing_iff x).2 ⟨c, hxc, norm_eq_zero.1 h⟩)
    exact ((continuous_const.add continuous_norm).continuousAt.inv₀
      (by positivity : (1 : ℝ) + ‖C.chart c x‖ ≠ 0)).mul
      ((Complex.continuous_im.abs.continuousAt).div continuous_norm.continuousAt h0)

/-- The points of the diagram that lie on no vertical strand, and the crossings. -/
def horizontal : Set S := {x ∈ K | ∀ c, x ∈ (C.chart c).source → (C.chart c x).im = 0}

/-- The points of the diagram that lie on no horizontal strand, and the crossings. -/
def vertical : Set S := {x ∈ K | ∀ c, x ∈ (C.chart c).source → (C.chart c x).re = 0}

/-- The diagram with the vertical strands lifted. -/
def lift : Set (S × ℝ) :=
  {z | (z.1 ∈ C.horizontal ∧ z.2 = 0) ∨ (z.1 ∈ C.vertical ∧ z.2 = C.height z.1)}

omit [Fintype ι] in
/-- The horizontal and the vertical part cover the diagram. -/
theorem mem_horizontal_or_vertical {x : S} (hx : x ∈ K) : x ∈ C.horizontal ∨ x ∈ C.vertical := by
  by_cases h : ∃ c, x ∈ (C.chart c).source
  · obtain ⟨c, hc⟩ := h
    have hone : ∀ d, x ∈ (C.chart d).source → d = c := fun d hd => by
      by_contra hdc
      exact disjoint_left.1 (C.disjoint hdc) hd hc
    rcases (C.mem_iff c x hc).1 hx with h | h
    · exact Or.inr ⟨hx, fun d hd => hone d hd ▸ h⟩
    · exact Or.inl ⟨hx, fun d hd => hone d hd ▸ h⟩
  · push Not at h
    exact Or.inl ⟨hx, fun c hc => absurd hc (h c)⟩

omit [Fintype ι] in
private theorem isClosed_strand (hK : IsClosed K) {f : ℂ → ℝ} (hf : Continuous f) :
    IsClosed {x ∈ K | ∀ c, x ∈ (C.chart c).source → f (C.chart c x) = 0} := by
  have h : {x ∈ K | ∀ c, x ∈ (C.chart c).source → f (C.chart c x) = 0} =
      K ∩ ⋂ c, ((C.chart c).source ∩ C.chart c ⁻¹' {z | f z ≠ 0})ᶜ := by
    ext x
    simp [not_and]
  rw [h]
  exact hK.inter (isClosed_iInter fun c => ((C.chart c).isOpen_inter_preimage
    (isOpen_ne_fun hf continuous_const)).isClosed_compl)

/-- The lift of a compact diagram is compact. -/
theorem isCompact_lift [T2Space S] (hK : IsCompact K) : IsCompact C.lift := by
  have h1 : IsCompact C.horizontal :=
    hK.of_isClosed_subset (C.isClosed_strand hK.isClosed Complex.continuous_im) fun x hx => hx.1
  have h2 : IsCompact C.vertical :=
    hK.of_isClosed_subset (C.isClosed_strand hK.isClosed Complex.continuous_re) fun x hx => hx.1
  have h : C.lift = (fun x => (x, (0 : ℝ))) '' C.horizontal ∪
      (fun x => (x, C.height x)) '' C.vertical := by
    ext ⟨x, s⟩
    constructor
    · rintro (⟨h, hs⟩ | ⟨h, hs⟩)
      exacts [Or.inl ⟨x, h, Prod.ext rfl hs.symm⟩, Or.inr ⟨x, h, Prod.ext rfl hs.symm⟩]
    · rintro (⟨y, h, hy⟩ | ⟨y, h, hy⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
      exacts [Or.inl ⟨h, rfl⟩, Or.inr ⟨h, rfl⟩]
  rw [h]
  exact (h1.image (continuous_id.prodMk continuous_const)).union
    (h2.image (continuous_id.prodMk C.continuous_height))

/-- The lifted diagram lies over the diagram. -/
theorem fst_mem {z : S × ℝ} (hz : z ∈ C.lift) : z.1 ∈ K := by
  rcases hz with ⟨h, -⟩ | ⟨h, -⟩
  exacts [h.1, h.1]

/-- On the horizontal part the height of the diagram is zero. -/
theorem level_of_mem_horizontal {x : S} (hx : x ∈ C.horizontal) : C.level x = 0 := by
  by_cases h : ∃ c, x ∈ (C.chart c).source
  · obtain ⟨c, hc⟩ := h
    rw [level, C.sum_extendZero _ hc, hx.2 c hc, abs_zero, zero_div, mul_zero]
  · push Not at h
    exact C.sum_extendZero_of_forall _ h

/-- On the vertical part, away from the crossings, the height of the diagram is that of the lifted
strands. -/
theorem level_of_mem_vertical {x : S} (hx : x ∈ C.vertical) (hc : ¬ IsCrossing M K x) :
    C.level x = C.height x := by
  by_cases h : ∃ c, x ∈ (C.chart c).source
  · obtain ⟨c, hxc⟩ := h
    have h0 : C.chart c x ≠ 0 := fun h => hc ((C.isCrossing_iff x).2 ⟨c, hxc, h⟩)
    have h1 : |(C.chart c x).im| = ‖C.chart c x‖ := (Complex.abs_im_eq_norm.2 (hx.2 c hxc))
    rw [level, C.sum_extendZero _ hxc, C.height_of_mem hxc, h1, div_self (norm_ne_zero_iff.2 h0),
      mul_one]
  · push Not at h
    rw [level, height, C.sum_extendZero_of_forall _ h, C.sum_extendZero_of_forall _ h]

/-- Over a point that is no crossing lies one point of the lifted diagram. -/
theorem mem_lift_iff {x : S} (hx : x ∈ K) (hc : ¬ IsCrossing M K x) {s : ℝ} :
    (x, s) ∈ C.lift ↔ s = C.level x := by
  constructor
  · rintro (⟨h, hs⟩ | ⟨h, hs⟩)
    · exact hs.trans (C.level_of_mem_horizontal h).symm
    · exact hs.trans (C.level_of_mem_vertical h hc).symm
  · rintro rfl
    rcases C.mem_horizontal_or_vertical hx with h | h
    · exact Or.inl ⟨h, C.level_of_mem_horizontal h⟩
    · exact Or.inr ⟨h, C.level_of_mem_vertical h hc⟩

/-- In a chart the points below the height lie on the horizontal strand. -/
theorem mem_lift_and_lt_iff {c : ι} {z : S × ℝ} (hz : z.1 ∈ (C.chart c).source) :
    (z ∈ C.lift ∧ z.2 < C.height z.1) ↔ (C.chart c z.1).im = 0 ∧ z.2 = 0 := by
  constructor
  · rintro ⟨⟨h, hs⟩ | ⟨h, hs⟩, hlt⟩
    exacts [⟨h.2 c hz, hs⟩, absurd hs hlt.ne]
  · rintro ⟨h, hs⟩
    refine ⟨Or.inl ⟨⟨(C.mem_iff c _ hz).2 (Or.inr h), fun d hd => ?_⟩, hs⟩, hs ▸ C.height_pos hz⟩
    by_cases hdc : d = c
    · exact hdc ▸ h
    · exact absurd hz fun h' => disjoint_left.1 (C.disjoint hdc) hd h'

/-- In a chart the points of positive height lie on the vertical strand. -/
theorem mem_lift_and_pos_iff {c : ι} {z : S × ℝ} (hz : z.1 ∈ (C.chart c).source) :
    (z ∈ C.lift ∧ 0 < z.2) ↔ (C.chart c z.1).re = 0 ∧ z.2 = C.height z.1 := by
  constructor
  · rintro ⟨⟨h, hs⟩ | ⟨h, hs⟩, hlt⟩
    exacts [absurd hs hlt.ne', ⟨h.2 c hz, hs⟩]
  · rintro ⟨h, hs⟩
    refine ⟨Or.inr ⟨⟨(C.mem_iff c _ hz).2 (Or.inl h), fun d hd => ?_⟩, hs⟩, hs ▸ C.height_pos hz⟩
    by_cases hdc : d = c
    · exact hdc ▸ h
    · exact absurd hz fun h' => disjoint_left.1 (C.disjoint hdc) hd h'

end CrossCharts

end Checks.ImmersedDiagram
