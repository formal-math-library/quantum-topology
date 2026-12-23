/-
The bands at height one that cut the outer side of a tubed surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Lift
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# Cutting at height one

In a tubed position the points of height one over a closed set of the torus are a collared set in
any part of the space that is, above height zero, the cylinder over that set: the circles in the
tubed surface and the bands in its outer side.  The outer side is the union of what is below a
height and what is above a lower one, which meet in a product of bands.

## Main definitions

* `CyclicSurgery.TubedPosition.levelCut`: the collared set at height one.
* `CyclicSurgery.TubedPosition.below`, `above`: the parts below and above a height.
-/

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace CyclicSurgery.TubedPosition

variable {W : Type*} [TopologicalSpace W] (P : TubedPosition W) {Z : Set W}
  {K : Set (Circle × Circle)}

/-- The part of a set at height one in the chart. -/
def level (Z : Set W) (K : Set (Circle × Circle)) : Set Z :=
  Subtype.val ⁻¹' (P.chart '' (K ×ˢ {1}))

theorem mem_level {x : Z} : x ∈ P.level Z K ↔ ∃ q ∈ K, P.chart (q, 1) = x := by
  constructor
  · rintro ⟨⟨q, h⟩, ⟨hq, rfl : h = 1⟩, e⟩
    exact ⟨q, hq, e⟩
  · rintro ⟨q, hq, e⟩
    exact ⟨(q, 1), ⟨hq, rfl⟩, e⟩

/-- The torus coordinates of a point at height one. -/
def levelCoord (hZ : ∀ q : Circle × Circle, ∀ h : ℝ, 0 < h → (P.chart (q, h) ∈ Z ↔ q ∈ K)) :
    K ≃ₜ P.level Z K :=
  let φ : K → Z := fun q => ⟨P.chart (q, 1), (hZ q 1 one_pos).2 q.2⟩
  have hφ : IsEmbedding φ := IsEmbedding.of_comp
    ((P.isOpenEmbedding_chart.continuous.comp (by fun_prop)).subtype_mk _) continuous_subtype_val
    (P.isOpenEmbedding_chart.isEmbedding.comp
      ((isEmbedding_prodMkLeft (1 : ℝ)).comp IsEmbedding.subtypeVal))
  hφ.toHomeomorph.trans (Homeomorph.setCongr (by
    ext x
    rw [mem_level]
    exact ⟨fun ⟨q, hq⟩ => ⟨q, q.2, congrArg Subtype.val hq⟩,
      fun ⟨q, hq, e⟩ => ⟨⟨q, hq⟩, Subtype.ext e⟩⟩))

variable (hZ : ∀ q : Circle × Circle, ∀ h : ℝ, 0 < h → (P.chart (q, h) ∈ Z ↔ q ∈ K))

theorem coe_levelCoord (q : K) : ((P.levelCoord hZ q : Z) : W) = P.chart (q, 1) := rfl

/-- The points of height one over a closed set of the torus, with the heights about them. -/
def levelCut (hK : IsClosed K) : Canon.TwoSidedCut Z where
  surface := P.level Z K
  collar z := ⟨P.chart ((P.levelCoord hZ).symm z.1, exp z.2),
    (hZ _ _ (exp_pos _)).2 ((P.levelCoord hZ).symm z.1).2⟩
  isCompact := by
    rw [isCompact_iff_compactSpace]
    have := isCompact_iff_compactSpace.1 hK.isCompact
    exact (P.levelCoord hZ).compactSpace
  isOpenEmbedding := by
    refine ⟨IsEmbedding.of_comp ((P.isOpenEmbedding_chart.continuous.comp (by fun_prop)).subtype_mk _)
      continuous_subtype_val (P.isOpenEmbedding_chart.isEmbedding.comp ?_), ?_⟩
    · exact ((IsEmbedding.subtypeVal.comp (P.levelCoord hZ).symm.isEmbedding).prodMap
        Real.isOpenEmbedding_exp.isEmbedding)
    · convert (P.isOpenEmbedding_chart.isOpenMap _ (isOpen_univ.prod
        (isOpen_Ioi (a := (0 : ℝ))))).preimage (continuous_subtype_val (p := (· ∈ Z))) using 1
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨(_, exp z.2), ⟨trivial, exp_pos z.2⟩, rfl⟩
      · rintro ⟨⟨q, h⟩, ⟨-, hh : 0 < h⟩, e⟩
        have hq : q ∈ K := (hZ q h hh).1 (by rw [e]; exact x.2)
        refine ⟨(P.levelCoord hZ ⟨q, hq⟩, log h), Subtype.ext ?_⟩
        simp [exp_log hh, e]
  collar_zero s := Subtype.ext (by
    conv_rhs => rw [← (P.levelCoord hZ).apply_symm_apply s]
    rw [coe_levelCoord]
    simp)

theorem levelCut_collar (hK : IsClosed K) (s : (P.levelCut hZ hK).surface) {q : Circle × Circle}
    (e : P.chart (q, 1) = ((s : Z) : W)) (t : ℝ) :
    (((P.levelCut hZ hK).collar (s, t) : Z) : W) = P.chart (q, exp t) := by
  have hq : q ∈ K := (hZ q 1 one_pos).1 (by rw [e]; exact s.1.2)
  have h : (P.levelCoord hZ).symm s = ⟨q, hq⟩ :=
    (Homeomorph.symm_apply_eq _).2 (Subtype.ext (Subtype.ext e.symm))
  show P.chart ((P.levelCoord hZ).symm s, exp t) = _
  rw [h]

omit hZ

theorem isClosed_zero_set : IsClosed {q : Circle × Circle | ((q.2 : ℂ) ^ P.num).im = 0} :=
  isClosed_eq (by fun_prop) continuous_const

theorem isClosed_nonneg_set : IsClosed {q : Circle × Circle | 0 ≤ ((q.2 : ℂ) ^ P.num).im} :=
  isClosed_le continuous_const (by fun_prop)

theorem chart_mem_tubed_iff_of_pos (q : Circle × Circle) (h : ℝ) (hh : 0 < h) :
    P.chart (q, h) ∈ P.tubed ↔ q ∈ {q : Circle × Circle | ((q.2 : ℂ) ^ P.num).im = 0} := by
  simp [chart_mem_tubed, hh.le, hh.ne']

theorem chart_mem_outer_iff_of_pos (q : Circle × Circle) (h : ℝ) (hh : 0 < h) :
    P.chart (q, h) ∈ P.outer ↔ q ∈ {q : Circle × Circle | 0 ≤ ((q.2 : ℂ) ^ P.num).im} := by
  simp [chart_mem_outer, hh.not_ge]

/-- The circles of the tubed surface at height one. -/
def circles : Canon.TwoSidedCut P.tubed :=
  P.levelCut P.chart_mem_tubed_iff_of_pos P.isClosed_zero_set

/-- The bands of the outer side at height one. -/
def bands : Canon.TwoSidedCut P.outer :=
  P.levelCut P.chart_mem_outer_iff_of_pos P.isClosed_nonneg_set

/-- The points of the outer side below a height. -/
def below (a : ℝ) : Set P.outer :=
  {x | (x : W) ∈ P.solid ∨ ∃ q, q.2 < a ∧ P.chart q = x}

/-- The points of the outer side above a height. -/
def above (b : ℝ) : Set P.outer :=
  {x | (x : W) ∉ P.solid ∧ ∀ q, P.chart q = x → b < q.2}

theorem isOpen_below {a : ℝ} (ha : 0 < a) : IsOpen (P.below a) := by
  have h : P.below a = Subtype.val ⁻¹' ((P.pieceOne ∪ P.pieceTwo)ᶜ ∪
      P.chart '' {q | q.2 < a}) := by
    ext x
    constructor
    · rintro (h | ⟨q, hq, e⟩)
      · by_cases hx : (x : W) ∈ P.pieceOne ∪ P.pieceTwo
        · obtain ⟨q, hq⟩ := P.solid_inter ⟨h, hx⟩
          exact .inr ⟨q, ((P.chart_mem_solid q).1 (hq ▸ h)).trans_lt ha, hq⟩
        · exact .inl hx
      · exact .inr ⟨q, hq, e⟩
    · rintro (h | ⟨q, hq, e⟩)
      · refine .inl ?_
        rcases (P.union_eq_univ ▸ mem_univ (x : W) : (x : W) ∈ P.solid ∪ P.pieceOne ∪ P.pieceTwo)
          with (h' | h') | h'
        exacts [h', absurd (.inl h') h, absurd (.inr h') h]
      · exact .inr ⟨q, hq, e⟩
  rw [h]
  exact ((P.isClosed_pieceOne.union P.isClosed_pieceTwo).isOpen_compl.union
    (P.isOpenEmbedding_chart.isOpenMap _
      (isOpen_lt continuous_snd continuous_const))).preimage continuous_subtype_val

theorem isOpen_above [T2Space W] (b : ℝ) : IsOpen (P.above b) := by
  have h : P.above b = Subtype.val ⁻¹'
      (P.solid ∪ P.chart '' (univ ×ˢ Icc 0 b))ᶜ := by
    ext x
    rw [mem_preimage, mem_compl_iff, mem_union, not_or]
    refine and_congr_right fun hs => ⟨fun h ⟨q, hq, e⟩ => (h q e).not_ge hq.2.2, fun h q e => ?_⟩
    by_contra hb
    refine h ⟨q, ⟨trivial, le_of_lt ?_, not_lt.1 hb⟩, e⟩
    rw [← not_le]
    exact fun h0 => hs (e ▸ (P.chart_mem_solid q).2 h0)
  rw [h]
  exact (P.isClosed_solid.union ((isCompact_univ.prod isCompact_Icc).image
    P.isOpenEmbedding_chart.continuous).isClosed).isOpen_compl.preimage continuous_subtype_val

theorem below_union_above {a b : ℝ} (hab : b < a) : P.below a ∪ P.above b = univ :=
  eq_univ_of_forall fun x => by
    by_cases hs : (x : W) ∈ P.solid
    · exact .inl (.inl hs)
    by_cases h : ∀ q, P.chart q = x → b < q.2
    · exact .inr ⟨hs, h⟩
    push Not at h
    obtain ⟨q, e, hq⟩ := h
    exact .inl (.inr ⟨q, hq.trans_lt hab, e⟩)

theorem below_inter_above {a b : ℝ} {x : P.outer} (hx : x ∈ P.below a ∩ P.above b) :
    ∃ q, P.chart q = x ∧ b < q.2 ∧ q.2 < a ∧ 0 < q.2 ∧ 0 ≤ ((q.1.2 : ℂ) ^ P.num).im := by
  obtain ⟨hB, hs, hA⟩ := hx
  obtain ⟨q, hq, e⟩ := hB.resolve_left hs
  have h0 : 0 < q.2 := not_le.1 fun h => hs (e ▸ (P.chart_mem_solid q).2 h)
  refine ⟨q, e, hA q e, hq, h0, ?_⟩
  have hout := (P.chart_mem_outer q).1 (e ▸ x.2)
  exact hout.resolve_left h0.not_ge

theorem compl_bands : P.bands.surfaceᶜ ⊆ P.below 1 ∪ P.above 1 := by
  intro x hx
  by_cases hs : (x : W) ∈ P.solid
  · exact .inl (.inl hs)
  by_cases h : ∀ q, P.chart q = x → 1 < q.2
  · exact .inr ⟨hs, h⟩
  push Not at h
  obtain ⟨⟨q, r⟩, e, hq⟩ := h
  rcases hq.lt_or_eq with hq | rfl
  · exact .inl (.inr ⟨_, hq, e⟩)
  · refine absurd (P.mem_level.2 ⟨q, ?_, e⟩) hx
    exact (P.chart_mem_outer_iff_of_pos q 1 one_pos).1 (e ▸ x.2)

theorem disjoint_below_above (a : ℝ) : Disjoint (P.below a) (P.above a) :=
  disjoint_left.2 fun _ hB ⟨hs, hA⟩ => by
    obtain ⟨q, hq, e⟩ := hB.resolve_left hs
    exact (hA q e).not_gt hq

theorem below_subset_solid_union_range {a : ℝ} {x : P.outer} (hx : x ∈ P.below a) :
    (x : W) ∈ P.solid ∪ range P.chart :=
  hx.imp id fun ⟨q, _, e⟩ => ⟨q, e⟩

theorem above_subset_manifold {b : ℝ} {x : P.outer} (hx : x ∈ P.above b) :
    (x : W) ∈ P.pieceOne ∪ P.pieceTwo :=
  x.2.elim (fun h => absurd h hx.1) .inr

end CyclicSurgery.TubedPosition
