/-
The self-linking integral of the blackboard framing of a link over a plane diagram; the writhe of
a blackboard diagram is an invariant of the framed link.
-/
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.VerticalSelfLinking
import Canon.Lemmas.Knot.FramedLinking

/-!
# The writhe and the blackboard framing

Let a plane diagram `D` be the vertical projection of a link `L` in `ℝ³`.  The Gauss linking
integral of a component of `L` and of a slightly lifted copy is `4π` times the signed number of the
self-crossings of its curve (`Canon.Lemmas.Diagram.VerticalSelfLinking`).  The vertical field and a
horizontal field perpendicular to the link give isotopic framed links, so the same holds for the
push-off along such a field: the self-linking number of the blackboard framing of a component is
the writhe of its curve.  Together with the formula for the Gauss linking integral of two different
components this writes `4π` times the writhe of `D` as a sum of linking integrals, all of them
invariants of the framed link.

## Main results

* `Diagram.PlaneDiagram.IsProjectionOf.exists_pos_linkingIntegral_pushoff_eq`,
  `Diagram.PlaneDiagram.IsProjectionOf.exists_pos_linkingIntegral_pushoff`: the Gauss linking
  integral of a component of a link over `D` and its push-off by a small amount along a horizontal
  field perpendicular to the link is `4π` times the signed number of the self-crossings of its
  curve; for a knot this is the writhe.
* `Diagram.PlaneDiagram.IsProjectionOf.writhe_eq_of_framed_isotopic`,
  `Diagram.PlaneDiagram.IsProjectionOf.writhe_eq_of_framed_equivalent`: diagrams whose
  horizontally framed links are isotopic, or equivalent, as framed links have the same writhe.
-/

open Set

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ} {D : PlaneDiagram n}

/-! ### The push-off along a horizontal field -/

/-- **The self-linking integral of the blackboard framing of a component.**  Let a plane diagram
`D` be the vertical projection of the link of a framed link `K` whose field is horizontal and
perpendicular to the link.  Then for every small `ε > 0` the Gauss linking integral of the
component `i` and of its push-off by `ε` along the field is `4π` times the sum of the local writhes
of the crossings of the curve `i` of `D` with itself. -/
theorem IsProjectionOf.exists_pos_linkingIntegral_pushoff_eq
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    (i : Fin n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun i) (K.pushoff i ε) =
        4 * Real.pi * ((∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p : ℤ) : ℝ) := by
  have hiso : (Knot.FramedLink.blackboard K.toLink vertical hD.vertical_ne_smul_deriv).IsotopicB K :=
    hD.blackboard_isotopic_horizontalFramed.trans (hD.isotopic_horizontalFramed hK).symm
  obtain ⟨ε₁, hε₁, heq⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨u₀, hu₀, hv⟩ := hD.exists_pos_linkingIntegral_self_add_vertical i
  refine ⟨min ε₁ (u₀ / 2), lt_min hε₁ (half_pos hu₀), fun ε hε hε' => ?_⟩
  rw [← heq ε hε (hε'.trans (min_le_left _ _)) i]
  exact hv ε hε (lt_of_le_of_lt (hε'.trans (min_le_right _ _)) (half_lt_self hu₀))

/-- **The self-linking integral of the blackboard framing is the writhe.**  Let a knot diagram `D`
be the vertical projection of the knot of a framed knot `K` whose field is horizontal and
perpendicular to the knot.  Then for every small `ε > 0` the Gauss linking integral of the knot and
of its push-off by `ε` along the field is `4π` times the writhe of `D`. -/
theorem IsProjectionOf.exists_pos_linkingIntegral_pushoff {D : PlaneDiagram 1}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hD : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun 0) (K.pushoff 0 ε) = 4 * Real.pi * (D.writhe : ℝ) := by
  rw [writhe, ← D.overCrossings_of_knot]
  exact hD.exists_pos_linkingIntegral_pushoff_eq hK 0

/-! ### The writhe is an invariant of the blackboard framed link -/

/-- The signed number of the crossings at which one curve passes over another, and of the
self-crossings of a curve, is an invariant of the blackboard framed link: it is the same for two
plane diagrams that are the vertical projections of the links of two framed links with horizontal
fields perpendicular to the links, if the two framed links are isotopic as framed links. -/
theorem IsProjectionOf.finsum_overCrossings_eq_of_framed_isotopic {D' : PlaneDiagram n}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    (hD' : D'.IsProjectionOf K'.toLink)
    (hK' : ∀ i t, K'.framing i t 2 = 0 ∧ inner ℝ (K'.framing i t) (deriv (K'.toFun i) t) = 0)
    (h : K.IsotopicB K') (i j : Fin n) :
    ∑ᶠ p ∈ D.overCrossings i j, D.localWrithe p =
      ∑ᶠ p ∈ D'.overCrossings i j, D'.localWrithe p := by
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨ε₁, hε₁, h1⟩ := hD.exists_pos_linkingIntegral_pushoff_eq hK i
    obtain ⟨ε₂, hε₂, h2⟩ := hD'.exists_pos_linkingIntegral_pushoff_eq hK' i
    obtain ⟨ε₃, hε₃, h3⟩ := h.exists_pos_forall_linkingIntegral_pushoff_eq
    set ε := min ε₁ (min ε₂ ε₃) with hε
    have hε0 : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
    have e1 := h1 ε hε0 (min_le_left _ _)
    have e2 := h2 ε hε0 ((min_le_right _ _).trans (min_le_left _ _))
    have e3 := h3 ε hε0 ((min_le_right _ _).trans (min_le_right _ _)) i
    rw [e1, e2] at e3
    exact_mod_cast mul_left_cancel₀ hpi e3
  · have e := h.toLink.linkingIntegral_eq hij
    rw [hD.linkingIntegral_eq_over hij, hD'.linkingIntegral_eq_over hij,
      ← D.overCrossings_of_ne hij, ← D'.overCrossings_of_ne hij] at e
    exact_mod_cast mul_left_cancel₀ hpi e

/-- **The writhe is an invariant of the blackboard framed link.**  If two plane diagrams are the
vertical projections of the links of two framed links with horizontal fields perpendicular to the
links, and the two framed links are isotopic as framed links, then the two diagrams have the same
writhe. -/
theorem IsProjectionOf.writhe_eq_of_framed_isotopic {D' : PlaneDiagram n}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    (hD' : D'.IsProjectionOf K'.toLink)
    (hK' : ∀ i t, K'.framing i t 2 = 0 ∧ inner ℝ (K'.framing i t) (deriv (K'.toFun i) t) = 0)
    (h : K.IsotopicB K') : D.writhe = D'.writhe := by
  rw [D.writhe_eq_sum_overCrossings, D'.writhe_eq_sum_overCrossings]
  exact Finset.sum_congr rfl fun q _ =>
    hD.finsum_overCrossings_eq_of_framed_isotopic hK hD' hK' h q.1 q.2

/-- **The writhe is an invariant of the blackboard framed oriented link.**  If two plane diagrams
are the vertical projections of the links of two framed links with horizontal fields perpendicular
to the links, and the two framed links are equivalent as framed oriented links, that is, isotopic
after a relabelling of the components, then the two diagrams have the same writhe. -/
theorem IsProjectionOf.writhe_eq_of_framed_equivalent {D' : PlaneDiagram n}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    (hD' : D'.IsProjectionOf K'.toLink)
    (hK' : ∀ i t, K'.framing i t 2 = 0 ∧ inner ℝ (K'.framing i t) (deriv (K'.toFun i) t) = 0)
    (h : K.Equivalent K') : D.writhe = D'.writhe := by
  obtain ⟨σ, hσ⟩ := Knot.FramedLink.equivalent_iff.1 h
  rw [← D.writhe_reindex σ]
  exact (hD.reindex σ).writhe_eq_of_framed_isotopic (K := K.reindex σ)
    (fun i t => hK (σ i) t) hD' hK' hσ

end PlaneDiagram

end Diagram
