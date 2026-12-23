/-
The framed links that a plane diagram presents with its blackboard framing.
-/
import Canon.Diagram.Blackboard
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.FramedReidemeister
import Canon.Lemmas.Knot.FramedTwistLinking

/-!
# Blackboard framings and self-linking numbers

A framing of a link in `ℝ³` is determined up to isotopy by the self-linking number of each
component. The blackboard framing of a plane diagram is the framing for which the self-linking
number of a component is the number of the crossings of its curve with itself, counted with signs.
For a knot this number is the writhe. Since kinks change the writhe, every framed knot has a
diagram with the blackboard framing.

## Main results

* `Diagram.PlaneDiagram.exists_isotopicB_isBlackboardProjectionOf_iff`: the framed links with a
  given blackboard picture.
* `Diagram.PlaneDiagram.exists_isBlackboardProjectionOf_isotopicB`: every framed knot has one.
* `Diagram.PlaneDiagram.exists_forall_isotopicB_iff`: a diagram is the picture of one isotopy class
  of framed links.
-/

open Filter Topology
open scoped Manifold ContDiff Real

namespace Diagram.PlaneDiagram

variable {n : ℕ}

/-- **The blackboard framing by self-linking numbers.** A framed link is isotopic to one that the
plane diagram `D` presents with its blackboard framing if and only if `D` is a diagram of the link
and every component links its small push-offs along the field as many times as its curve in `D`
crosses itself, counted with signs. -/
theorem exists_isotopicB_isBlackboardProjectionOf_iff {D : PlaneDiagram n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} :
    (∃ K', K.IsotopicB K' ∧ D.IsBlackboardProjectionOf K') ↔
      D.IsDiagramOf K.toLink ∧ ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Knot.linkingIntegral (K.toFun i) (K.pushoff i ε) =
          4 * π * ((∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p : ℤ) : ℝ) := by
  constructor
  · rintro ⟨K', hK, h⟩
    refine ⟨h.1.isDiagramOf_iff_isotopic.2 hK.toLink, fun i => ?_⟩
    obtain ⟨ε₁, h₁, e₁⟩ := hK.exists_pos_forall_linkingIntegral_pushoff_eq
    obtain ⟨ε₂, h₂, e₂⟩ := h.1.exists_pos_linkingIntegral_pushoff_eq h.2 i
    filter_upwards [Ioc_mem_nhdsGT h₁, Ioc_mem_nhdsGT h₂] with ε hε hε'
    exact (e₁ ε hε.1 hε.2 i).trans (e₂ ε hε'.1 hε'.2)
  · rintro ⟨hD, hK⟩
    obtain ⟨L, hL⟩ := D.exists_isProjectionOf
    have h : D.IsBlackboardProjectionOf (horizontalFramed L hL.deriv_horizontal) :=
      ⟨hL, fun _ _ => ⟨rfl, inner_leftNormal_self _⟩⟩
    refine ⟨_, Knot.FramedLink.isotopic_of_isotopic_toLink_of_linkingIntegral_eq
      (hL.isDiagramOf_iff_isotopic.1 hD) ?_, h⟩
    obtain ⟨ε₀, h₀, e₀⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_all.2 fun i => by
      obtain ⟨ε₂, h₂, e₂⟩ := h.1.exists_pos_linkingIntegral_pushoff_eq h.2 i
      filter_upwards [hK i, Ioc_mem_nhdsGT h₂] with ε hε hε'
      exact hε.trans (e₂ ε hε'.1 hε'.2).symm)
    exact ⟨ε₀, h₀, fun ε hε hε' => e₀ ⟨hε, hε'⟩⟩

/-- **Every framed knot has a plane diagram with the blackboard framing**: up to isotopy it is
presented by a diagram with enough kinks. -/
theorem exists_isBlackboardProjectionOf_isotopicB
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (D : PlaneDiagram 1) (K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
      K.IsotopicB K' ∧ D.IsBlackboardProjectionOf K' := by
  obtain ⟨L, D₀, hL, hD₀⟩ := K.toLink.exists_isProjectionOf_isotopic
  obtain ⟨K₀, rfl, hK₀⟩ := K.exists_isotopic_of_link_isotopic hL
  obtain ⟨k, hk⟩ := K₀.exists_isotopic_twist (horizontalFramed K₀.toLink hD₀.deriv_horizontal)
    fun _ _ => rfl
  obtain ⟨D, hD, h⟩ := exists_writhe_eq_add D₀ (k 0)
  refine ⟨D, exists_isotopicB_isBlackboardProjectionOf_iff.2 ⟨(h _).1 ⟨_, hL, hD₀⟩, fun i => ?_⟩⟩
  obtain ⟨ε₁, h₁, e₁⟩ := (hK₀.trans hk).exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, h₂, e₂⟩ := (horizontalFramed K₀.toLink
    hD₀.deriv_horizontal).exists_pos_forall_linkingIntegral_pushoff_twist k
  obtain ⟨ε₃, h₃, e₃⟩ := hD₀.exists_pos_linkingIntegral_pushoff
    (K := horizontalFramed K₀.toLink hD₀.deriv_horizontal)
    fun _ _ => ⟨rfl, inner_leftNormal_self _⟩
  filter_upwards [Ioc_mem_nhdsGT h₁, Ioc_mem_nhdsGT h₂, Ioc_mem_nhdsGT h₃] with ε hε₁ hε₂ hε₃
  obtain rfl := Subsingleton.elim 0 i
  rw [overCrossings_of_knot, ← writhe, hD, e₁ ε hε₁.1 hε₁.2 0]
  refine (e₂ ε hε₂.1 hε₂.2 0).trans ?_
  rw [e₃ ε hε₃.1 hε₃.2]
  push_cast
  ring

/-- **A plane diagram with its blackboard framing presents one framed link up to isotopy**: it is
the picture of a framed link `K`, and the framed links isotopic to one with this picture are those
isotopic to `K`. -/
theorem exists_forall_isotopicB_iff (D : PlaneDiagram n) :
    ∃ K, D.IsBlackboardProjectionOf K ∧ ∀ K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n,
      (∃ K'', K'.IsotopicB K'' ∧ D.IsBlackboardProjectionOf K'') ↔ K'.IsotopicB K := by
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  have h : D.IsBlackboardProjectionOf (horizontalFramed L hL.deriv_horizontal) :=
    ⟨hL, fun _ _ => ⟨rfl, inner_leftNormal_self _⟩⟩
  refine ⟨_, h, fun K' => ⟨fun ⟨K'', hK, h'⟩ => ?_, fun hK => ⟨_, hK, h⟩⟩⟩
  exact hK.trans ((h'.1.isotopic_horizontalFramed h'.2).trans (h'.1.horizontalFramed_isotopic hL))

end Diagram.PlaneDiagram
