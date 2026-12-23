/-
The closure diagram of a braid word whose blackboard closure is a link with all framings zero.
-/
import Canon.Knot.SelfLinking
import Canon.Lemmas.Braid.ComponentWrithe
import Canon.Lemmas.Knot.FramedComponent
import Canon.Lemmas.Knot.PushoffLinkingNumber

/-!
# Zero framings and the diagram of a closed braid

If the closure of a braid, framed by the vertical field, is a framed link each component of
which has self-linking number zero, then every component of the closure diagram of any word for
that braid has writhe zero.  The Gauss linking integral of a component with its small push-off
is the invariant that carries the hypothesis to the diagram.

## Main results

* `Braid.linkingMatrix_closureDiagram_self_eq`: with one common self-linking number `z` an entry
  of the diagonal of the linking matrix of the closure diagram is `z`, or `0` on a component
  without darts.
* `Braid.linkingMatrix_closureDiagram_self_eq_zero`: the diagonal of the linking matrix of the
  closure diagram vanishes.
-/

open scoped Manifold

namespace Knot.FramedLink

/-- For a framed knot of self-linking number `z`, the Gauss linking integral with its small
push-off is `4π z`. -/
theorem IsSelfLinkingNumber.exists_linkingIntegral_pushoff_eq
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {z : ℤ} (h : K.IsSelfLinkingNumber z) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (K.toFun 0) (K.pushoff 0 ε) = 4 * Real.pi * z := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨ε₀, hε₀, fun ε h0 h1 => ?_⟩
  obtain ⟨P, hP0, hP1, hz⟩ := h ε h0 h1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have e := P.linkingIntegral_eq_four_pi_mul_linkingNumber h01
  rw [hz, hP0, hP1] at e
  exact e

end Knot.FramedLink

namespace Braid

open Diagram

variable {n p : ℕ}

/-- If a framed link all of whose components have self-linking number `z` is the blackboard
closure of the braid of a word, an entry of the diagonal of the linking matrix of the closure
diagram of the word is `z`, or `0` for a component without darts. -/
theorem linkingMatrix_closureDiagram_self_eq {w : List (Fin (n - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    (h : IsBlackboardClosure (BraidGroup.mk n (FreeGroup.mk w)) K)
    {z : ℤ} (hK : ∀ i, (K.component i).IsSelfLinkingNumber z) (a : (closureDiagram w).Component) :
    (closureDiagram w).linkingMatrix (closureOrientation w) a a = 0 ∨
      (closureDiagram w).linkingMatrix (closureOrientation w) a a = z := by
  obtain ⟨w', K', hw, hcb', hb', hiso⟩ := h
  have hmem := hcb'.mem_uprightClass
  rw [uprightClass_eq_of_mk_eq hw, ← hcb'.eq_upright hb'] at hmem
  obtain ⟨L, hL, e⟩ := hmem
  obtain ⟨σ, hσ⟩ := Knot.FramedLink.equivalent_iff.1 (e.trans hiso.equivalent)
  obtain ⟨f, hf⟩ := id hL
  have hD := hf.isProjectionOf_planeDiagram
  have hb := isBlackboard_upright L hL.isBraided
  have i1 : (upright L hL.isBraided).IsotopicB
      (Diagram.horizontalFramed L hD.deriv_horizontal) := by
    have k1 : upright L hL.isBraided = Knot.FramedLink.blackboard L Diagram.vertical
        hD.vertical_ne_smul_deriv := hb.eq_blackboard
    rw [k1]
    exact hD.blackboard_isotopic_horizontalFramed
  have hval : ∀ j, ∑ᶠ q ∈ (hf.planeDiagram).overCrossings j j,
      (hf.planeDiagram).localWrithe q = z := by
    intro j
    obtain ⟨ε₁, hε₁, h1⟩ := hD.exists_pos_linkingIntegral_pushoff_eq
      (K := Diagram.horizontalFramed L hD.deriv_horizontal)
      (fun i t => ⟨Diagram.leftNormal_apply_two _, Diagram.inner_leftNormal_self _⟩) j
    obtain ⟨ε₂, hε₂, h2⟩ := i1.exists_pos_forall_linkingIntegral_pushoff_eq
    obtain ⟨ε₃, hε₃, h3⟩ := hσ.exists_pos_forall_linkingIntegral_pushoff_eq
    obtain ⟨ε₄, hε₄, h4⟩ := (hK (σ⁻¹ j)).exists_linkingIntegral_pushoff_eq
    set ε := min (min ε₁ ε₂) (min ε₃ ε₄)
    have h0 : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
    have e1 := h1 ε h0 ((min_le_left _ _).trans (min_le_left _ _))
    have e2 := h2 ε h0 ((min_le_left _ _).trans (min_le_right _ _)) j
    have e3 := h3 ε h0 ((min_le_right _ _).trans (min_le_left _ _)) (σ⁻¹ j)
    have e4 : Knot.linkingIntegral (K.toFun (σ⁻¹ j)) (K.pushoff (σ⁻¹ j) ε) =
        4 * Real.pi * (z : ℝ) := h4 ε h0 ((min_le_right _ _).trans (min_le_right _ _))
    have e3' : Knot.linkingIntegral ((upright L hL.isBraided).toFun j)
        ((upright L hL.isBraided).pushoff j ε) =
          Knot.linkingIntegral (K.toFun (σ⁻¹ j)) (K.pushoff (σ⁻¹ j) ε) := by
      have hj : σ (σ⁻¹ j) = j := Equiv.apply_symm_apply σ j
      conv_lhs => rw [← hj]
      exact e3
    rw [← e2, e3', e4] at e1
    exact_mod_cast (mul_left_cancel₀ (by positivity) e1).symm
  change (closureDiagram w).linking (closureOrientation w) a a = 0 ∨
    (closureDiagram w).linking (closureOrientation w) a a = z
  by_cases ha : ∃ d, (closureDiagram w).componentOf d = a
  · obtain ⟨d, rfl⟩ := ha
    rw [(hf.isMarking hD).linking_self_eq_finsum d]
    exact Or.inr (hval _)
  · refine Or.inl (Finset.sum_eq_zero fun c hc => absurd ⟨_, (Finset.mem_filter.1 hc).2.1⟩ ha)

/-- If a framed link all of whose components have self-linking number zero is the blackboard
closure of the braid of a word, the closure diagram of the word has a linking matrix with zero
diagonal. -/
theorem linkingMatrix_closureDiagram_self_eq_zero {w : List (Fin (n - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    (h : IsBlackboardClosure (BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK : ∀ i, (K.component i).IsSelfLinkingNumber 0) (a : (closureDiagram w).Component) :
    (closureDiagram w).linkingMatrix (closureOrientation w) a a = 0 :=
  (linkingMatrix_closureDiagram_self_eq h hK a).elim id id

end Braid
