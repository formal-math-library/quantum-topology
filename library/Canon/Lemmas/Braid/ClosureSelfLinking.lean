/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ComponentWrithe

/-!
# The self-linking numbers of a closed braid

## Main results

* `Braid.IsClosedBraidFrom.exists_pos_linkingIntegral_pushoff_eq`: the self-linking integrals of
  the closed braid with the vertical field.
-/

open scoped Manifold

namespace Braid

open ReshetikhinTuraev

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}

/-- **The self-linking numbers of a closed braid with the vertical field** are the diagonal
entries of the linking matrix of the word: for small `ε > 0` the Gauss linking integral of a
component with its push-off by `ε` is `4π` times this entry. -/
theorem IsClosedBraidFrom.exists_pos_linkingIntegral_pushoff_eq
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (h : IsClosedBraidFrom w f K.toLink)
    (hb : K.IsBlackboard) (c : Fin m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun c) (K.pushoff c ε) =
        4 * Real.pi * linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)) := by
  have hD := h.isProjectionOf_planeDiagram
  have hiso : K.IsotopicB (Diagram.horizontalFramed K.toLink hD.deriv_horizontal) := by
    have k1 : K = Knot.FramedLink.blackboard K.toLink Diagram.vertical
        hD.vertical_ne_smul_deriv := hb.eq_blackboard
    have h1 := hD.blackboard_isotopic_horizontalFramed
    rwa [← k1] at h1
  obtain ⟨ε₁, hε₁, e1⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, e2⟩ := hD.exists_pos_linkingIntegral_pushoff_eq
    (K := Diagram.horizontalFramed K.toLink hD.deriv_horizontal)
    (fun i t => ⟨Diagram.leftNormal_apply_two _, Diagram.inner_leftNormal_self _⟩) c
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle => ?_⟩
  rw [e1 ε hε (hle.trans (min_le_left _ _)) c, e2 ε hε (hle.trans (min_le_right _ _))]
  choose lab hlab hlabu using h.1
  have hinv : ∀ k, lab (strandPerm w k) = lab k := fun k => (hlabu (strandPerm w k) (lab k)
    ((hlab k).trans (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ k)))).symm
  have hbase : ∀ i, lab (f i) = i := fun i =>
    (hlabu (f i) i (Equiv.Perm.SameCycle.refl _ _)).symm
  congr 2
  rw [linkingMatrix_self_eq_weightedExponent h.1 hinv hbase c]
  have hfun : (fun x y : Fin m => if x = c ∧ y = c then (1 : ℤ) else 0) =
      fun x y => if x = y then (if x = c then 1 else 0) else 0 := by
    funext x y
    split_ifs with h1 h2 h3 <;> grind
  rw [hfun, h.weightedExponent_diag hD hinv hbase fun x => if x = c then 1 else 0]
  simp

end Braid
