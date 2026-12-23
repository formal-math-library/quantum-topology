import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.OrientationSubgroup

/-!
# Isometries of the upper half-space: elements of finite order

Facts about all isometries of hyperbolic 3-space, orientation reversing ones included, carried
over from the second model along the identity of the coordinates.

## Main results

* `Export.mul_self_mem_orientationPreserving`: the square of an isometry is a Poincaré extension.
* `Export.eq_one_of_isOfFinOrder_of_free`: a free group of isometries is torsion-free.
-/

noncomputable section

open Hyperbolic

namespace Export

/-- An isometry corresponds to a Poincaré extension of the second model exactly when it is one. -/
theorem isometryGroupEquiv_mem_range_iff {e : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    isometryGroupEquiv e ∈ Canon.UpperHalfSpace3.toIsometryEquiv.range ↔
      e ∈ orientationPreserving :=
  ⟨fun ⟨g, hg⟩ => ⟨g, isometryGroupEquiv.injective ((isometryGroupEquiv_moebius g).trans hg)⟩,
    fun ⟨g, hg⟩ => ⟨g, by rw [← hg, isometryGroupEquiv_moebius]⟩⟩

/-- The square of an isometry is a Poincaré extension. -/
theorem mul_self_mem_orientationPreserving (e : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    e * e ∈ orientationPreserving := by
  by_cases he : e ∈ orientationPreserving
  · exact mul_mem he he
  · rw [← isometryGroupEquiv_mem_range_iff] at he ⊢
    rw [map_mul]
    exact Canon.UpperHalfSpace3.mul_mem_range_of_notMem he he

/-- A group of isometries in which only the identity fixes a point has no element of finite
order but the identity: the square of such an element is a Poincaré extension, hence trivial, and
an involution fixes a midpoint. -/
theorem eq_one_of_isOfFinOrder_of_free {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    {e : UpperHalfSpace ≃ᵢ UpperHalfSpace} (he : e ∈ Γ) (hfin : IsOfFinOrder e) : e = 1 := by
  have hsq : e * e = 1 :=
    eq_one_of_isOfFinOrder_of_forall_fixed_eq_one (Γ := Γ ⊓ orientationPreserving) inf_le_right
      (fun g hg => hfree g hg.1) ⟨mul_mem he he, mul_self_mem_orientationPreserving e⟩
      ((Commute.refl e).isOfFinOrder_mul hfin hfin)
  obtain ⟨p, hp⟩ := exists_apply_eq_self_of_mul_self_eq_one hsq
  exact hfree e he p hp

end Export

end
