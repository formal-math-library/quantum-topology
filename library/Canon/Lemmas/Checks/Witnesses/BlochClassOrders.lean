import Canon.Hyperbolic.RefinedBlochInvariant
import Canon.RingTheory.KTheory.PreBloch.Sanity

/-!
# The Bloch invariant as a sum of cross-ratios without signs

The class of a degree-one ideal triangulation is defined with the tetrahedra in the order of their
vertices, a sign recording whether this order agrees with the orientation.  Neumann and Yang take
the vertices of each ideal simplex in an order that agrees with the orientation and add up the
symbols of the cross-ratios.  Both sums are the same, whichever such orders are taken.

## Main results

* `Checks.BlochClassOrders.symbol_shape_comp_perm`: permuting the vertices of an ideal tetrahedron
  multiplies the symbol of its cross-ratio by the sign of the permutation.
* `Checks.BlochClassOrders.blochClass_eq_sum_symbol`: the class is the sum of the symbols
  of the cross-ratios for orders of the vertices that agree with the orientation.
-/

namespace Checks.BlochClassOrders

open PreBloch

/-- Permuting the vertices of an ideal tetrahedron multiplies the symbol of its shape by the sign
of the permutation. -/
theorem symbol_shape_comp_perm (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v)
    (σ : Equiv.Perm (Fin 4)) :
    Group.symbol (shape (v ∘ σ) (hv.comp σ.injective)) =
      (Equiv.Perm.sign σ : ℤ) • Group.symbol (shape v hv) := by
  obtain ⟨he, ho⟩ := PreBlochSanity.shape_comp_perm v hv σ
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := PreBlochSanity.symbol_invsim (shape v hv)
  rw [← PreBlochSanity.symbolExt_coe (shape (v ∘ σ) _)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, Units.val_one, one_smul]
    rcases he h with e | e | e <;> rw [e]
    exacts [PreBlochSanity.symbolExt_coe _, h₁, h₂]
  · rw [h, Units.val_neg, Units.val_one, neg_one_smul]
    rcases ho h with e | e | e <;> rw [e]
    exacts [h₃, h₄, h₅]

end Checks.BlochClassOrders

namespace Checks.BlochClassOrders

open Hyperbolic Hyperbolic.DegreeOneTriangulation

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- **The Bloch invariant.**  Let the vertices of each tetrahedron be taken in an order that agrees
with the orientation of the gluing.  Then the class is `∑ [zⱼ]`, where `zⱼ` is the cross-ratio of
the `j`-th ideal simplex in that order. -/
theorem blochClass_eq_sum_symbol (R : DegreeOneTriangulation Γ)
    (σ : Fin R.gluing.numTet → Equiv.Perm (Fin 4))
    (hσ : ∀ t, (Equiv.Perm.sign (σ t) : ℤ) = R.sign t) :
    R.blochClass = ∑ t, PreBloch.Group.symbol (PreBloch.shape (R.idealization.point t ∘ σ t)
      ((R.idealization.distinct t).comp (σ t).injective)) :=
  Finset.sum_congr rfl fun t _ => by
    rw [Checks.BlochClassOrders.symbol_shape_comp_perm, hσ]
    rfl

/-- Such orders exist. -/
theorem exists_sign_eq (R : DegreeOneTriangulation Γ) :
    ∃ σ : Fin R.gluing.numTet → Equiv.Perm (Fin 4),
      ∀ t, (Equiv.Perm.sign (σ t) : ℤ) = R.sign t := by
  have h : ∀ t, ∃ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) = R.sign t := fun t => by
    rcases R.isOrientation.1 t with e | e <;> rw [e]
    · exact ⟨1, by simp⟩
    · exact ⟨Equiv.swap 0 1, by rw [Equiv.Perm.sign_swap (by decide)]; rfl⟩
  exact ⟨fun t => (h t).choose, fun t => (h t).choose_spec⟩

end Checks.BlochClassOrders
