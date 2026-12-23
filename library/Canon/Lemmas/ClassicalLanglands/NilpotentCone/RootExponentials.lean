/-
The adjoint representation realises the exponentials of root vectors.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdjointExponential
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.CartanConjugate
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Sl2Points

/-!
# Exponentials of root vectors

In characteristic zero an eigenvector `ξ` of nonzero eigenvalue of a bracket in the Lie algebra of
an affine algebraic group acts nilpotently by `ad`, and `exp (s ad ξ)` is the adjoint action of
the point `exp (s ξ)`.

## Main results

* `HopfAlgebra.hasExponentials_adjointRepresentation`: the hypothesis of conjugacy by dominance.
-/

noncomputable section

open WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {H : Type*} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The adjoint representation realises the exponentials of the eigenvectors of nonzero
eigenvalue. -/
theorem hasExponentials_adjointRepresentation :
    LieAlgebra.HasExponentials (lieAdjointRepresentation k H) := by
  intro h x a ha hx
  have hnil : IsNilpotent (LieAlgebra.ad k (PointDerivation k H) x) :=
    isNilpotent_of_lie_eq_smul (H := LieAlgebra.ad k (PointDerivation k H) h) ha (by
      rw [← map_smul, ← hx, LieHom.map_lie, Ring.lie_def])
  obtain ⟨N, hN⟩ := hnil
  refine ⟨N, hN, fun s => ⟨toConv (expPoint x (exists_iterate_invariantDerivation_eq_zero ha hx) s),
    LinearMap.ext fun η => ?_⟩⟩
  have hit : ∀ n, (fun y => ⁅x, y⁆)^[n] η = (LieAlgebra.ad k (PointDerivation k H) x ^ n) η :=
    fun n => by rw [Module.End.pow_apply]; rfl
  rw [lieAdjointRepresentation_apply, ofConv_toConv, PointDerivation.adjoint_expPoint x η _ s
    (N := N) (by rw [hit, hN, LinearMap.zero_apply]), LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ => by rw [hit, LinearMap.smul_apply]

end HopfAlgebra
