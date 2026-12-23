/-
The breadth of an order is at most the rational rank of the module.
-/
import Canon.Lemmas.Alexander.McMullen.RationalSplitting

/-!
# Nonzero orders and the rational rank

A module `M` over `ℤ[T;T⁻¹]` with a nonzero order `Δ` has finitely many independent rational
functionals, and `Δ` has breadth at most their number.  For the Alexander module of a class on
a 3-manifold of first Betti number one this compares the Alexander norm with the rank of the
first homology of the infinite cyclic cover.

* `Alexander.McMullen.breadth_mapRingHom_intCast`: the breadth is unchanged over `ℚ`.
* `Alexander.McMullen.finiteDimensional_and_breadth_le_of_isOrder`: the bound.
-/

open LaurentPolynomial TensorProduct

namespace Alexander.McMullen

/-- Reading an integral Laurent polynomial over `ℚ` keeps its breadth. -/
theorem breadth_mapRingHom_intCast (f : ℤ[T;T⁻¹]) :
    breadth (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) f) = breadth f := by
  have hsupp : (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) f).coeff.support =
      f.coeff.support := by
    ext n
    simp [AddMonoidAlgebra.coeff_mapRingHom]
  simp only [LaurentPolynomial.breadth, hsupp]

/-- **The bound.**  A nonzero order of a module over `ℤ[T;T⁻¹]` has breadth at most the
dimension of the space of rational functionals, which is finite. -/
theorem finiteDimensional_and_breadth_le_of_isOrder (M : Type*) [AddCommGroup M]
    [_root_.Module ℤ[T;T⁻¹] M] {Δ : ℤ[T;T⁻¹]} (hΔ : Module.IsOrderB ℤ[T;T⁻¹] M Δ)
    (h0 : Δ ≠ 0) :
    FiniteDimensional ℚ (M →+ ℚ) ∧
      breadth Δ ≤ (Module.finrank ℚ (M →+ ℚ) : WithBot ℕ) := by
  obtain ⟨hrank, p, hp0, hdeg, hassoc⟩ :=
    rank_lt_aleph0_and_exists_associated_toLaurent hΔ h0
  have hbc : IsBaseChange ℚ (TensorProduct.mk ℤ ℚ M 1) := TensorProduct.isBaseChange ℤ M ℚ
  have hfin : Module.Finite ℚ (ℚ ⊗[ℤ] M) :=
    Module.rank_lt_aleph0_iff.1 (by rwa [hbc.rank_eq])
  refine ⟨Module.Finite.equiv (dualTensorEquiv M), ?_⟩
  rw [← (dualTensorEquiv M).finrank_eq, Subspace.dual_finrank_eq, hbc.finrank_eq, ← hdeg,
    ← breadth_mapRingHom_intCast, breadth_congr_of_associated hassoc]
  exact breadth_toLaurent_le_natDegree fun h => hp0 (by simp [h])

end Alexander.McMullen
