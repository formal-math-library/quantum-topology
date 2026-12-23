/-
The adjoint representation of a connected reductive group has determinant one.
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility

/-!
# The adjoint representation of a connected reductive group is unimodular

* `HopfAlgebra.trace_lieAction_eq_sum`: on a comodule the trace of a Lie element is the sum of
  its values at the diagonal coefficients.
* `HopfAlgebra.IsReductive.det_coeff_adjointComodule`: in every basis the matrix of coefficients
  of the adjoint representation of a connected reductive group in characteristic zero has
  determinant one.

So the bundle associated with a torsor by the adjoint representation has trivial determinant.
-/

noncomputable section

open TensorProduct WithConv

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The trace of a Lie element on a comodule, in coefficients. -/
theorem trace_lieAction_eq_sum (M : FDComod k H) {n : ℕ} (b : Module.Basis (Fin n) k M)
    (ξ : PointDerivation k H) :
    LinearMap.trace k M (M.toRightComodule.lieAction ξ) =
      ∑ i, PointDerivation.toForm k H ξ (FDComod.coeff M b i i) := by
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, RightComodule.lieAction_apply,
    RightComodule.convAction_apply,
    show M.toRightComodule.coact (b i) = M.coact (b i) from rfl, FDComod.coact_basis M b]
  simp [Finsupp.single_apply]

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Unimodularity.** The adjoint representation of a connected reductive group has determinant
one. -/
theorem IsReductive.det_coeff_adjointComodule (hH : IsReductive k H) {n : ℕ}
    (b : Module.Basis (Fin n) k (adjointComodule k H)) :
    (Matrix.of (FDComod.coeff (adjointComodule k H) b)).det = 1 := by
  refine det_eq_one_of_forall_trace_eq_zero (FDComod.isComatrix_coeff _ b) fun ξ ↦ ?_
  rw [← trace_lieAction_eq_sum _ b ξ,
    show (adjointComodule k H).toRightComodule.lieAction ξ =
      LieAlgebra.ad k (PointDerivation k H) ξ from LinearMap.ext (lieAction_adjointComodule ξ)]
  exact LieAlgebra.trace_ad_eq_zero_of_isCompl
    (LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center hH.radical_eq_center).symm ξ

end HopfAlgebra
