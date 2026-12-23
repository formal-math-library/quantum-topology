/-
Connections on coordinate subspaces give holonomic modules.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Connection
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.KashiwaraDimension
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SameOrder
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedSupport
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Dimension
import Canon.Lemmas.RingTheory.KrullDimensionMinimal

/-!
# Modules supported on a coordinate subspace with connections as kernels

A module killed by powers of the coordinates vanishing on a smooth coordinate subspace whose
kernel is finite over the functions of the subspace has characteristic dimension at most the
number of coordinates.

## Main results

* `DerivedGeometry.CoordinateSystem.ringKrullDim_le`
* `DerivedGeometry.CoordinateSystem.hasCharDimLE_of_finite_kernel`
-/

noncomputable section

universe u

namespace DerivedGeometry.CoordinateSystem

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- A smooth algebra with `n` coordinates has dimension at most `n`. -/
theorem ringKrullDim_le [Algebra.Smooth k A] {n : ℕ} (c : CoordinateSystem k A (Fin n)) :
    ringKrullDim A ≤ n :=
  ringKrullDim_le_of_forall_minimalPrimes fun _ hq => (c.ringKrullDim_quotient_minimalPrime hq).le

variable [Algebra.FiniteType k A] {r d n : ℕ} (c : CoordinateSystem k A (Fin n))
  (c' : CoordinateSystem k A (Fin r ⊕ Fin d)) {M : Type u} [AddCommGroup M]
  [Module (differentialOperators k A) M]

/-- A module supported on a smooth coordinate subspace whose kernel is finite over its functions
is holonomic. -/
theorem hasCharDimLE_of_finite_kernel (hn : r + d = n) [Algebra.Smooth k (A ⧸ c'.subspaceIdeal)]
    (htor : c'.slice.IsTorsion M)
    (hfin : letI := kernelModule c' M; Module.Finite (A ⧸ c'.subspaceIdeal) (c'.slice.kernel M)) :
    c.differentialFrame.HasCharDimLE M n := by
  let := kernelModule c' M
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  let : Module ℚ M := Module.compHom M (c.differentialFrame.coeff.comp (algebraMap ℚ A))
  have hker := c'.quotient.differentialFrame.hasCharDimLE_of_finite
    (M := c'.slice.kernel M) (fun _ _ => rfl) c'.quotient.ringKrullDim_le
  have hM := (DifferentialFrame.Slice.hasCharDimLE_iff htor r).2 hker
  subst hn
  exact DifferentialFrame.HasCharDimLE.of_orderLT_eq
    (Φ := (c'.reindex finSumFinEquiv).differentialFrame) (Ψ := c.differentialFrame) (M := M) rfl
    ((c'.reindex finSumFinEquiv).orderLT_differentialFrame_eq c) hM

end DerivedGeometry.CoordinateSystem
