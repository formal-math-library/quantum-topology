import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.RingTheory.Frobenius.Comultiplication
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Canon.Topology.Covering.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Covering.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations


noncomputable section

namespace MvPolynomial

variable {σ R K : Type*} [CommRing R] [Field K]

def jacobianIdeal (W : MvPolynomial σ R) : Ideal (MvPolynomial σ R) :=
  Ideal.span (Set.range fun i => pderiv i W)

abbrev JacobianRing (W : MvPolynomial σ R) : Type _ :=
  MvPolynomial σ R ⧸ jacobianIdeal W

def criticalPoints (W : MvPolynomial σ K) : Set (σ → K) :=
  {p | ∀ i, eval p (pderiv i W) = 0}

variable [Fintype σ] [DecidableEq σ]

def hessianDet (W : MvPolynomial σ K) : MvPolynomial σ K :=
  (Matrix.of fun i j => pderiv i (pderiv j W)).det

def IsMorse (W : MvPolynomial σ K) : Prop :=
  ∀ p ∈ criticalPoints W, eval p (hessianDet W) ≠ 0

/-- The sum `φ ↦ ∑ φ(p) / det(Hess W)(p)` over the critical points of `W`, as a functional on the
Jacobian ring. The field is algebraically closed of characteristic zero, so that every critical
point has coordinates in it; for a superpotential which is not Morse, or has infinitely many
critical points, the value has no meaning. -/
def morseTrace [IsAlgClosed K] [CharZero K] (W : MvPolynomial σ K) : JacobianRing W →ₗ[K] K :=
  ((jacobianIdeal W).restrictScalars K).liftQ
      (∑ᶠ p ∈ criticalPoints W, (eval p (hessianDet W))⁻¹ • (aeval p).toLinearMap)
      (fun φ hφ => LinearMap.mem_ker.mpr <|
        finsum_mem_induction (fun f : MvPolynomial σ K →ₗ[K] K => f φ = 0)
          (LinearMap.zero_apply φ) (fun f g hf hg => by rw [LinearMap.add_apply, hf, hg, add_zero])
          fun p hp => by
            have hle : jacobianIdeal W ≤ RingHom.ker (aeval p) :=
              Ideal.span_le.mpr (by
                rintro _ ⟨i, rfl⟩
                simp_all only [Submodule.restrictScalars_mem, criticalPoints, Set.mem_ofPred_eq,
                  SetLike.mem_coe, RingHom.mem_ker, aeval_eq_eval])
            have hφ' : φ ∈ jacobianIdeal W := hφ
            rw [LinearMap.smul_apply, AlgHom.toLinearMap_apply, RingHom.mem_ker.mp (hle hφ'),
              smul_zero]) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K (jacobianIdeal W)).symm.toLinearMap

end MvPolynomial

namespace Polynomial

variable {K : Type*} [Field K]

def residueAtInfinity (q : K[X]) : K[X] →ₗ[K] K :=
  q.leadingCoeff⁻¹ • (lcoeff K (q.natDegree - 1) ∘ₗ modByMonicHom (q * C q.leadingCoeff⁻¹))

def residueTrace (W : K[X]) : K[X] ⧸ Ideal.span {derivative W} →ₗ[K] K :=
  ((Ideal.span {derivative W}).restrictScalars K).liftQ (residueAtInfinity (derivative W))
      (fun φ hφ => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hφ
        by_cases h : derivative W = 0
        · rw [h, zero_mul]
          exact zero_mem _
        · have hd : derivative W * c %ₘ (derivative W * C (derivative W).leadingCoeff⁻¹) = 0 :=
            (modByMonic_eq_zero_iff_dvd (monic_mul_leadingCoeff_inv h)).mpr
              (mul_dvd_mul_left _ (isUnit_C.mpr
                (inv_ne_zero (leadingCoeff_ne_zero.mpr h)).isUnit).dvd)
          rw [LinearMap.mem_ker, residueAtInfinity]
          simp only [LinearMap.smul_apply, LinearMap.comp_apply, modByMonicHom_apply, hd,
            map_zero, smul_zero]) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K (Ideal.span {derivative W})).symm.toLinearMap

def lagrangeIdempotent [DecidableEq K] (W : K[X]) (β : K) : K[X] ⧸ Ideal.span {derivative W} :=
  Ideal.Quotient.mk _ (Lagrange.basis (derivative W).roots.toFinset id β)

def anUnfolding [CharZero K] (n : ℕ) (a : Fin (n + 1) → K) : K[X] :=
  C ((n + 1 : K)⁻¹) * X ^ (n + 1) + ∑ i, C (a i) * X ^ (i : ℕ)

end Polynomial

end
