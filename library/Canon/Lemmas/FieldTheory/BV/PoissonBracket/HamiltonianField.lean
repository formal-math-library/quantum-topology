/-
The Hamiltonian field of an observable with smooth first derivative.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Terms
import Canon.Lemmas.FieldTheory.BV.Insertion.Basic
import Canon.Lemmas.FieldTheory.BV.Coevaluation

/-!
# Hamiltonian fields

The inverse of the pairing makes a field of the first derivative of an observable `A` of degree
`p`: in each number of arguments an insertion of degree `p + 1`, with values in the support of
`A` and zero off it.

## Main definitions

* `BVTheory.LInfinityTheory.hamiltonianField`: the field.

## Main results

* `BVTheory.LInfinityTheory.evalFunctional_hamiltonianField_mem`: its values as coefficients.
* `BVTheory.LInfinityTheory.isInsertion_hamiltonianField`: it is an insertion.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

namespace LInfinityTheory

variable (T : LInfinityTheory n M)

/-- The **Hamiltonian field** of an observable of degree `p` with smooth first derivative: the
inverse of the pairing applied to the derivative, with the sign of passing the observable. -/
def hamiltonianField (p : ℤ) (A : Jet T.bundle) (k : ℕ) : MultiOp T.bundle k :=
  fun v y c' => -∑ c, (-1 : ℝ) ^ (p * T.bundle.degree c) *
    (T.coevaluation y c c' * firstDerivative T.density (A (1 + k)) y c v)

variable {T} {U : Set M} {p : ℤ} {A : Jet T.bundle}

/-- The chosen derivative of an observable with smooth first derivative is one. -/
theorem isFirstDerivative_firstDerivative (hA2 : HasSmoothFirstDerivative T.density A) (k : ℕ) :
    IsFirstDerivative T.density (A (1 + k)) (firstDerivative T.density (A (1 + k))) :=
  Classical.epsilon_spec (hA2 k)

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]
variable (hA : IsClassicalObservable U p A) (hA2 : HasSmoothFirstDerivative T.density A)
include hA hA2

omit hA [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- Outside its domain the derivative is zero, so the field needs no restriction to smooth
arrays. -/
theorem evalFunctional_hamiltonianField (k : ℕ) (z : M) (c' : Fin T.bundle.size) :
    evalFunctional (T.hamiltonianField p A k) z c' =
      -∑ c, ((-1 : ℝ) ^ (p * T.bundle.degree c) * T.coevaluation z c c') •
        firstDerivative T.density (A (1 + k)) z c := by
  funext v
  simp only [evalFunctional, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hv : IsSmoothKernel v
  · simp only [onSmooth_apply _ hv, hamiltonianField, mul_assoc]
  · rw [onSmooth_of_not _ hv, eq_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [((isFirstDerivative_firstDerivative hA2 k).isDistribution z c).apply_of_not_isAdmissible
      v fun h => hv h.1, mul_zero]

/-- **The values of the field are coefficients** of degree `p + 1` less that of the index. -/
theorem evalFunctional_hamiltonianField_mem (k : ℕ) (z : M) (c' : Fin T.bundle.size) :
    evalFunctional (T.hamiltonianField p A k) z c' ∈
      observableTerms T.bundle k U (p + 1 - T.bundle.degree c') := by
  rw [evalFunctional_hamiltonianField hA2]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun c _ => ?_)
  by_cases h : T.bundle.degree c + T.bundle.degree c' = 1
  · rw [show p + 1 - T.bundle.degree c' = p + T.bundle.degree c by omega]
    exact Submodule.smul_mem _ _ ((isFirstDerivative_firstDerivative hA2 k).mem_observableTerms
      T.isSmoothPositiveDensity (hA.coeff (1 + k)) z c)
  · rw [T.coevaluation_eq_zero z h, mul_zero, zero_smul]
    exact Submodule.zero_mem _

/-- The values of the field have their supports in that of the observable. -/
theorem distSupport_hamiltonianField_subset {k : ℕ} {C : Set M} (hC : IsCompact C)
    (hAC : distSupport (A (1 + k)) ⊆ univ.pi fun _ => C) (z : M) (c' : Fin T.bundle.size) :
    distSupport (evalFunctional (T.hamiltonianField p A k) z c') ⊆ univ.pi fun _ => C := by
  intro x hx
  by_contra hxC
  have hd := isFirstDerivative_firstDerivative hA2 k
  refine notMem_distSupport (isCompact_univ_pi fun _ : Fin k => hC).isClosed.isOpen_compl hxC
    (fun w hw hws => ?_) hx
  rw [evalFunctional_hamiltonianField hA2]
  simp [hd.apply_eq_zero hC hAC T.isSmoothPositiveDensity (hA.isDistribution _) z _ hw
    (.inr (disjoint_left.2 fun y hy hy' => hws hy hy'))]

/-- Off the support of the observable the field is zero. -/
theorem hamiltonianField_eq_zero_of_notMem {k : ℕ} {C : Set M} (hC : IsCompact C)
    (hAC : distSupport (A (1 + k)) ⊆ univ.pi fun _ => C) {z : M} (hz : z ∉ C)
    (v : Kernel T.bundle k) : T.hamiltonianField p A k v z = 0 := by
  funext c'
  simp [hamiltonianField, (isFirstDerivative_firstDerivative hA2 k).eq_zero_of_notMem hC hAC
    T.isSmoothPositiveDensity (hA.isDistribution _) hz]

/-- **The Hamiltonian field is an insertion of degree `p + 1`.** -/
theorem isInsertion_hamiltonianField (k : ℕ) :
    IsInsertion (p + 1) (T.hamiltonianField p A k) where
  isDistribution z c := (evalFunctional_hamiltonianField_mem hA hA2 k z c).1
  isCompact_distSupport z c :=
    (evalFunctional_hamiltonianField_mem hA hA2 k z c).2.1.isCompact_distSupport
  isOfDegree z c := (evalFunctional_hamiltonianField_mem hA hA2 k z c).2.2.2
  projectField_apply s _ := by
    funext z a
    simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct, hamiltonianField, mul_neg,
      Finset.mul_sum, Finset.sum_neg_distrib, neg_inj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hPC : T.bundle.proj z * T.coevaluation z = T.coevaluation z := by
      conv_lhs => rw [← T.coevaluation_eq z]
      rw [← mul_assoc, ← mul_assoc, T.bundle.proj_mul_proj, T.coevaluation_eq]
    have h := congrFun (congrFun hPC a) c
    rw [Matrix.mul_apply] at h
    rw [T.coevaluation_swap z a c, ← h, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [T.coevaluation_swap z b c]
    ring
  apply_reindex π s hs := funext fun z => funext fun c => by
    have h := evalFunctional_hamiltonianField_mem hA hA2 k z c
    simpa [evalFunctional, onSmooth_apply _ hs, onSmooth_apply _ (hs.reindex π)] using
      h.2.2.1.apply_reindex h.1 h.2.1.isCompact_distSupport π hs
  contMDiff_apply m j i Φ hΦ := by
    obtain ⟨C, -, hC, hAC⟩ := hA.hasCompactSupportIn (1 + k)
    refine contMDiff_pi_space.2 fun c' => ContMDiff.neg
      (contMDiff_finsetSum fun c _ => contMDiff_const.mul
        (((T.contMDiff_coevaluation c c').comp ((contMDiff_pow_apply i).comp contMDiff_snd)).mul ?_))
    exact ((isFirstDerivative_firstDerivative hA2 k).isSmoothFamily hC hAC
      T.isSmoothPositiveDensity (hA.isDistribution _)).contMDiff_apply_family hC c i Φ hΦ

end LInfinityTheory

end BVTheory
