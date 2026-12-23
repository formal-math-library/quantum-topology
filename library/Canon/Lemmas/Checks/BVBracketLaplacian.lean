/-
The antibracket and the Batalin-Vilkovisky Laplacian in dimension zero.
-/
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Basic
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.TwoPoint
import Canon.Lemmas.FurtherTheory.BV.LaplacianLaws

/-!
# The antibracket in dimension zero

On a manifold of dimension zero the inverse of the pairing is a smooth kernel, so that the Laplacian
`Δ` of the theory exists without a cutoff.  The antibracket of observables is what `Δ` of a product
leaves over, with Getzler's sign: `{A, B} = (-1)^|A| (Δ (A B) - (Δ A) B) - A Δ B`.

## Main definitions

* `Checks.inversePairing T`: the inverse of the pairing as a two point kernel.

## Main results

* `Checks.bracketId_eq_bvLaplacian`: the bracket from the Laplacian.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set BVTheory FurtherTheory

noncomputable section

universe u

namespace Checks

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
  [MeasurableSpace M] (T : LInfinityTheory 0 M)

open scoped Classical in
/-- The inverse of the pairing on a manifold of dimension zero, as a kernel for the density. -/
def inversePairing : Kernel T.bundle 2 := fun x α =>
  if x 0 = x 1 then (T.density.real {x 0})⁻¹ * T.coevaluation (x 0) (α 0) (α 1) else 0

variable {T}

omit [MeasurableSpace M] in
/-- In dimension zero every array is smooth. -/
theorem isSmoothKernel_zero {E : FieldBundle 0 M} {k : ℕ} (s : Kernel E k) : IsSmoothKernel s := by
  have : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
  exact contMDiff_of_discreteTopology

/-- The inverse of the pairing vanishes on words of components whose degree is not one. -/
theorem inversePairing_eq_zero (x : Fin 2 → M) (α : Fin 2 → Fin T.bundle.size)
    (h : T.bundle.wordDegree α ≠ 1) : inversePairing T x α = 0 := by
  rw [FieldBundle.wordDegree, Fin.sum_univ_two] at h
  simp [inversePairing, T.coevaluation_eq_zero (x 0) h]

/-- The inverse of the pairing is not changed by the projection of kernels to the bundle. -/
theorem projectKernel_inversePairing :
    T.bundle.projectKernel (inversePairing T) = inversePairing T := by
  funext x α
  simp only [FieldBundle.projectKernel, inversePairing, Fin.prod_univ_two, sum_word_two]
  by_cases h : x 0 = x 1
  · have hp : ∀ b, T.bundle.proj (x 0) (α 1) b = T.bundle.proj (x 0) b (α 1) := fun b =>
      (congrFun (congrFun (T.bundle.proj_transpose (x 0)) (α 1)) b).symm
    have e := congrFun (congrFun (T.coevaluation_eq (x 0)) (α 0)) (α 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← h, if_true, hp, ← e, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp [h]

/-- The inverse of the pairing keeps its values when its two arguments are exchanged with the sign
of their degrees. -/
theorem reindex_inversePairing (π : Equiv.Perm (Fin 2)) :
    reindex π (inversePairing T) = inversePairing T := by
  obtain rfl | rfl : π = 1 ∨ π = Equiv.swap 0 1 := by revert π; decide
  · exact reindex_one _
  funext x α
  have hs : (-1 : ℝ) ^ (T.bundle.degree (α 0) * T.bundle.degree (α 1)) *
      T.coevaluation (x 0) (α 0) (α 1) = T.coevaluation (x 0) (α 0) (α 1) := by
    by_cases h : T.bundle.degree (α 0) + T.bundle.degree (α 1) = 1
    · have he : Even (T.bundle.degree (α 0) * T.bundle.degree (α 1)) := by
        rw [show T.bundle.degree (α 1) = -(T.bundle.degree (α 0) - 1) by omega, mul_neg, even_neg]
        exact Int.even_mul_pred_self _
      rw [he.neg_one_zpow, one_mul]
    · rw [T.coevaluation_eq_zero (x 0) h, mul_zero]
  rw [reindex_swap_apply]
  by_cases h : x 0 = x 1
  · simp only [inversePairing, Matrix.cons_val_zero, Matrix.cons_val_one, ← h, if_true]
    rw [mul_left_comm, T.coevaluation_swap, hs]
  · simp [inversePairing, h, Ne.symm h]

variable {U : Set M} {p q : ℤ} {A B : Jet T.bundle}

/-- The field that the inverse of the pairing makes of an observable is its Hamiltonian field, up
to a sign. -/
theorem kernelField_inversePairing (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (k : ℕ) (v : Kernel T.bundle k) :
    kernelField (inversePairing T) p A k v = (-(-1 : ℝ) ^ p) • T.hamiltonianField p A k v := by
  have := T.borelSpace
  have := T.t2Space
  have := T.isManifold
  have := T.isSmoothPositiveDensity.isLocallyFiniteMeasure
  have := T.isSmoothPositiveDensity.isOpenPosMeasure
  have hM : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
  funext z c'
  set δ := firstDerivative T.density (A (1 + k))
  obtain ⟨C, -, hC, hAC⟩ := hA.hasCompactSupportIn (1 + k)
  have hδ : IsFirstDerivative T.density (A (1 + k)) δ :=
    LInfinityTheory.isFirstDerivative_firstDerivative hA2 k
  have hm : T.density.real {z} ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨(isOpen_discrete {z}).measure_ne_zero _ (singleton_nonempty z),
      isCompact_singleton.measure_lt_top.ne⟩
  have key : A (1 + k) (insertField (kernelRow (inversePairing T) z c') v) =
      ∑ c, T.coevaluation z c c' * δ z c v := by
    rw [hδ.apply_eq_of_isSmoothKernel hC hAC T.isSmoothPositiveDensity (hA.isDistribution _)
      (isSmoothKernel_zero _)]
    have hx : ∀ x, ∑ c, δ x c (sliceFirst x c (insertField (kernelRow (inversePairing T) z c') v)) =
        ({z} : Set M).indicator (fun x => (T.density.real {z})⁻¹ *
          ∑ c, T.coevaluation z c c' * δ z c v) x := fun x => by
      have hr : ∀ c, δ x c (sliceFirst x c (insertField (kernelRow (inversePairing T) z c') v)) =
          inversePairing T ![z, x] ![c', c] * δ x c v := fun c => by
        rw [← (hδ.isDistribution x c).map_smul _ v ((isAdmissible_iff
          (hδ.isCompact_distSupport hC hAC T.isSmoothPositiveDensity (hA.isDistribution _) x c)).2
          (isSmoothKernel_zero v))]
        refine congrArg (δ x c) (funext fun y => funext fun α => ?_)
        simp [sliceFirst, insertField, kernelRow, Function.comp_def]
      simp only [hr]
      by_cases hx : x = z
      · subst hx
        simp [inversePairing, Finset.mul_sum, mul_assoc, T.coevaluation_swap x _ c']
      · simp [inversePairing, hx, Ne.symm hx]
    simp only [hx]
    rw [integral_indicator (measurableSet_singleton z), integral_singleton, smul_eq_mul,
      mul_inv_cancel_left₀ hm]
  simp only [kernelField, LInfinityTheory.hamiltonianField, Pi.smul_apply, smul_eq_mul, key,
    Finset.mul_sum, neg_mul_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : T.bundle.degree c + T.bundle.degree c' = 1
  · rw [← mul_assoc ((-1 : ℝ) ^ p), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    refine congrArg (· * _) (neg_one_zpow_congr ?_)
    rw [show T.bundle.degree c' = 1 - T.bundle.degree c by omega]
    push_cast
    generalize (p : ZMod 2) = a
    generalize (T.bundle.degree c : ZMod 2) = b
    revert a b
    decide
  · simp [T.coevaluation_eq_zero z h]

/-- The bracket of observables from the Laplacian of the inverse of the pairing. -/
theorem poissonBracket_eq_bvLaplacian (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable U q B) :
    let Δ := fun X : Jet T.bundle => fun m => onSmooth (bvLaplacian (inversePairing T) (X (2 + m)))
    T.poissonBracket A B = (-1 : ℝ) ^ p • (Δ (observableMul A B) - observableMul (Δ A) B) -
      observableMul A (Δ B) := by
  intro Δ
  have := T.borelSpace
  have := T.t2Space
  have := T.isManifold
  have hK := isSmoothKernel_zero (inversePairing T)
  have h0 := inversePairing_eq_zero (T := T)
  have h1 := observableCross_eq_coderivation hK h0 projectKernel_inversePairing
    reindex_inversePairing hB hA
  have h2 : coderivation (1 + p) (kernelField (inversePairing T) p A) B =
      (-(-1 : ℝ) ^ p) • T.poissonBracket A B := by
    rw [LInfinityTheory.poissonBracket_eq_coderivation hA hA2 hB, add_comm 1 p]
    funext m w
    rw [Pi.smul_apply, Pi.smul_apply, coderivation_apply _ _ (isSmoothKernel_zero w),
      coderivation_apply _ _ (isSmoothKernel_zero w), Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [smul_eq_mul, ← (hB.isDistribution _).map_smul _ _ ((isAdmissible_iff
      (hB.hasCompactSupportIn _).isCompact_distSupport).2 (isSmoothKernel_zero _))]
    refine congrArg (B _) (funext fun y => funext fun γ => ?_)
    exact congrFun (congrFun (kernelField_inversePairing hA hA2 _ _) _) _
  have hs : (-1 : ℝ) ^ (p * q) * ((-1 : ℝ) ^ ((1 + p) * (q + p + 1)) * -(-1 : ℝ) ^ p) =
      (-1 : ℝ) ^ q := by
    rw [show -(-1 : ℝ) ^ p = (-1 : ℝ) ^ (1 + p) by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, neg_one_mul], neg_one_zpow_mul,
      neg_one_zpow_mul]
    refine neg_one_zpow_congr ?_
    push_cast
    generalize (p : ZMod 2) = a
    generalize (q : ZMod 2) = b
    revert a b
    decide
  have hC : observableCross (inversePairing T) A B = (-1 : ℝ) ^ q • T.poissonBracket A B := by
    rw [observableCross_comm hK hA hB, h2, smul_smul] at h1
    rw [← hs, mul_smul, ← h1, smul_smul, neg_one_zpow_mul_self, one_smul]
  have hp : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p + q) * (-1 : ℝ) ^ q = 1 := by
    rw [neg_one_zpow_mul, neg_one_zpow_mul, show p + (p + q) + q = (p + q) + (p + q) by ring,
      ← neg_one_zpow_mul, neg_one_zpow_mul_self]
  rw [show Δ (observableMul A B) = _ from bvLaplacian_observableMul hK h0 hA hB, hC,
    show ∀ X Y Z : Jet T.bundle, X + Y + Z - X = Y + Z from fun X Y Z => by abel, smul_add,
    smul_smul, smul_smul, smul_smul, neg_one_zpow_mul_self, one_smul, hp, one_smul,
    add_sub_cancel_left]

/-- **The antibracket from the Laplacian**, in dimension zero: it is
`(-1)^|A| (Δ (A B) - (Δ A) B) - A Δ B` for the Laplacian `Δ` of the inverse of the pairing. -/
theorem bracketId_eq_bvLaplacian (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable U q B) :
    bracketId T.density T.coevaluation A B =
      (-1 : ℝ) ^ p • ((fun m => bvLaplacian (inversePairing T) (jetMul A B (2 + m))) -
        jetMul (fun m => bvLaplacian (inversePairing T) (A (2 + m))) B) -
      jetMul A (fun m => bvLaplacian (inversePairing T) (B (2 + m))) := by
  have ho : ∀ {k : ℕ} (F : Functional T.bundle k), onSmooth F = F := fun F =>
    funext fun w => onSmooth_apply F (isSmoothKernel_zero w)
  have hm : ∀ X Y : Jet T.bundle, observableMul X Y = jetMul X Y := fun X Y => funext fun _ => ho _
  have h := poissonBracket_eq_bvLaplacian hA hA2 hB
  simp only [hm, ho] at h
  exact (funext fun _ => (ho _).symm).trans h

end Checks
