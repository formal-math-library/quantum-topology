/-
Pairs of holomorphic matter fields of the theory of the plane.
-/
import Canon.Lemmas.FieldTheory.LocalConstancy.ExponentialArray
import Canon.Lemmas.FieldTheory.LocalConstancy.GhostCycles
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Plane
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Theory

/-!
# Pairs of matter fields of the theory of the plane

The matter of the theory of `planeAlgebra` is a holomorphic function on the plane, and the bracket
of two matter fields vanishes.  So exact observables vanish on the pair of matter fields
`exp (j (z - w - a))`, where `z` and `w` are the two points.

## Main definitions

* `BVTheory.InnerTranslations.planeForm`: the plane as the complex line.
* `BVTheory.InnerTranslations.matterPair`: the pair of matter fields.

## Main results

* `BVTheory.InnerTranslations.ceDifferential_matterPair`: exact observables vanish on the pair.
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential Set

noncomputable section

namespace BVTheory.InnerTranslations

/-- A point of the plane as a complex number. -/
def planeForm : Rn 2 →L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The coordinates are the real and the imaginary part. -/
theorem planeForm_apply (x : Rn 2) : planeForm x = x 0 + x 1 * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply x

/-- The components of the matter field with the complex value `1`, in the sense that those of a
value `c` are the real parts of `c` times these. -/
def matterCoeff : Fin 24 → ℂ := Pi.single 8 1 + Pi.single 9 (-Complex.I)

/-- The difference of two points of the plane. -/
def differenceForm : (Fin 2 → Rn 2) →L[ℝ] ℂ :=
  planeForm.comp (ContinuousLinearMap.proj 0) - planeForm.comp (ContinuousLinearMap.proj 1)

/-- The array `exp (j (z - w - a))` of two matter fields. -/
def matterPair (a : ℂ) (j : ℕ) : Kernel planeAlgebra.fields 2 :=
  expArray (fun α => matterCoeff (α 0) * matterCoeff (α 1)) differenceForm a j

/-- The other components have no matter. -/
theorem matterCoeff_eq_zero {b : Fin 24} (h : ¬(b = 8 ∨ b = 9)) : matterCoeff b = 0 := by
  simp_all [matterCoeff]

/-- The matter has degree zero. -/
theorem degree_eq_zero {b : Fin 24} (h : matterCoeff b ≠ 0) : planeAlgebra.fields.degree b = 0 := by
  rcases not_imp_comm.1 matterCoeff_eq_zero h with rfl | rfl <;> decide

/-- The linear bracket vanishes on holomorphic matter. -/
theorem sum_linearConst_mul_matterCoeff (c : Fin 24) :
    ∑ i, ∑ b, (linearConst i b c : ℂ) *
      (planeForm (EuclideanSpace.single i 1) * matterCoeff b) = 0 := by
  have h : ∀ c, linearConst 0 8 c + linearConst 1 9 c = 0 ∧
      linearConst 1 8 c = linearConst 0 9 c := by
    decide +kernel
  have h1 : (linearConst 0 8 c : ℂ) + linearConst 1 9 c = 0 := by exact_mod_cast (h c).1
  simp only [Fin.sum_univ_two, planeForm_apply, matterCoeff, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  simp [(h c).2]
  linear_combination h1

/-- The linear bracket of an exponential array. -/
theorem bracket_one_expArray {C : (Fin 1 → Fin 24) → ℂ} {ℓ : (Fin 1 → Rn 2) →L[ℝ] ℂ}
    (h : ∀ c, ∑ i, ∑ b, (linearConst i b c : ℂ) *
      (ℓ (Pi.single 0 (EuclideanSpace.single i 1)) * C fun _ => b) = 0) (a : ℂ) (j : ℕ) :
    planeAlgebra.bracket 1 (expArray C ℓ a j) = 0 := by
  funext x c
  simp only [WeightedAlgebra.bracket, linearConst_planeAlgebra, slotDeriv_expArray, expArray_apply]
  have := congrArg (fun z => (Complex.exp (((j : ℝ) : ℂ) * (ℓ (fun _ => x) - a)) * j * z).re) (h c)
  simp only [mul_zero, Complex.zero_re, Finset.mul_sum, Complex.re_sum] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_) this
  rw [← Complex.re_ofReal_mul]
  congr 1
  push_cast
  ring

/-- The bracket of an exponential array of two fields. -/
theorem bracket_two_expArray {C : (Fin 2 → Fin 24) → ℂ} {ℓ : (Fin 2 → Rn 2) →L[ℝ] ℂ}
    (h : ∀ b c d, structConst b c d = 0 ∨ C ![b, c] = 0) (a : ℂ) (j : ℕ) :
    planeAlgebra.bracket 2 (expArray C ℓ a j) = 0 := by
  funext x d
  simp only [WeightedAlgebra.bracket, slotDeriv_expArray, expArray_apply]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
  rcases h b c d with h | h <;> simp [h]

/-- Permutations and signs take the pair to one with another linear form. -/
theorem exists_reindex_matterPair (a : ℂ) (j : ℕ) (π : Equiv.Perm (Fin 2)) :
    ∃ (ℓ : (Fin 2 → Rn 2) →L[ℝ] ℂ) (ε : ℂ), (∀ v, ℓ (Pi.single 0 v) = ε * planeForm v) ∧
      reindex π (BVTheory.parity (matterPair a j)) =
        expArray (E := planeAlgebra.fields)
          (fun α => matterCoeff (α 0) * matterCoeff (α 1)) ℓ a j := by
  have hpar : BVTheory.parity (matterPair a j) = matterPair a j := by
    funext y α
    rw [BVTheory.parity, matterPair, expArray_apply]
    by_cases h : matterCoeff (α 0) * matterCoeff (α 1) = 0
    · simp [h]
    · rw [FieldBundle.wordDegree, Fin.sum_univ_two, degree_eq_zero (left_ne_zero_of_mul h),
        degree_eq_zero (right_ne_zero_of_mul h), add_zero, zpow_zero, one_mul]
  rw [hpar]
  rcases perm_two_eq π with rfl | rfl
  · exact ⟨differenceForm, 1, fun v => by simp [differenceForm], reindex_one _⟩
  · refine ⟨-differenceForm, -1, fun v => by simp [differenceForm], ?_⟩
    funext y α
    rw [reindex_swap_apply, matterPair, expArray_apply, expArray_apply]
    by_cases h : matterCoeff (α 0) * matterCoeff (α 1) = 0
    · simp [h, mul_comm (matterCoeff (α 1))]
    · rw [degree_eq_zero (left_ne_zero_of_mul h), zero_mul,
        zpow_zero, one_mul]
      simp [differenceForm, mul_comm (matterCoeff (α 1))]

/-- The pair is smooth. -/
theorem isSmoothKernel_matterPair (a : ℂ) (j : ℕ) : IsSmoothKernel (matterPair a j) :=
  isSmoothKernel_expArray _ _ _ _

/-- **The pair is a cycle**: exact observables vanish on it. -/
theorem ceDifferential_matterPair (a : ℂ) (j : ℕ) {U : Set (Rn 2)} {p : ℤ}
    {O : Jet planeAlgebra.fields} (hO : IsClassicalObservable U p O) :
    planeAlgebra.theory.ceDifferential O 2 (matterPair a j) = 0 := by
  rw [planeAlgebra.theory.ceDifferential_apply O (isSmoothKernel_matterPair a j)]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun π _ => ?_
  suffices h : planeAlgebra.theory.ceArray (Finset.mem_antidiagonal.mp q.2) π
      (matterPair a j) = 0 by
    rw [h, (hO.isDistribution _).map_zero]
  obtain ⟨⟨k, l⟩, hkl⟩ := q
  have hkl' : k + l = 2 := Finset.mem_antidiagonal.mp hkl
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : k = 0 ∧ l = 2 ∨ k = 1 ∧ l = 1 ∨ k = 2 ∧ l = 0 := by
    omega
  · rfl
  · obtain ⟨ℓ, ε, hℓ, h⟩ := exists_reindex_matterPair a j π
    funext y γ
    have key := bracket_one_expArray
      (C := fun α => matterCoeff (Fin.append α (γ ∘ Fin.natAdd 1) 0) *
        matterCoeff (Fin.append α (γ ∘ Fin.natAdd 1) 1)) (ℓ := ℓ.comp (frontPlaces 1 1 _))
      (fun c => ?_) (a - ℓ (Fin.append 0 (y ∘ Fin.natAdd 1))) j
    · rw [LInfinityTheory.ceArray, castKernel_rfl, h, applyFirst_eq, firstSlice_expArray]
      exact congrFun (congrFun key _) _
    · have h1 := congrArg (ε * matterCoeff (γ 1) * ·) (sum_linearConst_mul_matterCoeff c)
      simp only [mul_zero, Finset.mul_sum] at h1
      refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_) h1
      have h2 (v : Rn 2) : frontPlaces 1 1 (Rn 2) (Pi.single 0 v) = Pi.single 0 v := by
        funext m
        fin_cases m <;> rfl
      rw [ContinuousLinearMap.comp_apply, h2, hℓ, show Fin.append (fun _ : Fin 1 => b)
        (γ ∘ Fin.natAdd 1) 0 = b from rfl, show Fin.append (fun _ : Fin 1 => b)
        (γ ∘ Fin.natAdd 1) 1 = γ 1 from rfl]
      ring
  · obtain ⟨ℓ, ε, hℓ, h⟩ := exists_reindex_matterPair a j π
    funext y γ
    rw [LInfinityTheory.ceArray, castKernel_rfl, h, applyFirst_eq, firstSlice_expArray]
    refine congrFun (congrFun (bracket_two_expArray (fun b c d => ?_) _ j) _) _
    show _ ∨ matterCoeff b * matterCoeff c = 0
    have h0 : ∀ b c d, structConst b c d = 0 ∨ ¬(b = 8 ∨ b = 9) ∨ ¬(c = 8 ∨ c = 9) := by
      decide +kernel
    refine (h0 b c d).imp_right ?_
    rintro (hb | hc)
    · rw [matterCoeff_eq_zero hb, zero_mul]
    · rw [matterCoeff_eq_zero hc, mul_zero]

end BVTheory.InnerTranslations
