/-
The degree of the Hilbert polynomial of the cyclic module of a discrete function.
-/
import Canon.Lemmas.Links3.HilbertPolynomial
import Canon.Lemmas.QHolonomic.Glue
import Mathlib.Analysis.Polynomial.Basic

/-!
# The homological dimension of a discrete function

The cyclic module `A_r / I_f` of a discrete function `f` over the `q`-Weyl algebra is filtered by
the images of the operators of degree at most `m`.  Their dimensions over the fraction field are a
polynomial in `m` for large `m`, whose degree is the homological dimension of the module, and `f` is
`q`-holonomic when this degree is at most the number `r` of variables.

## Main result

* `Checks.HomologicalDimension.exists_polynomial_isQHolonomic_iff`
-/

open Filter Polynomial QHolonomic Submodule
open scoped TensorProduct nonZeroDivisors

noncomputable section

namespace Checks.HomologicalDimension

/-- A sequence of natural numbers that is given by a polynomial for large `m` grows at most like
`m ^ r` exactly when the degree of the polynomial is at most `r`. -/
theorem degree_le_iff_exists_le {h : ℕ → ℕ} {P : ℚ[X]}
    (hP : ∀ᶠ m : ℕ in atTop, (h m : ℚ) = P.eval (m : ℚ)) (r : ℕ) :
    P.degree ≤ r ↔ ∃ C : ℕ, ∀ m, h m ≤ C * (m + 1) ^ r := by
  have hQ : ((X + C 1 : ℚ[X]) ^ r).degree = r := by rw [degree_pow, degree_X_add_C, nsmul_one]
  refine ⟨fun hr => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hP
    obtain ⟨B, hB⟩ := exists_nat_ge (∑ i ∈ Finset.range (r + 1), |P.coeff i|)
    refine ⟨B + ∑ k ∈ Finset.range N, h k, fun m => ?_⟩
    rcases lt_or_ge m N with hm | hm
    · exact ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hm)).trans
        (Nat.le_add_left _ B)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_right B _))
      have h1 : (1 : ℚ) ≤ m + 1 := by simp
      rw [← Nat.cast_le (α := ℚ), hN m hm,
        eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_degree_le hr))]
      push_cast
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (by positivity))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => mul_le_mul (le_abs_self _) ?_ (by positivity)
        (abs_nonneg _)
      exact (pow_le_pow_left₀ (by positivity) (by simp) i).trans
        (pow_le_pow_right₀ h1 (Finset.mem_range_succ_iff.1 hi))
  · by_contra! hr
    obtain ⟨m, h1, h2⟩ := ((((abs_div_tendsto_atTop_atTop_of_degree_gt P _ (hQ.trans_lt hr)
      (pow_ne_zero _ (X_add_C_ne_zero 1))).comp
        tendsto_natCast_atTop_atTop).eventually_gt_atTop (c : ℚ)).and hP).exists
    simp only [Function.comp_apply, eval_pow, eval_add, eval_X, eval_C, ← h2] at h1
    rw [abs_of_nonneg (by positivity), lt_div_iff₀ (by positivity)] at h1
    exact (hc m).not_gt (by exact_mod_cast h1)

variable {R : Type*} [CommRing R] {q : R} {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*}
  [AddCommGroup M] [Module R M]

omit [Fintype ι] in
/-- A tuple of natural numbers is zero or larger by one than another one in some place. -/
private theorem eq_zero_or_exists_eq_add_single (a : ι → ℕ) :
    a = 0 ∨ ∃ (i : ι) (c : ι → ℕ), a = c + Pi.single i 1 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨i, a - Pi.single i 1, (tsub_add_cancel_of_le fun j => ?_).symm⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using Nat.one_le_iff_ne_zero.2 hi
  · simp [hj]

/-- Every twisted shift of `f` is made by a product of generators, as many as its degree. -/
theorem exists_listProd_toEnd_eq_twist (f : (ι → ℕ) → M) {n : ℕ} {a b : ι → ℕ}
    (h : ∑ i, a i + ∑ i, b i = n) :
    ∃ l : List (ι ⊕ ι), l.length = n ∧ QWeylAlgebra.toEnd M q
      (l.map (Sum.elim (QWeylAlgebra.Q q) (QWeylAlgebra.E q))).prod f = twist q a b f := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨ha, hb⟩ := Nat.add_eq_zero_iff.1 h
    simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff] at ha hb
    exact ⟨[], rfl, by simp [funext ha, funext hb, ← Pi.zero_def, twist_zero]⟩
  | succ n ih =>
    rcases eq_zero_or_exists_eq_add_single a with rfl | ⟨i, a, rfl⟩
    · rcases eq_zero_or_exists_eq_add_single b with rfl | ⟨i, b, rfl⟩
      · simp at h
      · obtain ⟨l, hl, hf⟩ := ih (a := 0) (b := b) (by
          simp [Finset.sum_add_distrib] at h ⊢
          omega)
        exact ⟨.inr i :: l, by simp [hl], by simp [hf, toEnd_E_twist]⟩
    · obtain ⟨l, hl, hf⟩ := ih (a := a) (b := b) (by
        simp [Finset.sum_add_distrib] at h ⊢
        omega)
      exact ⟨.inl i :: l, by simp [hl], by simp [hf, toEnd_Q_twist]⟩

/-- A product of generators makes a multiple of a twisted shift of `f` whose degree is the number of
factors. -/
theorem exists_toEnd_listProd_eq_smul_twist (f : (ι → ℕ) → M) (l : List (ι ⊕ ι)) :
    ∃ (c : ℕ) (a b : ι → ℕ), ∑ i, a i + ∑ i, b i = l.length ∧ QWeylAlgebra.toEnd M q
      (l.map (Sum.elim (QWeylAlgebra.Q q) (QWeylAlgebra.E q))).prod f = q ^ c • twist q a b f := by
  induction l with
  | nil => exact ⟨0, 0, 0, by simp, by simp [twist_zero]⟩
  | cons x l ih =>
    obtain ⟨c, a, b, h, hf⟩ := ih
    rcases x with i | i
    · exact ⟨c, a + Pi.single i 1, b, by simp [Finset.sum_add_distrib, ← h]; ring, by
        simp [hf, toEnd_Q_twist]⟩
    · exact ⟨c + a i, a, b + Pi.single i 1, by simp [Finset.sum_add_distrib, ← h]; ring, by
        simp [hf, toEnd_E_twist, pow_add, mul_smul]⟩

/-- The functions that the operators of degree at most `m` make of `f` are spanned by the twisted
shifts of total degree at most `m`. -/
theorem map_evalAt_degreeLE (f : (ι → ℕ) → M) (m : ℕ) :
    (QWeylAlgebra.degreeLE q ι m).map (evalAt q f) =
      span R ((fun u : ι ⊕ ι → ℕ => twist q (u ∘ Sum.inl) (u ∘ Sum.inr) f) ''
        {u | ∑ i, u i ≤ m}) := by
  rw [QWeylAlgebra.degreeLE, map_span]
  refine le_antisymm (span_le.2 ?_) (span_mono ?_)
  · rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    obtain ⟨c, a, b, h, hf⟩ := exists_toEnd_listProd_eq_smul_twist (q := q) f l
    rw [evalAt_apply, hf]
    exact smul_mem _ _ (subset_span ⟨Sum.elim a b, by simp [h, hl], rfl⟩)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨l, hl, hf⟩ := exists_listProd_toEnd_eq_twist (q := q) f (a := u ∘ Sum.inl)
      (b := u ∘ Sum.inr) rfl
    exact ⟨_, ⟨l, by simpa [hl] using hu, rfl⟩, hf⟩

omit [DecidableEq ι] in
/-- Twisted shifts compose to a multiple of the twisted shift of the sums. -/
theorem twist_twist (a b c d : ι → ℕ) (f : (ι → ℕ) → M) :
    twist q a b (twist q c d f) = q ^ (∑ i, c i * b i) • twist q (c + a) (d + b) f := by
  funext n
  simp only [twist, Pi.smul_apply, smul_smul, ← pow_add, add_assoc, add_comm d b]
  congr 2
  simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- There are finitely many products of at most `m` generators. -/
theorem finite_degreeLE (q : R) (ι : Type*) [Finite ι] (m : ℕ) :
    Module.Finite R (QWeylAlgebra.degreeLE q ι m) := by
  refine Module.Finite.span_of_finite R (((List.finite_length_le (ι ⊕ ι) m).image fun l =>
    (l.map (Sum.elim (QWeylAlgebra.Q q) (QWeylAlgebra.E q))).prod).subset ?_)
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, hl, rfl⟩

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The rank of a module is the dimension over the fraction field. -/
private theorem finrank_tensorProduct (N : Type*) [AddCommGroup N] [Module R N] :
    Module.finrank K (K ⊗[R] N) = Module.finrank R N :=
  (IsFractionRing.finrank_right_eq R K _).trans
    (IsLocalizedModule.finrank_eq R⁰ (TensorProduct.mk R K N 1) le_rfl)

/-- The dimensions of the quotients of the filtration, by twisted shifts. -/
theorem finrank_quotient_degreeLE (f : (ι → ℕ) → M) (m : ℕ) :
    Module.finrank K (K ⊗[R] (QWeylAlgebra.degreeLE q ι m ⧸
        ((recursionIdeal q f).restrictScalars R).submoduleOf (QWeylAlgebra.degreeLE q ι m))) =
      Module.finrank K (span K ((fun u : ι ⊕ ι → ℕ => (1 : K) ⊗ₜ[R]
        twist q (u ∘ Sum.inl) (u ∘ Sum.inr) f) '' {u | ∑ i, u i ≤ m})) := by
  let S := (fun u : ι ⊕ ι → ℕ => twist q (u ∘ Sum.inl) (u ∘ Sum.inr) f) '' {u | ∑ i, u i ≤ m}
  let j := TensorProduct.mk R K ((ι → ℕ) → M) 1
  have h1 : Module.finrank K (span K (j '' S)) = Module.finrank R (span R S) := by
    rw [← localized'_span K R⁰ j]
    exact (IsFractionRing.finrank_right_eq R K _).trans
      (IsLocalizedModule.finrank_eq (M := span R S) (N := localized' K R⁰ j (span R S)) R⁰
        ((span R S).toLocalized' K R⁰ j) le_rfl)
  have h2 := ((evalAt q f).domRestrict (QWeylAlgebra.degreeLE q ι m)).quotKerEquivRange.finrank_eq
  rw [LinearMap.ker_domRestrict, LinearMap.range_domRestrict, ker_evalAt, map_evalAt_degreeLE] at h2
  rw [finrank_tensorProduct]
  refine h2.trans ?_
  rw [← h1, Set.image_image]
  rfl

/-- **The homological dimension.**  Let `f` be a discrete function of `r` variables with values in a
module over `R`, as `ℤ[q^±1]`, and `K` the fraction field of `R`.  The dimension of
`F_m / (F_m ∩ I_f)` over `K` is a polynomial in `m` for large `m`, and `f` is `q`-holonomic exactly
when the degree of this polynomial is at most `r`. -/
theorem exists_polynomial_isQHolonomic_iff [IsDomain R] (hq : Function.Injective fun k : ℕ => q ^ k)
    (f : (ι → ℕ) → M) :
    ∃ P : ℚ[X],
      (∀ᶠ m : ℕ in atTop, (Module.finrank K (K ⊗[R] (QWeylAlgebra.degreeLE q ι m ⧸
        ((recursionIdeal q f).restrictScalars R).submoduleOf (QWeylAlgebra.degreeLE q ι m))) : ℚ) =
          P.eval (m : ℚ)) ∧
      (IsQHolonomic q f ↔ P.degree ≤ Fintype.card ι) := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact absurd (@hq 1 2 (by simp)) (by decide)
  obtain ⟨P, hP⟩ := Published3.Links.isEventuallyPolynomial_finrank_span (K := K)
    (fun u : ι ⊕ ι → ℕ => (1 : K) ⊗ₜ[R] twist q (u ∘ Sum.inl) (u ∘ Sum.inr) f)
    (fun d => LinearMap.baseChange K
      { toFun := twist q (d ∘ Sum.inl) (d ∘ Sum.inr)
        map_add' := fun g h => by ext n; simp [twist]
        map_smul' := fun c g => by ext n; simp [twist, smul_comm c] })
    fun d u => ⟨algebraMap R K (q ^ (∑ i, u (.inl i) * d (.inr i))), by simp [hq0], by
      simp only [LinearMap.baseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk, twist_twist,
        TensorProduct.tmul_smul, Function.comp_apply, algebraMap_smul]
      rfl⟩
  replace hP : ∀ᶠ m : ℕ in atTop, (Module.finrank K (K ⊗[R] (QWeylAlgebra.degreeLE q ι m ⧸
      ((recursionIdeal q f).restrictScalars R).submoduleOf (QWeylAlgebra.degreeLE q ι m))) : ℚ) =
        P.eval (m : ℚ) := hP.mono fun m hm => by rw [finrank_quotient_degreeLE]; exact hm
  refine ⟨P, hP, ?_⟩
  rw [degree_le_iff_exists_le hP, IsQHolonomic, and_iff_right ‹_›, and_iff_right hq]
  refine exists_congr fun C => forall_congr' fun m => ?_
  have := finite_degreeLE q ι m
  have h := (((recursionIdeal q f).restrictScalars R).mkQ.domRestrict
    (QWeylAlgebra.degreeLE q ι m)).quotKerEquivRange.rank_eq
  rw [LinearMap.ker_domRestrict, LinearMap.range_domRestrict, ker_mkQ] at h
  rw [← h, finrank_tensorProduct, ← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank]
  rfl

end Checks.HomologicalDimension
