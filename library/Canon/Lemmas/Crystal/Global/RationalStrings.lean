/-
The rational forms of `f` and of `V(λ)`: strings along one generator, and the weight grading.
-/
import Canon.Lemmas.Crystal.Global.IntegrableStable
import Canon.Lemmas.Crystal.Global.StringIntegral
import Canon.Lemmas.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.KashiwaraOperator
import Canon.Lemmas.QuantumGroup.WeightGrading

/-!
# The rational forms along the strings of a generator

Write `A = ℚ[q, q⁻¹]`, `f_A` for the rational form of the negative part `f`, `V_A` for the
rational form of `V(λ)`, and `θ_i^(s)` for the divided powers of the generators.  The lower forms
`lowerForm C i c`, the `A`-spans of the products `θ_i^(s) y` with `s ≥ c` and `y ∈ f_A`, carry the
induction that constructs the global bases.  This file collects what is needed about them.

## Main results

* `QuantumGroup.LusztigAlgebraB.exists_eq_theta_pow_mul_of_mem_lowerForm`,
  `QuantumGroup.LusztigAlgebraB.kashiwaraF_pow_kashiwaraE_pow_theta_pow_mul`: the elements of
  `lowerForm C i c` are left multiples of `θ_i ^ c`, and `f̃_i^c ẽ_i^c` fixes these.
* `QuantumGroup.LusztigAlgebraB.mem_lowerForm_of_theta_mul`: a left multiple of `θ_i` that lies
  in `f_A` lies in `lowerForm C i 1`.
* `QuantumGroup.LusztigAlgebraB.toSubmodule_rationalForm_le_iSup`: `f_A` is graded by the
  weights.
* `QuantumGroup.LusztigAlgebraB.mem_lowerFormPart`: a homogeneous element of `lowerForm C i c` is
  an `A`-combination of products `θ_i^(s) y` with `s ≥ c` and `y ∈ f_A` homogeneous.
* `QuantumGroup.LusztigAlgebraB.mem_iSup_lowerFormPart`: a homogeneous element of `f_A` of
  nonzero weight is a sum of homogeneous elements of the lower forms `lowerForm C i 1`.
* `QuantumGroup.IntegrableModule.RootForm.rationalForm_le_iSup`,
  `QuantumGroup.IntegrableModule.RootForm.mem_lowerFormPart`: the same gradings for `V(λ)`.
-/

/-- Let `W` be an independent family of submodules over a ring `R`, and `T` a family of
submodules over a semiring `S` acting compatibly, with `T ν ≤ W ν` for all `ν`.  If `x` lies in
`W μ`, `q` lies in the span of the other members of the family `W`, and `x + q` is a sum of
elements of the `T ν`, then `x` lies in `T μ`: it is the component of index `μ` of `x + q`. -/
theorem iSupIndep.mem_of_add_mem_iSup {S R M ι : Type*} [Semiring S] [Ring R] [AddCommGroup M]
    [Module R M] [Module S M] [SMul S R] [IsScalarTower S R M] {W : ι → Submodule R M}
    (hW : iSupIndep W) {T : ι → Submodule S M} (hT : ∀ ν, T ν ≤ (W ν).restrictScalars S)
    {μ : ι} {x q : M} (hx : x ∈ W μ) (hq : q ∈ ⨆ ν, ⨆ (_ : ν ≠ μ), W ν)
    (h : x + q ∈ ⨆ ν, T ν) : x ∈ T μ := by
  rw [iSup_split_single _ μ, Submodule.mem_sup] at h
  obtain ⟨a, ha, b, hb, hab⟩ := h
  have hle : (⨆ ν, ⨆ (_ : ν ≠ μ), T ν) ≤
      (⨆ ν, ⨆ (_ : ν ≠ μ), W ν).restrictScalars S :=
    iSup₂_le fun ν hν => (hT ν).trans
      (Submodule.restrictScalars_mono S (le_iSup₂ (f := fun ν (_ : ν ≠ μ) => W ν) ν hν))
  have hb' : b ∈ ⨆ ν, ⨆ (_ : ν ≠ μ), W ν := hle hb
  have h1 : x - a = b - q := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm b a]
    exact hab.symm
  have h0 : x - a = 0 :=
    Submodule.disjoint_def.mp (hW μ) _ (sub_mem hx (hT μ ha)) (h1 ▸ sub_mem hb' hq)
  rw [sub_eq_zero.mp h0]
  exact ha

namespace QuantumGroup

/-- The quantum binomial coefficients in `q ^ d` are Laurent polynomials in `q`. -/
theorem qBinomial_X_pow_mem_laurentSubalgebra (d m r : ℕ) :
    qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) m r ∈
      laurentSubalgebra ℚ ℚ := by
  refine qBinomial_mem (laurentSubalgebra ℚ ℚ) _ ?_ ?_ m r
  · rw [Units.val_pow_eq_pow_val, Units.val_mk0]
    exact pow_mem (X_mem_laurentSubalgebra ℚ) d
  · rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0, ← inv_pow]
    exact pow_mem (inv_X_mem_laurentSubalgebra ℚ) d

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- `e'_i` kills the divided powers `θ_j^(m)` with `j ≠ i`. -/
theorem der_dividedPower_theta_of_ne {i j : I} (h : j ≠ i) (m : ℕ) :
    der C i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (theta C j) m) = 0 :=
  der_eq_zero_of_mem_weightSpace C i (dividedPower_theta_mem_weightSpace C _ j m)
    (by rw [Finsupp.single_eq_of_ne (Ne.symm h)])

/-! ### The lower forms -/

/-- The products `θ_i^(s) y` with `s ≥ c` and `y` in the rational form lie in
`lowerForm C i c`. -/
theorem dividedPower_mul_mem_lowerForm (i : I) {c s : ℕ} (hs : c ≤ s) {y : LusztigAlgebraB C}
    (hy : y ∈ rationalForm C) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) s * y ∈
      lowerForm C i c :=
  Submodule.subset_span ⟨s, hs, y, hy, rfl⟩

/-- The elements of `lowerForm C i c` are left multiples of `θ_i ^ c`. -/
theorem exists_eq_theta_pow_mul_of_mem_lowerForm (i : I) (c : ℕ) {x : LusztigAlgebraB C}
    (hx : x ∈ lowerForm C i c) : ∃ z, x = theta C i ^ c * z := by
  refine Submodule.span_induction (p := fun x _ => ∃ z, x = theta C i ^ c * z) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, hs, y, -, rfl⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    refine ⟨Ring.inverse (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
      C.d i) (c + t)) • (theta C i ^ t * y), ?_⟩
    rw [dividedPowerB, pow_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
  · exact ⟨0, (mul_zero _).symm⟩
  · rintro a b _ _ ⟨za, rfl⟩ ⟨zb, rfl⟩
    exact ⟨za + zb, (mul_add _ _ _).symm⟩
  · rintro a b _ ⟨zb, rfl⟩
    exact ⟨(a : RatFunc ℚ) • zb, (mul_smul_comm (a : RatFunc ℚ) (theta C i ^ c) zb).symm⟩

/-- The elements of `lowerForm C i 1` are left multiples of `θ_i`. -/
theorem exists_eq_theta_mul_of_mem_lowerForm (i : I) {x : LusztigAlgebraB C}
    (hx : x ∈ lowerForm C i 1) : ∃ z, x = theta C i * z := by
  obtain ⟨z, hz⟩ := exists_eq_theta_pow_mul_of_mem_lowerForm C i 1 hx
  exact ⟨z, by rw [hz, pow_one]⟩

/-- `f̃_i^m ẽ_i^m` fixes the left multiples of `θ_i ^ m`. -/
theorem kashiwaraF_pow_kashiwaraE_pow_theta_pow_mul (i : I) (m : ℕ) (z : LusztigAlgebraB C) :
    (kashiwaraF C i ^ m) ((kashiwaraE C i ^ m) (theta C i ^ m * z)) = theta C i ^ m * z := by
  refine kashiwara_induction C i (P := fun z =>
    (kashiwaraF C i ^ m) ((kashiwaraE C i ^ m) (theta C i ^ m * z)) = theta C i ^ m * z)
    ?_ ?_ ?_ z
  · rw [mul_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [mul_add, map_add, map_add, hx, hy]
  · intro k u hu
    have h1 : theta C i ^ m * (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
        C.d i) (theta C i) k * u) =
        (Ring.inverse (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
          C.d i) k) * qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
          C.d i) (k + m)) • (kashiwaraF C i ^ m) ((kashiwaraF C i ^ k) u) := by
      rw [← Module.End.mul_apply, ← pow_add, kashiwaraF_pow_apply_of_der_eq_zero C i (m + k) hu,
        ← mul_assoc, dividedPowerB, mul_smul_comm, ← pow_add, add_comm m k,
        theta_pow_eq_smul_dividedPower C i (k + m), smul_smul, smul_mul_assoc]
    rw [h1, map_smul, map_smul, kashiwaraE_pow_kashiwaraF_pow_apply]

/-- `f̃_i ẽ_i` fixes the left multiples of `θ_i`. -/
theorem kashiwaraF_kashiwaraE_theta_mul (i : I) (z : LusztigAlgebraB C) :
    kashiwaraF C i (kashiwaraE C i (theta C i * z)) = theta C i * z := by
  have h := kashiwaraF_pow_kashiwaraE_pow_theta_pow_mul C i 1 z
  rwa [pow_one, pow_one, pow_one] at h

/-- A left multiple of `θ_i` killed by `e'_i` is zero. -/
theorem theta_mul_eq_zero_of_der_eq_zero (i : I) {z : LusztigAlgebraB C}
    (h : der C i (theta C i * z) = 0) : theta C i * z = 0 := by
  rw [← kashiwaraF_kashiwaraE_theta_mul, kashiwaraE_apply_of_der_eq_zero C i h, map_zero]

/-- A left multiple of `θ_i` in the rational form of `f` is a combination, with coefficients
in `ℚ[q, q⁻¹]`, of products `θ_i^(s) y` with `s ≥ 1` and `y` in the rational form: in its string
decomposition `∑ a, θ_i^(a) u_a`, which is defined over `ℚ[q, q⁻¹]`, the term `u_0` vanishes. -/
theorem mem_lowerForm_of_theta_mul (i : I) {y : LusztigAlgebraB C}
    (hP : theta C i * y ∈ rationalForm C) : theta C i * y ∈ lowerForm C i 1 := by
  obtain ⟨M, u, hu, huA, hsum⟩ := exists_eq_sum_dividedPower_mul C (laurentSubalgebra ℚ ℚ)
    (X_mem_laurentSubalgebra ℚ) (inv_X_mem_laurentSubalgebra ℚ) i hP
  rcases M with _ | M
  · rw [hsum, Finset.sum_range_zero]
    exact zero_mem _
  · rw [Finset.sum_range_succ', dividedPower_theta_zero, one_mul] at hsum
    have htail : ∑ a ∈ Finset.range M,
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (a + 1) * u (a + 1) ∈ lowerForm C i 1 :=
      sum_mem fun a _ => dividedPower_mul_mem_lowerForm C i (Nat.le_add_left 1 a) (huA (a + 1))
    obtain ⟨z, hz⟩ := exists_eq_theta_mul_of_mem_lowerForm C i htail
    have h0 : u 0 = theta C i * (y - z) := by
      rw [mul_sub, ← hz, hsum, add_sub_cancel_left]
    have h1 : u 0 = 0 := by
      rw [h0]
      exact theta_mul_eq_zero_of_der_eq_zero C i (h0 ▸ hu 0)
    rw [hsum, h1, add_zero]
    exact htail

/-! ### The weight grading of the rational form -/

/-- The products of divided powers `θ_i^(m)` are homogeneous. -/
theorem exists_mem_weightSpace_of_mem_closure {x : LusztigAlgebraB C}
    (hx : x ∈ Submonoid.closure {x : LusztigAlgebraB C | ∃ (i : I) (m : ℕ), x =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) m}) :
    ∃ ξ : I →₀ ℕ, x ∈ weightSpace C ξ := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, m, rfl⟩ := hx
    exact ⟨_, dividedPower_theta_mem_weightSpace C _ i m⟩
  | one => exact ⟨0, one_mem_weightSpace C⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ξ, hξ⟩ := hx
    obtain ⟨η, hη⟩ := hy
    exact ⟨ξ + η, mul_mem_weightSpace C hξ hη⟩

/-- The rational form of `f` is spanned over `ℚ[q, q⁻¹]` by the products of divided powers. -/
theorem toSubmodule_rationalForm_eq_span_closure :
    (rationalForm C).toSubmodule = Submodule.span (laurentSubalgebra ℚ ℚ)
      (Submonoid.closure {x : LusztigAlgebraB C | ∃ (i : I) (m : ℕ), x =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) m} : Set (LusztigAlgebraB C)) :=
  Algebra.adjoin_eq_span _ _

/-- The rational form of `f` is graded by the weights: it is the sum of its parts in the weight
spaces. -/
theorem toSubmodule_rationalForm_le_iSup :
    (rationalForm C).toSubmodule ≤ ⨆ ξ : I →₀ ℕ, (rationalForm C).toSubmodule ⊓
      (weightSpace C ξ).restrictScalars (laurentSubalgebra ℚ ℚ) := by
  have h := toSubmodule_rationalForm_eq_span_closure C
  rw [h]
  refine Submodule.span_le.mpr fun x hx => ?_
  obtain ⟨ξ, hξ⟩ := exists_mem_weightSpace_of_mem_closure C hx
  exact Submodule.mem_iSup_of_mem ξ ⟨Submodule.subset_span hx, hξ⟩

/-! ### The weight grading of the lower forms -/

/-- The part of weight `ξ` of `lowerForm C i c`: the `ℚ[q, q⁻¹]`-span of the products
`θ_i^(s) y` with `s ≥ c` and `y` in the rational form of `f`, homogeneous of weight `η` with
`η + s i = ξ`. -/
noncomputable def lowerFormPart (i : I) (c : ℕ) (ξ : I →₀ ℕ) :
    Submodule (laurentSubalgebra ℚ ℚ) (LusztigAlgebraB C) :=
  Submodule.span (laurentSubalgebra ℚ ℚ)
    {x | ∃ (s : ℕ) (η : I →₀ ℕ) (y : LusztigAlgebraB C), c ≤ s ∧ η + Finsupp.single i s = ξ ∧
      y ∈ rationalForm C ∧ y ∈ weightSpace C η ∧ x =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) s *
          y}

/-- The part of weight `ξ` of `lowerForm C i c` lies in `lowerForm C i c`. -/
theorem lowerFormPart_le_lowerForm (i : I) (c : ℕ) (ξ : I →₀ ℕ) :
    lowerFormPart C i c ξ ≤ lowerForm C i c :=
  Submodule.span_mono fun _ ⟨s, _, y, hs, _, hy, _, hx⟩ => ⟨s, hs, y, hy, hx⟩

/-- The part of weight `ξ` of `lowerForm C i c` lies in the weight space `f_ξ`. -/
theorem lowerFormPart_le_weightSpace (i : I) (c : ℕ) (ξ : I →₀ ℕ) :
    lowerFormPart C i c ξ ≤ (weightSpace C ξ).restrictScalars (laurentSubalgebra ℚ ℚ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, η, y, -, rfl, -, hy, rfl⟩
  have h := mul_mem_weightSpace C (dividedPower_theta_mem_weightSpace C
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) i s) hy
  rwa [add_comm] at h

/-- `lowerForm C i c` is the sum of its parts in the weight spaces. -/
theorem lowerForm_le_iSup_lowerFormPart (i : I) (c : ℕ) :
    lowerForm C i c ≤ ⨆ ξ : I →₀ ℕ, lowerFormPart C i c ξ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, hs, y, hy, rfl⟩
  refine Submodule.iSup_induction _ (motive := fun y =>
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) s * y ∈
      ⨆ ξ : I →₀ ℕ, lowerFormPart C i c ξ) (toSubmodule_rationalForm_le_iSup C hy) ?_ ?_ ?_
  · rintro η y ⟨hy, hη⟩
    exact Submodule.mem_iSup_of_mem (η + Finsupp.single i s)
      (Submodule.subset_span ⟨s, η, y, hs, rfl, hy, hη, rfl⟩)
  · rw [mul_zero]
    exact zero_mem _
  · intro y z hy hz
    rw [mul_add]
    exact add_mem hy hz

/-- A homogeneous element of `lowerForm C i c`, of weight `ξ`, is a combination with
coefficients in `ℚ[q, q⁻¹]` of products `θ_i^(s) y` with `s ≥ c` and `y` in the rational form,
homogeneous of weight `η` with `η + s i = ξ`. -/
theorem mem_lowerFormPart (i : I) {c : ℕ} {ξ : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ lowerForm C i c) (hξ : x ∈ weightSpace C ξ) : x ∈ lowerFormPart C i c ξ :=
  (iSupIndep_weightSpace C).mem_of_add_mem_iSup (lowerFormPart_le_weightSpace C i c) hξ
    (zero_mem _) (by rw [add_zero]; exact lowerForm_le_iSup_lowerFormPart C i c hx)

/-- The rational form of `f` is spanned by `1` and the lower forms `lowerForm C i 1`. -/
theorem toSubmodule_rationalForm_le_sup :
    (rationalForm C).toSubmodule ≤
      Submodule.span (laurentSubalgebra ℚ ℚ) {(1 : LusztigAlgebraB C)} ⊔
        ⨆ i : I, lowerForm C i 1 := by
  have h := toSubmodule_rationalForm_eq_span_closure C
  rw [h]
  refine Submodule.span_le.mpr fun x hx => ?_
  induction hx using Submonoid.closure_induction_left with
  | one => exact Submodule.mem_sup_left (Submodule.subset_span rfl)
  | mul_left x hx y hy ih =>
    obtain ⟨i, m, rfl⟩ := hx
    rcases m with _ | m
    · rw [dividedPower_zero, one_mul]
      exact ih
    · have hy' : y ∈ (rationalForm C).toSubmodule := by
        rw [h]
        exact Submodule.subset_span hy
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i
        (dividedPower_mul_mem_lowerForm C i (Nat.le_add_left 1 m) hy'))

/-- A homogeneous element of the rational form of `f`, of nonzero weight `ξ`, is a sum of
homogeneous elements of weight `ξ` of the lower forms `lowerForm C i 1`. -/
theorem mem_iSup_lowerFormPart {ξ : I →₀ ℕ} (hξ : ξ ≠ 0) {x : LusztigAlgebraB C}
    (hx : x ∈ rationalForm C) (hxξ : x ∈ weightSpace C ξ) :
    x ∈ ⨆ i : I, lowerFormPart C i 1 ξ := by
  have h1 : x ∈ ⨆ ν : I →₀ ℕ,
      (Submodule.span (laurentSubalgebra ℚ ℚ) {(1 : LusztigAlgebraB C)} ⊓
        (weightSpace C ν).restrictScalars (laurentSubalgebra ℚ ℚ)) ⊔
      ⨆ i : I, lowerFormPart C i 1 ν := by
    refine SetLike.le_def.mp (sup_le ?_ (iSup_le fun i => ?_))
      (toSubmodule_rationalForm_le_sup C hx)
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_sup_left
        ⟨Submodule.subset_span rfl, one_mem_weightSpace C⟩)
    · exact (lowerForm_le_iSup_lowerFormPart C i 1).trans
        (iSup_mono fun ν => le_sup_of_le_right (le_iSup (fun i => lowerFormPart C i 1 ν) i))
  have h2 := (iSupIndep_weightSpace C).mem_of_add_mem_iSup
    (fun ν => sup_le inf_le_right (iSup_le fun i => lowerFormPart_le_weightSpace C i 1 ν)) hxξ
    (zero_mem _) (by rw [add_zero]; exact h1)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h2
  have ha0 : a ∈ weightSpace C 0 := by
    refine Submodule.span_induction (p := fun a _ => a ∈ weightSpace C 0) ?_ ?_ ?_ ?_ ha.1
    · rintro _ rfl
      exact one_mem_weightSpace C
    · exact zero_mem _
    · intro a b _ _ ha hb
      exact add_mem ha hb
    · intro r a _ ha
      exact Submodule.smul_mem _ (r : RatFunc ℚ) ha
  have h0 : a = 0 :=
    Submodule.disjoint_def.mp ((iSupIndep_weightSpace C).pairwiseDisjoint (Ne.symm hξ)) a ha0 ha.2
  rw [h0, zero_add]
  exact hb

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### The rational form of `V(λ)` -/

/-- The rational form of `V(λ)` is graded by the weights: it is the sum of its parts in the
weight spaces. -/
theorem rationalForm_le_iSup :
    rationalForm C n ≤ ⨆ ξ : I →₀ ℕ, rationalForm C n ⊓
      (weightSpace C n ξ).restrictScalars (laurentSubalgebra ℚ ℚ) := by
  refine (rationalForm_le_span_inter_weightSpace C n).trans (Submodule.span_le.mpr ?_)
  rintro y ⟨hy, ν, hν⟩
  exact Submodule.mem_iSup_of_mem ν ⟨hy, hν⟩

/-- The part of weight `λ - ξ` of `lowerForm C n i c`: the `ℚ[q, q⁻¹]`-span of the vectors
`θ_i^(s) • y` with `s ≥ c` and `y` in the rational form of `V(λ)`, of weight `λ - η` with
`η + s i = ξ`. -/
noncomputable def lowerFormPart (i : I) (c : ℕ) (ξ : I →₀ ℕ) :
    Submodule (laurentSubalgebra ℚ ℚ) (IntegrableModule.RootForm C n) :=
  Submodule.span (laurentSubalgebra ℚ ℚ)
    {x | ∃ (s : ℕ) (η : I →₀ ℕ) (y : IntegrableModule.RootForm C n), c ≤ s ∧
      η + Finsupp.single i s = ξ ∧ y ∈ rationalForm C n ∧ y ∈ weightSpace C n η ∧ x =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) s • y}

/-- The part of weight `λ - ξ` of `lowerForm C n i c` lies in the weight space of weight
`λ - ξ`. -/
theorem lowerFormPart_le_weightSpace (i : I) (c : ℕ) (ξ : I →₀ ℕ) :
    lowerFormPart C n i c ξ ≤
      (weightSpace C n ξ).restrictScalars (laurentSubalgebra ℚ ℚ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, η, y, -, rfl, -, hy, rfl⟩
  exact dividedPower_theta_smul_mem_weightSpace C n i s hy

/-- `lowerForm C n i c` is the sum of its parts in the weight spaces. -/
theorem lowerForm_le_iSup_lowerFormPart (i : I) (c : ℕ) :
    lowerForm C n i c ≤ ⨆ ξ : I →₀ ℕ, lowerFormPart C n i c ξ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, hs, y, hy, rfl⟩
  refine Submodule.iSup_induction _ (motive := fun y =>
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) s • y ∈ ⨆ ξ : I →₀ ℕ, lowerFormPart C n i c ξ)
    (rationalForm_le_iSup C n hy) ?_ ?_ ?_
  · rintro η y ⟨hy, hη⟩
    exact Submodule.mem_iSup_of_mem (η + Finsupp.single i s)
      (Submodule.subset_span ⟨s, η, y, hs, rfl, hy, hη, rfl⟩)
  · rw [smul_zero]
    exact zero_mem _
  · intro y z hy hz
    rw [smul_add]
    exact add_mem hy hz

/-- A vector of `lowerForm C n i c` of weight `λ - ξ` is a combination with coefficients in
`ℚ[q, q⁻¹]` of vectors `θ_i^(s) • y` with `s ≥ c` and `y` in the rational form, of weight
`λ - η` with `η + s i = ξ`. -/
theorem mem_lowerFormPart (i : I) {c : ℕ} {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ lowerForm C n i c) (hξ : x ∈ weightSpace C n ξ) : x ∈ lowerFormPart C n i c ξ :=
  (iSupIndep_weightSpace C n).mem_of_add_mem_iSup (lowerFormPart_le_weightSpace C n i c) hξ
    (zero_mem _) (by rw [add_zero]; exact lowerForm_le_iSup_lowerFormPart C n i c hx)

end IntegrableModule.RootForm

end QuantumGroup
