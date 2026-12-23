import Canon.Lemmas.ComparisonTheorems.QuantumAffine.LowestPair
import Canon.Lemmas.QuantumAffine.Borel.NodeZero

/-!
# The Serre relations of the node zero in half of a quantum affine algebra

The element `e₀` of a path to the highest root and the `x⁺_{i,0}` satisfy the Serre relations of
the extended diagram.

## Main statements

* `ComparisonTheorems.QuantumAffine.HalfLoop.qSerre_eZero_x`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace ComparisonTheorems.QuantumAffine.HalfLoop

variable {I : Type} [Fintype I] [DecidableEq I] {A : Type*} [Ring A] [Algebra ℂ A]
  {C : CartanDatum I} {q : ℂˣ} {K : (I → ℤ) → Aˣ} {x : ℤˣ → I → ℕ → A} {h : I → ℕ → A}
  (H : HalfLoop C q K x h) (hC : C.IsFiniteType)
  (hind : C.IsIndecomposable) {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
include H hC hind hpath

/-- The Serre relation of `e₀` and `x⁺_{i,0}` when `θ = α_i`. -/
theorem qSerre_eZero_x_three {i : I} (hi : C.highestRoot = Pi.single i 1) :
    qSerre ℂ (qPow C q i) 3 (eZero K x l j) (x 1 i 0) = 0 := by
  have hθ := hC.isGreatest_highestRoot hind
  have hall : ∀ a, a = i := fun a => by
    by_contra ha
    have := hθ.2 (C.single_mem_roots a) a
    simp [hi, ha] at this
  obtain rfl := hall j
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
    obtain rfl := hall a
    have h := congrFun hpath.2 a
    have := List.count_pos_iff.2 ha
    simp [pathSum, hi] at h
    omega
  set v := qPow C q j with hv
  have he0 : eZero K x [] j = x (-1) j 1 * ((K (Pi.single j 1))⁻¹ : Aˣ) := by
    rw [eZero, pathSum_nil]
    rfl
  set L : A := (((K (Pi.single j 1))⁻¹ : Aˣ) : A) with hL
  set e := x 1 j 0 with he
  set y₁ := x (-1) j 1
  set y₂ := x (-1) j 2
  have hKy : ∀ r, L * x (-1) j r = ((v ^ (2 : ℤ) : ℂˣ) : ℂ) • (x (-1) j r * L) :=
    fun r => by
      have h := inv_mul_smul (mem_adWeight.1 (H.x_mem_adWeight (-1) j r) j)
      rwa [Units.val_neg, Units.val_one, neg_one_smul, C.toWeight_neg, Pi.neg_apply,
        ChevalleyTriples.toWeight_single_apply, C.cartan_diag, zpow_neg, inv_inv] at h
  have hKe : L * e = (((v ^ (2 : ℤ))⁻¹ : ℂˣ) : ℂ) • (e * L) := H.inv_mul_x j 0
  have hKH : L * h j 1 = h j 1 * L := (H.K_h _ j 1).units_inv_left
  rw [he0]
  -- three twisted commutators with `e₀`, the last one zero
  have hD1 : e * (y₁ * L) - ((v ^ (2 : ℤ) : ℂˣ) : ℂ) • (y₁ * L * e) = h j 1 := by
    rw [mul_assoc y₁, hKe, mul_smul_comm, smul_smul, Units.mul_inv, one_smul, ← H.adRaise_x_neg j,
      adRaise_apply, sub_mul]
    simp only [mul_assoc]
    rfl
  obtain ⟨c, hD2⟩ : ∃ c : ℂ, h j 1 * (y₁ * L) - (y₁ * L) * h j 1 = c • (y₂ * L) := by
    have hh := H.h_x (-1) j j 1 1 one_ne_zero
    exact ⟨_, by
      rw [mul_assoc y₁, hKH, ← mul_assoc, ← mul_assoc, ← sub_mul, hh, smul_mul_assoc]⟩
  have hD3 : y₂ * L * (y₁ * L) - (((v ^ (2 : ℤ))⁻¹ : ℂˣ) : ℂ) • (y₁ * L * (y₂ * L)) = 0 := by
    have hxx := H.x_succ_mul (-1) j 1
    rw [Units.val_neg, Units.val_one, neg_one_mul, zpow_neg] at hxx
    rw [mul_assoc y₂, ← mul_assoc L y₁, hKy, mul_assoc y₁ L, ← mul_assoc L y₂, hKy]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc]
    rw [hxx, ← hv]
    simp only [mul_assoc, smul_mul_assoc, smul_smul, Units.mul_inv, Units.inv_mul, one_smul,
      y₁, sub_self]
  have key := congrArg (c • ·) hD3
  simp only [smul_sub, smul_zero] at key
  rw [← smul_mul_assoc c (y₂ * L), smul_comm c, ← mul_smul_comm c (y₁ * L) (y₂ * L), ← hD2,
    ← hD1] at key
  simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [qBinomial, pow_succ]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
    at key ⊢
  linear_combination (norm := (match_scalars <;> simp <;> field_simp <;> ring)) (-1 : ℂ) • key

/-- **The Serre relation of `e₀` and `x⁺_{i,0}`**: `(θ,θ) = 2 d₀` and `(θ,α_i) = m d₀`. -/
theorem qSerre_eZero_x (hq : ¬ IsOfFinOrder q) (hX : ∀ i, x 1 i 1 ≠ 0)
    (hX2 : ∀ i, x (-1) i 1 * x (-1) i 1 ≠ 0) (i : I) {d₀ m : ℕ}
    (hd : C.rootNorm C.highestRoot = 2 * d₀)
    (hm : (C.d i : ℤ) * C.toWeight C.highestRoot i = m * d₀) :
    qSerre ℂ (q ^ d₀) (m + 1) (eZero K x l j) (x 1 i 0) = 0 := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have hθ := hC.isGreatest_highestRoot hind
  have hd0 : 0 < (d₀ : ℤ) := by
    have := hC C.highestRoot (CartanDatum.ne_zero_of_mem_roots hθ.1)
    omega
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hle : (C.d i : ℤ) ≤ d₀ := by
    have := hC.rootNorm_le_rootNorm_highestRoot C hind (C.single_mem_roots i)
    rw [C.rootNorm_single, hd] at this
    omega
  have hm2 : m ≤ 2 := by
    have h := hC.form_toWeight_sq_le C.highestRoot (Pi.single i 1)
    rw [C.form_toWeight_comm, C.form_single_left, hm] at h
    rw [hd, C.rootNorm_single] at h
    by_contra hm3
    have hm3' : (3 : ℤ) ≤ m := by omega
    nlinarith [mul_le_mul hm3' hm3' (by norm_num) (by positivity), mul_pos hd0 hd0,
      mul_le_mul_of_nonneg_left hle hd0.le]
  interval_cases m
  · have hk : C.toWeight C.highestRoot i = 0 := by
      rcases mul_eq_zero.1 (show (C.d i : ℤ) * C.toWeight C.highestRoot i = 0 by simpa using hm)
        with h | h
      · omega
      · exact h
    have h := H.qSerre_x_eZero hC hqi hind hpath i (n := 0) (by exact_mod_cast hk)
    simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h ⊢
    simp [qBinomial] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
  · have hpos : 0 < C.toWeight C.highestRoot i := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hdi.le (not_lt.1 h)
      push_cast at hm
      omega
    have hv : q ^ d₀ = qPow C q i ^ C.toWeight C.highestRoot i := by
      rw [qPow, ← zpow_natCast q, ← zpow_natCast q, ← zpow_mul, hm]
      simp
    rw [hv]
    exact H.qSerre_eZero_x_two hC hqi hX hind hpath hX2 hpos (by rw [hd, mul_assoc, hm]; simp)
  · have hi : C.highestRoot = Pi.single i 1 := sub_eq_zero.1 <| by
      by_contra h
      have h' := hC _ h
      rw [C.rootNorm_sub, C.form_toWeight_comm, C.form_single_left, C.rootNorm_single, hd, hm] at h'
      push_cast at h'
      omega
    have hdd : d₀ = C.d i := by
      rw [hi, C.rootNorm_single] at hd
      omega
    rw [hdd]
    exact H.qSerre_eZero_x_three hC hind hpath hi

end ComparisonTheorems.QuantumAffine.HalfLoop
