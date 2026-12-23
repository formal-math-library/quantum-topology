/-
Absolutely summable Laurent series on a ring.
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Laurent series on a ring

A function on the ring `1 / 2 ≤ ‖s‖ ≤ 1` whose Laurent series is absolutely summable is the sum of
an inner part, a power series in `s`, and an outer part, a series in `1 / (2 s)` without constant
term.  Both parts are families of coefficients in `ℓ¹`, and the parts of a product are continuous
bilinear maps of the parts of the factors.

## Main definitions

* `BareCurves.Series`: the families of coefficients.
* `BareCurves.Series.inner`, `BareCurves.Series.outer`: the two functions of such a family.
* `BareCurves.Series.mulInner`, `BareCurves.Series.mulOuter`, `BareCurves.Series.crossInner`,
  `BareCurves.Series.crossOuter`: the parts of products.
-/

open scoped ENNReal lp

noncomputable section

namespace BareCurves

/-- Absolutely summable families of real numbers. -/
abbrev Series : Type :=
  lp (fun _ : ℕ => ℝ) 1

namespace Series

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasSum_norm (a : Series) : HasSum (fun i => ‖a i‖) ‖a‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) a

/-- The family of coefficients of a single power. -/
def monomial (i : ℕ) : Series :=
  lp.single 1 i 1

theorem norm_monomial (i : ℕ) : ‖monomial i‖ = 1 := by
  rw [monomial, lp.norm_single (by simp), norm_one]

variable [CompleteSpace V]

theorem summable_smul (a : Series) {v : ℕ → V} {C : ℝ} (hv : ∀ i, ‖v i‖ ≤ C) :
    Summable fun i => a i • v i :=
  Summable.of_norm_bounded (a.hasSum_norm.summable.mul_right C) fun i => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)

/-- The sum `∑ a i v i`, for a bounded family of vectors `v`. -/
def sum (v : ℕ → V) (C : ℝ) (hv : ∀ i, ‖v i‖ ≤ C) : Series →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' i, a i • v i
      map_add' := fun a b => by
        rw [← (a.summable_smul hv).tsum_add (b.summable_smul hv)]
        exact tsum_congr fun i => add_smul _ _ _
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← (a.summable_smul hv).tsum_const_smul]
        exact tsum_congr fun i => smul_assoc c (a i) (v i) } C fun a => by
    have h := tsum_of_norm_bounded (a.hasSum_norm.mul_right C) (f := fun i => a i • v i) fun i => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)
    rwa [mul_comm] at h

theorem sum_apply {v : ℕ → V} {C : ℝ} (hv : ∀ i, ‖v i‖ ≤ C) (a : Series) :
    sum v C hv a = ∑' i, a i • v i :=
  rfl

theorem norm_sum_le {v : ℕ → V} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, ‖v i‖ ≤ C) :
    ‖sum v C hv‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

theorem sum_monomial {v : ℕ → V} {C : ℝ} (hv : ∀ i, ‖v i‖ ≤ C) (i : ℕ) :
    sum v C hv (monomial i) = v i := by
  rw [sum_apply, tsum_eq_single i fun j hj => ?_]
  · simp [monomial]
  · rw [monomial, lp.single_apply_ne _ _ _ hj, zero_smul]

omit [CompleteSpace V] in
/-- Continuous linear maps that agree on the powers are equal. -/
theorem ext_monomial {L L' : Series →L[ℝ] V} (h : ∀ i, L (monomial i) = L' (monomial i)) :
    L = L' := by
  refine ContinuousLinearMap.ext fun a => ?_
  have h1 := lp.hasSum_single (p := 1) (by simp) a
  have h2 (i : ℕ) : lp.single 1 i (a i) = a i • monomial i := by
    rw [monomial, ← lp.single_smul, smul_eq_mul, mul_one]
  simp only [h2] at h1
  have h3 := h1.mapL L
  simp only [map_smul, h] at h3
  have h4 := h1.mapL L'
  simp only [map_smul] at h4
  exact h3.unique h4

/-- The bilinear map with `e i * e j = w i j e (c i j)` for the powers `e`. -/
def product (w : ℕ → ℕ → ℝ) (c : ℕ → ℕ → ℕ) (hw : ∀ i j, ‖w i j‖ ≤ 1) :
    Series →L[ℝ] Series →L[ℝ] Series :=
  have h (i j : ℕ) : ‖w i j • monomial (c i j)‖ ≤ 1 := by
    rw [norm_smul, norm_monomial, mul_one]
    exact hw i j
  sum (fun i => sum (fun j => w i j • monomial (c i j)) 1 (h i)) 1 fun i =>
    norm_sum_le zero_le_one (h i)

theorem norm_product_le {w : ℕ → ℕ → ℝ} {c : ℕ → ℕ → ℕ} (hw : ∀ i j, ‖w i j‖ ≤ 1) :
    ‖product w c hw‖ ≤ 1 := by
  unfold product
  exact norm_sum_le zero_le_one _

theorem product_monomial {w : ℕ → ℕ → ℝ} {c : ℕ → ℕ → ℕ} (hw : ∀ i j, ‖w i j‖ ≤ 1) (i j : ℕ) :
    product w c hw (monomial i) (monomial j) = w i j • monomial (c i j) := by
  rw [product, sum_monomial, sum_monomial]

/-- The product of two power series in `s`. -/
def mulInner : Series →L[ℝ] Series →L[ℝ] Series :=
  product (fun _ _ => 1) (fun i j => i + j) fun _ _ => norm_one.le

/-- The product of two outer series. -/
def mulOuter : Series →L[ℝ] Series →L[ℝ] Series :=
  product (fun _ _ => 1) (fun i j => i + j + 1) fun _ _ => norm_one.le

/-- The outer part of the product of an inner and an outer series. -/
def crossOuter : Series →L[ℝ] Series →L[ℝ] Series :=
  product (fun i j => if i ≤ j then (2 ^ i)⁻¹ else 0) (fun i j => j - i) fun i j => by
    split_ifs
    · rw [norm_inv, norm_pow, Real.norm_two]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    · simp

/-- The inner part of the product of an inner and an outer series. -/
def crossInner : Series →L[ℝ] Series →L[ℝ] Series :=
  product (fun i j => if i ≤ j then 0 else (2 ^ (j + 1))⁻¹) (fun i j => i - (j + 1)) fun i j => by
    split_ifs
    · simp
    · rw [norm_inv, norm_pow, Real.norm_two]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

/-- The power series with the coefficients `a`. -/
def inner (a : Series) (s : ℂ) : ℂ :=
  ∑' i, a i • s ^ i

/-- The series in `1 / (2 s)` with the coefficients `a` and without constant term. -/
def outer (a : Series) (s : ℂ) : ℂ :=
  ∑' i, a i • (2 * s)⁻¹ ^ (i + 1)

theorem norm_pow_le_one {s : ℂ} (hs : ‖s‖ ≤ 1) (i : ℕ) : ‖s ^ i‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg s) hs

theorem norm_inv_le_one {s : ℂ} (hs : 1 / 2 ≤ ‖s‖) : ‖(2 * s)⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_mul, Complex.norm_two]
  exact inv_le_one_of_one_le₀ (by linarith)

theorem inner_eq_sum {s : ℂ} (hs : ‖s‖ ≤ 1) (a : Series) :
    a.inner s = sum (fun i => s ^ i) 1 (norm_pow_le_one hs) a :=
  rfl

theorem outer_eq_sum {s : ℂ} (hs : 1 / 2 ≤ ‖s‖) (a : Series) :
    a.outer s = sum (fun i => (2 * s)⁻¹ ^ (i + 1)) 1
      (fun i => norm_pow_le_one (norm_inv_le_one hs) (i + 1)) a :=
  rfl

/-- Two continuous bilinear maps that agree on the powers are equal. -/
theorem ext_monomial₂ {B B' : Series →L[ℝ] Series →L[ℝ] ℂ}
    (h : ∀ i j, B (monomial i) (monomial j) = B' (monomial i) (monomial j)) (a b : Series) :
    B a b = B' a b := by
  rw [ext_monomial fun i => ext_monomial (h i)]

theorem inner_mulInner {s : ℂ} (hs : ‖s‖ ≤ 1) (a b : Series) :
    (mulInner a b).inner s = a.inner s * b.inner s := by
  simp only [inner_eq_sum hs]
  set L := sum (fun i => s ^ i) 1 (norm_pow_le_one hs)
  refine ext_monomial₂ (B := (ContinuousLinearMap.compL ℝ Series Series ℂ L).comp mulInner)
    (B' := (ContinuousLinearMap.mul ℝ ℂ).bilinearComp L L) (fun i j => ?_) a b
  simp [L, mulInner, product_monomial, sum_monomial, pow_add]

theorem outer_mulOuter {s : ℂ} (hs : 1 / 2 ≤ ‖s‖) (a b : Series) :
    (mulOuter a b).outer s = a.outer s * b.outer s := by
  simp only [outer_eq_sum hs]
  set L := sum (fun i => (2 * s)⁻¹ ^ (i + 1)) 1
    (fun i => norm_pow_le_one (norm_inv_le_one hs) (i + 1))
  refine ext_monomial₂ (B := (ContinuousLinearMap.compL ℝ Series Series ℂ L).comp mulOuter)
    (B' := (ContinuousLinearMap.mul ℝ ℂ).bilinearComp L L) (fun i j => ?_) a b
  simp only [L, mulOuter, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    product_monomial, one_smul, sum_monomial, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.mul_apply']
  ring

theorem inner_crossInner_add {s : ℂ} (hs : 1 / 2 ≤ ‖s‖) (hs' : ‖s‖ ≤ 1) (a b : Series) :
    (crossInner a b).inner s + (crossOuter a b).outer s = a.inner s * b.outer s := by
  have h0 : s ≠ 0 := norm_pos_iff.1 (by linarith)
  simp only [outer_eq_sum hs, inner_eq_sum hs']
  set L := sum (fun i => (2 * s)⁻¹ ^ (i + 1)) 1
    (fun i => norm_pow_le_one (norm_inv_le_one hs) (i + 1))
  set L' := sum (fun i => s ^ i) 1 (norm_pow_le_one hs')
  refine ext_monomial₂ (B := (ContinuousLinearMap.compL ℝ Series Series ℂ L').comp crossInner +
      (ContinuousLinearMap.compL ℝ Series Series ℂ L).comp crossOuter)
    (B' := (ContinuousLinearMap.mul ℝ ℂ).bilinearComp L' L) (fun i j => ?_) a b
  simp only [L, L', crossOuter, crossInner, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, product_monomial, map_smul,
    sum_monomial, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply']
  have h2 : s * (2 * s)⁻¹ = 2⁻¹ := by
    field_simp
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, zero_smul, zero_add, Complex.real_smul, add_assoc,
      pow_add _ i (k + 1), ← mul_assoc, ← mul_pow, h2]
    push_cast
    rw [inv_pow 2]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 h)
    rw [zero_smul, add_zero, Complex.real_smul, show j.succ + k - (j + 1) = k by omega,
      pow_add s, mul_right_comm, ← mul_pow, h2]
    push_cast
    rw [inv_pow]

end Series

end BareCurves
