/-
Functions whose derivatives up to order two are bounded at a given scale.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.IntervalCases

/-!
# Bounds at the scale `1 / √k`

A function on an open set has the bound `B` at the scale `1 / √k` when its `j`-th derivative is at
most `B * √k ^ j` for `j ≤ 2`.  Such bounds pass to sums, products and composites with functions
whose derivatives are bounded, in particular to exponentials of functions with non-positive real
part.

## Main results

* `ContactOpenBook.IsScaledBound.add`, `sum`, `mul`, `clm_comp`, `comp`, `cexp`: closure properties.
* `ContactOpenBook.IsScaledBound.norm_sub_le`, `norm_fderiv_sub_le`: Lipschitz bounds on convex
  sets.
-/

open scoped ContDiff
open Set Finset

noncomputable section

namespace ContactOpenBook

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The function `f` is smooth on `U` and there its derivatives of order at most two are bounded
by `B` at the scale `1 / √k`. -/
structure IsScaledBound (k B : ℝ) (U : Set E) (f : E → F) : Prop where
  /-- The function is smooth on the set. -/
  contDiffOn : ContDiffOn ℝ ∞ f U
  /-- The derivatives are bounded at the scale. -/
  bound : ∀ y ∈ U, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j f y‖ ≤ B * √k ^ j

namespace IsScaledBound

variable {k B B' : ℝ} {U : Set E} {f g : E → F}

/-- The values are bounded. -/
theorem norm_le (hf : IsScaledBound k B U f) {y : E} (hy : y ∈ U) : ‖f y‖ ≤ B := by
  simpa [norm_iteratedFDeriv_zero] using hf.bound y hy 0 (by norm_num)

/-- The first derivative is bounded. -/
theorem norm_fderiv_le (hf : IsScaledBound k B U f) {y : E} (hy : y ∈ U) :
    ‖fderiv ℝ f y‖ ≤ B * √k := by
  simpa [norm_iteratedFDeriv_one] using hf.bound y hy 1 (by norm_num)

/-- The second derivative is bounded. -/
theorem norm_fderiv_fderiv_le (hk : 0 ≤ k) (hf : IsScaledBound k B U f) {y : E} (hy : y ∈ U) :
    ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B * k := by
  have h := hf.bound y hy 2 le_rfl
  rw [Real.sq_sqrt hk, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
  exact h

/-- A bound at the scale can be enlarged. -/
theorem mono (hf : IsScaledBound k B U f) (h : B ≤ B') : IsScaledBound k B' U f :=
  ⟨hf.contDiffOn, fun y hy j hj => (hf.bound y hy j hj).trans
    (mul_le_mul_of_nonneg_right h (by positivity))⟩

/-- A bound at the scale passes to smaller sets. -/
theorem mono_set (hf : IsScaledBound k B U f) {V : Set E} (h : V ⊆ U) : IsScaledBound k B V f :=
  ⟨hf.contDiffOn.mono h, fun y hy => hf.bound y (h hy)⟩

/-- A bound at the scale is local. -/
theorem congr (hU : IsOpen U) (hf : IsScaledBound k B U f) (h : EqOn g f U) :
    IsScaledBound k B U g := by
  refine ⟨hf.contDiffOn.congr h, fun y hy j hj => ?_⟩
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (Filter.eventually_of_mem (hU.mem_nhds hy) h)
    j).eq_of_nhds]
  exact hf.bound y hy j hj

/-- A constant is bounded by its norm. -/
theorem const (c : F) : IsScaledBound k ‖c‖ U fun _ => c := by
  refine ⟨contDiffOn_const, fun y _ j _ => ?_⟩
  rcases j with _ | j
  · simp
  · simp [iteratedFDeriv_const_of_ne, mul_nonneg]

/-- An affine function with a bound on its values and on its linear part. -/
theorem affine (L : E →L[ℝ] F) (c : F) (hv : ∀ y ∈ U, ‖L y + c‖ ≤ B)
    (hL : ‖L‖ ≤ B * √k) : IsScaledBound k B U fun y => L y + c := by
  refine ⟨(L.contDiff.add contDiff_const).contDiffOn, fun y hy j hj => ?_⟩
  interval_cases j
  · simpa [norm_iteratedFDeriv_zero] using hv y hy
  · simpa [norm_iteratedFDeriv_one] using hL
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [show fderiv ℝ (fun y => L y + c) = fun _ => L from
      funext fun z => (L.hasFDerivAt.add_const c).fderiv]
    rw [(hasFDerivAt_const (L : E →L[ℝ] F) y).fderiv, norm_zero]
    have := (norm_nonneg _).trans (hv y hy)
    positivity

/-- Bounds add under sums. -/
theorem add (hU : IsOpen U) (hf : IsScaledBound k B U f) (hg : IsScaledBound k B' U g) :
    IsScaledBound k (B + B') U fun y => f y + g y := by
  refine ⟨hf.contDiffOn.add hg.contDiffOn, fun y hy j hj => ?_⟩
  have hN : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [fun_iteratedFDeriv_add_apply ((hf.contDiffOn.contDiffAt (hU.mem_nhds hy)).of_le hN)
    ((hg.contDiffOn.contDiffAt (hU.mem_nhds hy)).of_le hN), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound y hy j hj) (hg.bound y hy j hj))

/-- Bounds add under finite sums. -/
theorem sum (hU : IsOpen U) {ι : Type*} (s : Finset ι) {b : ι → ℝ} {f : ι → E → F}
    (hf : ∀ i ∈ s, IsScaledBound k (b i) U (f i)) :
    IsScaledBound k (∑ i ∈ s, b i) U fun y => ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (k := k) (U := U) (0 : F)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add hU (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A linear map multiplies a bound by its norm. -/
theorem clm_comp (hU : IsOpen U) (hf : IsScaledBound k B U f) (L : F →L[ℝ] G) :
    IsScaledBound k (‖L‖ * B) U fun y => L (f y) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.contDiffOn, fun y hy j hj => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left (hf.contDiffOn.contDiffAt (hU.mem_nhds hy))
    (by exact_mod_cast le_top)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.bound y hy j hj) (norm_nonneg _)

/-- Bounds multiply under products, with a factor four. -/
theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : E → A} (hU : IsOpen U)
    (hf : IsScaledBound k B U f) (hg : IsScaledBound k B' U g) :
    IsScaledBound k (4 * B * B') U fun y => f y * g y := by
  refine ⟨hf.contDiffOn.mul hg.contDiffOn, fun y hy j hj => ?_⟩
  have hB := (norm_nonneg _).trans (hf.norm_le hy)
  have hB' := (norm_nonneg _).trans (hg.norm_le hy)
  rw [← iteratedFDerivWithin_of_isOpen j hU hy]
  refine (norm_iteratedFDerivWithin_mul_le hf.contDiffOn hg.contDiffOn hU.uniqueDiffOn hy
    (by exact_mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U y‖ *
        ‖iteratedFDerivWithin ℝ (j - i) g U y‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B * √k ^ i) * (B' * √k ^ (j - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [iteratedFDerivWithin_of_isOpen i hU hy, iteratedFDerivWithin_of_isOpen _ hU hy]
        gcongr
        · exact hf.bound y hy i (by omega)
        · exact hg.bound y hy (j - i) (by omega)
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (B * B' * √k ^ j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← pow_mul_pow_sub √k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
        ring
    _ ≤ 4 * (B * B' * √k ^ j) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Nat.cast_sum, Nat.sum_range_choose]
        interval_cases j <;> norm_num
    _ = 4 * B * B' * √k ^ j := by ring

/-- A scalar multiple has the multiplied bound. -/
theorem const_smul (hU : IsOpen U) (hf : IsScaledBound k B U f) (r : ℝ) :
    IsScaledBound k (|r| * B) U fun y => r • f y := by
  refine ⟨hf.contDiffOn.const_smul r, fun y hy j hj => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' ((hf.contDiffOn.contDiffAt (hU.mem_nhds hy)).of_le
    (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.bound y hy j hj) (abs_nonneg r)

/-- A linear function of the distance to a point, on the scale, is bounded on small balls. -/
theorem linear_sub {K R : ℝ} {p : E} (L : E →L[ℝ] F) (hL : ‖L‖ ≤ K) (hR : 1 ≤ R) (hk : 0 < k)
    (hU : ∀ y ∈ U, ‖y - p‖ ≤ R / √k) : IsScaledBound k (K * R) U fun y => √k • L (y - p) := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have hK : 0 ≤ K := (norm_nonneg _).trans hL
  have he : (fun y => √k • L (y - p)) = fun y => (√k • L) y + -(√k • L p) := by
    funext y; simp [sub_eq_add_neg]
  rw [he]
  refine affine _ _ (fun y hy => ?_) ?_
  · rw [← sub_eq_add_neg, smul_apply, ← smul_sub, ← map_sub, norm_smul,
      Real.norm_of_nonneg hs.le]
    refine (mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
      (mul_le_mul hL (hU y hy) (norm_nonneg _) hK)) hs.le).trans (le_of_eq ?_)
    field_simp
  · rw [norm_smul, Real.norm_of_nonneg hs.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hL.trans (le_mul_of_one_le_right hK hR)) hs.le

/-- A composite with a function whose derivatives are bounded by `C` on the values. -/
theorem comp (hU : IsOpen U) (hf : IsScaledBound k B U f) {φ : F → G} (hφ : ContDiff ℝ ∞ φ)
    {C : ℝ} (hC : ∀ y ∈ U, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i φ (f y)‖ ≤ C) :
    IsScaledBound k (2 * C * (max 1 B) ^ 2) U fun y => φ (f y) := by
  refine ⟨hφ.comp_contDiffOn hf.contDiffOn, fun y hy j hj => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y hy 0 (by norm_num))
  have h1 : 1 ≤ max 1 B := le_max_left _ _
  rw [← iteratedFDerivWithin_of_isOpen j hU hy]
  have h := norm_iteratedFDerivWithin_comp_le (g := φ) (f := f) (n := j) (t := univ)
    hφ.contDiffOn hf.contDiffOn (by exact_mod_cast le_top) uniqueDiffOn_univ hU.uniqueDiffOn
    (mapsTo_univ _ _) hy (C := C) (D := max 1 B * √k) (fun i hi => by
      rw [iteratedFDerivWithin_univ]; exact hC y hy i (hi.trans hj)) fun i h1i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hU hy, mul_pow]
      refine (hf.bound y hy i (hi.trans hj)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (le_max_right 1 B).trans (le_self_pow₀ h1 (by omega))
  refine h.trans ?_
  rw [mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hC0) (pow_le_pow_right₀ h1 hj) (by positivity)
    (by positivity)
  interval_cases j <;> norm_num

/-- The derivatives of the exponential are no larger than its value. -/
theorem norm_iteratedFDeriv_cexp_le (j : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ j Complex.exp z‖ ≤ ‖Complex.exp z‖ := by
  induction j generalizing z with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    have h : fderiv ℝ Complex.exp = ContinuousLinearMap.mul ℝ ℂ ∘ Complex.exp := by
      funext w
      refine (((Complex.hasDerivAt_exp w).hasFDerivAt).restrictScalars ℝ).fderiv.trans ?_
      ext v
      simp [mul_comm]
    rw [h]
    refine ((ContinuousLinearMap.mul ℝ ℂ).norm_iteratedFDeriv_comp_left
      (Complex.contDiff_exp (n := ∞)).contDiffAt (by exact_mod_cast le_top)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)).trans
      (ih z)

/-- The exponential of a function with non-positive real part. -/
theorem cexp (hU : IsOpen U) {f : E → ℂ} (hf : IsScaledBound k B U f)
    (hre : ∀ y ∈ U, (f y).re ≤ 0) :
    IsScaledBound k (2 * (max 1 B) ^ 2) U fun y => Complex.exp (f y) := by
  simpa using hf.comp hU Complex.contDiff_exp (C := 1) fun y hy i _ =>
    (norm_iteratedFDeriv_cexp_le i _).trans (by
      rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 (hre y hy))

/-- On a convex open set the values are Lipschitz. -/
theorem norm_sub_le (hU : IsOpen U) (hc : Convex ℝ U) (hf : IsScaledBound k B U f) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) : ‖f y - f x‖ ≤ B * √k * ‖y - x‖ :=
  hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf.contDiffOn.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    (fun _ hz => hf.norm_fderiv_le hz) hx hy

/-- On a convex open set the first derivative is Lipschitz. -/
theorem norm_fderiv_sub_le (hk : 0 ≤ k) (hU : IsOpen U) (hc : Convex ℝ U)
    (hf : IsScaledBound k B U f) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * k * ‖y - x‖ :=
  hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((hf.contDiffOn.contDiffAt (hU.mem_nhds hz)).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp))
    (fun _ hz => hf.norm_fderiv_fderiv_le hk hz) hx hy

end IsScaledBound

end ContactOpenBook
