/-
Means of functions with weights that are large near given sets.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weighted means

Let `c i` and `f i` be finitely many functions with bounded derivatives, such that `f i - f j` is
small where `c i` and `c j` are small. We take the mean of the functions `f i` with the weights
`(‖c i‖² + δ²)⁻¹`. It is close to `f i` near the zeros of `c i`, and its first derivative is bounded
independently of `δ`. Its second derivative is at most of order `δ⁻¹`.

## Main results

* `WeightedMean.hasFDerivAt_centerMass`: the derivative of a mean.
* `WeightedMean.exists_norm_fderiv_centerMass_le`: the bounds.
-/

open Finset Metric
open scoped Topology

namespace WeightedMean

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] {x : E}

/-- **The derivative of a weighted mean**, for weights with the logarithmic derivatives `l i`. -/
theorem hasFDerivAt_centerMass {t : Finset ι} {w : ι → E → ℝ} {l : ι → E →L[ℝ] ℝ} {f : ι → E → F}
    {f' : ι → E →L[ℝ] F} (hW : ∑ i ∈ t, w i x ≠ 0)
    (hw : ∀ i ∈ t, HasFDerivAt (w i) (w i x • l i) x) (hf : ∀ i ∈ t, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y => t.centerMass (fun i => w i y) fun i => f i y)
      (t.centerMass (fun i => w i x) fun i =>
        f' i + (l i).smulRight (f i x - t.centerMass (fun i => w i x) fun i => f i x)) x := by
  have h1 := HasFDerivAt.fun_sum hw
  have h2 := HasFDerivAt.fun_sum fun i hi => (hw i hi).fun_smul (hf i hi)
  refine (((hasDerivAt_inv hW).hasFDerivAt.comp x h1).fun_smul h2).congr_fderiv ?_
  ext v
  simp only [centerMass, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    _root_.sum_apply, ContinuousLinearMap.comp_apply, smul_add, smul_sub,
    sum_add_distrib, sum_sub_distrib, smul_smul, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, ← sum_smul]
  rw [add_assoc, sub_eq_add_neg, ← neg_smul]
  simp only [← mul_assoc, ← sum_mul]
  congr 4
  field_simp

/-- The mean of vectors with a common bound. -/
theorem norm_centerMass_sub_le {t : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ t, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ t, w i) {f : ι → F} {a : F} {M : ℝ} (h : ∀ i ∈ t, ‖f i - a‖ ≤ M) :
    ‖t.centerMass w f - a‖ ≤ M :=
  mem_closedBall_iff_norm.1 ((convex_closedBall a M).centerMass_mem hw hW fun i hi =>
    mem_closedBall_iff_norm.2 (h i hi))

/-- The derivative of a product. -/
theorem norm_fderiv_bilin_le {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (B : F →L[ℝ] A →L[ℝ] H)
    (hB : ∀ u v, ‖B u v‖ ≤ ‖u‖ * ‖v‖) {f : E → F} {g : E → A} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y => B (f y) (g y)) x ∧
      ‖fderiv ℝ (fun y => B (f y) (g y)) x‖ ≤
        ‖f x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ * ‖g x‖ := by
  have h := B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (norm_add_le _ _).trans ((add_le_add (hB _ _) (hB _ _)).trans ?_)
  have h1 := mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm v) (norm_nonneg (f x))
  have h2 := mul_le_mul_of_nonneg_right ((fderiv ℝ f x).le_opNorm v) (norm_nonneg (g x))
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- The logarithmic derivative of a weight that is large near the zeros of `c`. -/
theorem hasFDerivAt_inv_norm_sq_add {c : E → G} (hc : DifferentiableAt ℝ c x) {δ : ℝ} (hδ : 0 < δ) :
    HasFDerivAt (fun y => (‖c y‖ ^ 2 + δ ^ 2)⁻¹) ((‖c x‖ ^ 2 + δ ^ 2)⁻¹ •
      (-(2 * (‖c x‖ ^ 2 + δ ^ 2)⁻¹) • (innerSL ℝ (c x)).comp (fderiv ℝ c x))) x := by
  have h1 := (hc.hasFDerivAt.norm_sq).add_const (δ ^ 2)
  refine ((hasDerivAt_inv (by positivity)).hasFDerivAt.comp x h1).congr_fderiv ?_
  ext v
  simp
  field_simp

/-- The size of the logarithmic derivative. -/
theorem sqrt_mul_norm_logDeriv_le {c : E → G} {δ K : ℝ} (hδ : 0 < δ) (h : ‖fderiv ℝ c x‖ ≤ K) :
    √(‖c x‖ ^ 2 + δ ^ 2) * ‖-(2 * (‖c x‖ ^ 2 + δ ^ 2)⁻¹) •
      (innerSL ℝ (c x)).comp (fderiv ℝ c x)‖ ≤ 2 * K := by
  set q := ‖c x‖ ^ 2 + δ ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hcr : ‖c x‖ ≤ √q := Real.le_sqrt_of_sq_le (by rw [hq]; linarith [sq_nonneg δ])
  have h1 : ‖(innerSL ℝ (c x)).comp (fderiv ℝ c x)‖ ≤ √q * K := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_mul hcr h (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  calc √q * (2 * q⁻¹ * ‖(innerSL ℝ (c x)).comp (fderiv ℝ c x)‖)
      ≤ √q * (2 * q⁻¹ * (√q * K)) := by gcongr
    _ = 2 * K * (√q ^ 2 * q⁻¹) := by ring
    _ = 2 * K := by rw [Real.sq_sqrt hq0.le, mul_inv_cancel₀ hq0.ne', mul_one]

/-- The size of the derivative of the logarithmic derivative. -/
theorem mul_norm_fderiv_logDeriv_le {c : E → G} (hc : ContDiffAt ℝ 2 c x) {δ K : ℝ} (hδ : 0 < δ)
    (h1 : ‖fderiv ℝ c x‖ ≤ K) (h2 : ‖fderiv ℝ (fderiv ℝ c) x‖ ≤ K) {l : E → E →L[ℝ] ℝ}
    (hl : l = fun y => -(2 * (‖c y‖ ^ 2 + δ ^ 2)⁻¹) • (innerSL ℝ (c y)).comp (fderiv ℝ c y)) :
    DifferentiableAt ℝ l x ∧
      (‖c x‖ ^ 2 + δ ^ 2) * ‖fderiv ℝ l x‖ ≤ 2 * K * √(‖c x‖ ^ 2 + δ ^ 2) + 6 * K ^ 2 := by
  have hl1 : √(‖c x‖ ^ 2 + δ ^ 2) * ‖l x‖ ≤ 2 * K := by
    rw [hl]
    exact sqrt_mul_norm_logDeriv_le hδ h1
  set q := ‖c x‖ ^ 2 + δ ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hcr : ‖c x‖ ≤ √q := Real.le_sqrt_of_sq_le (by rw [hq]; linarith [sq_nonneg δ])
  have hK : 0 ≤ K := (norm_nonneg _).trans h1
  have hc1 : DifferentiableAt ℝ c x := hc.differentiableAt (by norm_num)
  have hc2 : DifferentiableAt ℝ (fderiv ℝ c) x :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- the two factors
  obtain ⟨hb1, hb2⟩ := norm_fderiv_bilin_le ((ContinuousLinearMap.compL ℝ E G ℝ).comp (innerSL ℝ))
    (fun u v => (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq
      (congrArg (· * ‖v‖) (innerSL_apply_norm ℝ u))) hc1 hc2
  have hlx : l x = -(2 * q⁻¹) • (innerSL ℝ (c x)).comp (fderiv ℝ c x) := by rw [hl]
  have hbx : ‖(innerSL ℝ (c x)).comp (fderiv ℝ c x)‖ ≤ √q * K := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_mul hcr h1 (norm_nonneg _) (Real.sqrt_nonneg _)
  have hw := (hasFDerivAt_inv_norm_sq_add hc1 hδ).const_mul (-2)
  obtain ⟨hd, hd1⟩ := norm_fderiv_bilin_le (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun u v => (norm_smul u v).le) hw.differentiableAt hb1
  rw [hw.fderiv] at hd1
  have hl' : l = fun y => ContinuousLinearMap.lsmul ℝ ℝ (-2 * (‖c y‖ ^ 2 + δ ^ 2)⁻¹)
      (((ContinuousLinearMap.compL ℝ E G ℝ).comp (innerSL ℝ)) (c y) (fderiv ℝ c y)) := by
    rw [hl]
    funext y
    rw [← neg_mul]
    rfl
  rw [← hl'] at hd hd1
  refine ⟨hd, ?_⟩
  have h3 : ‖fderiv ℝ (fun y => ((ContinuousLinearMap.compL ℝ E G ℝ).comp (innerSL ℝ)) (c y)
      (fderiv ℝ c y)) x‖ ≤ √q * K + K * K :=
    hb2.trans (add_le_add (mul_le_mul hcr h2 (norm_nonneg _) (Real.sqrt_nonneg _))
      (mul_le_mul h1 h1 (norm_nonneg _) hK))
  have h4 : ‖(-2 : ℝ) • q⁻¹ • l x‖ = 2 * q⁻¹ * ‖l x‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq0.le), norm_neg, Real.norm_two,
      mul_assoc]
  have h5 : ‖-2 * q⁻¹‖ = 2 * q⁻¹ := by
    rw [neg_mul, norm_neg, Real.norm_of_nonneg (by positivity)]
  rw [← hlx, h4, h5] at hd1
  calc q * ‖fderiv ℝ l x‖ ≤ q * (2 * q⁻¹ * (√q * K + K * K) + 2 * q⁻¹ * ‖l x‖ * (√q * K)) := by
        refine mul_le_mul_of_nonneg_left (hd1.trans ?_) hq0.le
        gcongr
        exact hbx
    _ = q * q⁻¹ * (2 * (√q * K + K * K) + 2 * K * (√q * ‖l x‖)) := by ring
    _ ≤ _ := by
        rw [mul_inv_cancel₀ hq0.ne', one_mul]
        linarith [mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ 2 * K)]

variable [Fintype ι]

/-- The derivative of a function that is comparable with the distance to the zeros of `c i`. -/
theorem norm_fderiv_inv_sqrt_sum_le {c : ι → E → G} {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x ∧ ‖fderiv ℝ (c i) x‖ ≤ K) :
    ‖fderiv ℝ (fun y => (√(∑ i, (‖c i y‖ ^ 2 + δ ^ 2)⁻¹))⁻¹) x‖ ≤ K := by
  obtain h0 | h0 := isEmpty_or_nonempty ι
  · simpa
  have hw (i : ι) : 0 < (‖c i x‖ ^ 2 + δ ^ 2)⁻¹ := inv_pos.2 (by positivity)
  have h1 := HasFDerivAt.fun_sum fun i (_ : i ∈ univ) => hasFDerivAt_inv_norm_sq_add (hc i).1 hδ
  set W := ∑ i, (‖c i x‖ ^ 2 + δ ^ 2)⁻¹ with hWd
  have hW : 0 < W := sum_pos (fun i _ => hw i) univ_nonempty
  have hW0 : 0 < √W := Real.sqrt_pos.2 hW
  have h2 : HasFDerivAt (fun y => (√(∑ i, (‖c i y‖ ^ 2 + δ ^ 2)⁻¹))⁻¹) _ x :=
    (hasDerivAt_inv hW0.ne').comp_hasFDerivAt x (h1.sqrt hW.ne')
  have h3 (i : ι) : ‖-(2 * (‖c i x‖ ^ 2 + δ ^ 2)⁻¹) •
      (innerSL ℝ (c i x)).comp (fderiv ℝ (c i) x)‖ ≤ 2 * K * √W := by
    have h4 : 1 ≤ √W * √(‖c i x‖ ^ 2 + δ ^ 2) := by
      rw [← Real.sqrt_mul hW.le, Real.one_le_sqrt, ← inv_le_iff_one_le_mul₀ (by positivity)]
      exact single_le_sum (f := fun i => (‖c i x‖ ^ 2 + δ ^ 2)⁻¹) (fun i _ => (hw i).le)
        (mem_univ i)
    refine (le_mul_of_one_le_left (norm_nonneg _) h4).trans ?_
    rw [mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (sqrt_mul_norm_logDeriv_le hδ (hc i).2) hW0.le
  rw [h2.fderiv, norm_smul, norm_smul, norm_neg, norm_inv, norm_pow, ← hWd,
    Real.norm_of_nonneg hW0.le, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (√W ^ 2)⁻¹ * (1 / (2 * √W) * ∑ i, (‖c i x‖ ^ 2 + δ ^ 2)⁻¹ * (2 * K * √W)) := by
        gcongr
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw i).le]
        exact mul_le_mul_of_nonneg_left (h3 i) (hw i).le
    _ = K := by
        rw [← sum_mul, ← hWd, Real.sq_sqrt hW.le]
        field_simp

/-- The mean of vectors that are small where their weights are large. -/
theorem norm_centerMass_le_mul_inv_sqrt {r : ι → ℝ} (hr : ∀ i, 0 < r i) {f : ι → F} {K : ℝ}
    (h : ∀ i, ‖f i‖ ≤ K * r i) : ‖univ.centerMass (fun i => (r i ^ 2)⁻¹) f‖ ≤
      K * Fintype.card ι * (√(∑ i, (r i ^ 2)⁻¹))⁻¹ := by
  obtain h0 | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty ι
  · simp [centerMass]
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h i₀)) (hr i₀)
  have hw (i : ι) : 0 < (r i ^ 2)⁻¹ := inv_pos.2 (pow_pos (hr i) 2)
  have hW : 0 < ∑ i, (r i ^ 2)⁻¹ := sum_pos (fun i _ => hw i) ⟨i₀, mem_univ _⟩
  set W := ∑ i, (r i ^ 2)⁻¹
  have h1 (i : ι) : ‖(r i ^ 2)⁻¹ • f i‖ ≤ K * √W := by
    have h2 : (r i)⁻¹ ≤ √W := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [inv_pow]
      exact single_le_sum (f := fun i => (r i ^ 2)⁻¹) (fun i _ => (hw i).le) (mem_univ i)
    rw [norm_smul, Real.norm_of_nonneg (hw i).le]
    calc (r i ^ 2)⁻¹ * ‖f i‖ ≤ (r i ^ 2)⁻¹ * (K * r i) := mul_le_mul_of_nonneg_left (h i) (hw i).le
      _ = K * (r i)⁻¹ := by
        have := (hr i).ne'
        field_simp
      _ ≤ K * √W := mul_le_mul_of_nonneg_left h2 hK
  change ‖W⁻¹ • ∑ i, (r i ^ 2)⁻¹ • f i‖ ≤ _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hW.le, inv_mul_le_iff₀ hW]
  refine (norm_sum_le_of_le _ fun i _ => h1 i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have h2 := Real.sqrt_ne_zero'.2 hW
  have h3 := Real.sq_sqrt hW.le
  field_simp
  rw [h3]

/-- The distance of the mean from one of the vectors, if their distances are bounded by the numbers
`r i`, and the weights are their inverse squares. -/
theorem norm_centerMass_sub_le_mul [Nonempty ι] {r : ι → ℝ} (hr : ∀ i, 0 < r i) {f : ι → F} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ i j, ‖f i - f j‖ ≤ K * (r i + r j)) (i : ι) :
    ‖univ.centerMass (fun i => (r i ^ 2)⁻¹) f - f i‖ ≤ K * (1 + Fintype.card ι) * r i := by
  have hw (i : ι) : 0 < (r i ^ 2)⁻¹ := inv_pos.2 (pow_pos (hr i) 2)
  have hW : 0 < ∑ i, (r i ^ 2)⁻¹ := sum_pos (fun i _ => hw i) univ_nonempty
  set W := ∑ i, (r i ^ 2)⁻¹ with hWd
  have h1 (j : ι) : (r j)⁻¹ ≤ r i * W := by
    have h2 (k : ι) : (r k ^ 2)⁻¹ ≤ W :=
      single_le_sum (f := fun i => (r i ^ 2)⁻¹) (fun i _ => (hw i).le) (mem_univ k)
    have h3 (k : ι) : (r k)⁻¹ = r k * (r k ^ 2)⁻¹ := by
      have := (hr k).ne'
      field_simp
    obtain h4 | h4 := le_total (r i) (r j)
    · exact (inv_anti₀ (hr i) h4).trans ((h3 i).trans_le
        (mul_le_mul_of_nonneg_left (h2 i) (hr i).le))
    · rw [h3]
      exact mul_le_mul h4 (h2 j) (hw j).le (hr i).le
  have h2 : univ.centerMass (fun i => (r i ^ 2)⁻¹) f - f i =
      W⁻¹ • ∑ j, (r j ^ 2)⁻¹ • (f j - f i) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul]
    rw [← hWd, inv_smul_smul₀ hW.ne']
    rfl
  rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg hW.le, inv_mul_le_iff₀ hW]
  calc ‖∑ j, (r j ^ 2)⁻¹ • (f j - f i)‖ ≤ ∑ j, ((r j ^ 2)⁻¹ * (K * r i) + K * (r i * W)) := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw j).le]
        refine (mul_le_mul_of_nonneg_left (h j i) (hw j).le).trans ?_
        have h3 : (r j ^ 2)⁻¹ * (K * r j) = K * (r j)⁻¹ := by
          have := (hr j).ne'
          field_simp
        linarith [mul_le_mul_of_nonneg_left (h1 j) hK]
    _ = W * (K * (1 + Fintype.card ι) * r i) := by
        rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **The derivatives of a mean** of the functions `f i`, with weights that are large near the zeros
of the functions `c i`. -/
theorem exists_norm_fderiv_centerMass_le (ι E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [Fintype ι] [Nonempty ι] {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ι → E → G}
      {f : ι → E → F} {s : E → F} {x : E} {δ : ℝ}, 0 < δ → δ ≤ 1 →
        (∀ i, ContDiffAt ℝ 2 (c i) x ∧ ‖fderiv ℝ (c i) x‖ ≤ K ∧
          ‖fderiv ℝ (fderiv ℝ (c i)) x‖ ≤ K) →
        (∀ i, ContDiffAt ℝ 2 (f i) x ∧ ‖fderiv ℝ (f i) x‖ ≤ K ∧
          ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ K) →
        (∀ i j, ‖f i x - f j x‖ ≤ K * (‖c i x‖ + ‖c j x‖)) →
          s = (fun y => univ.centerMass (fun i => (‖c i y‖ ^ 2 + δ ^ 2)⁻¹) fun i => f i y) →
            (∀ i, ‖s x - f i x‖ ≤ C * √(‖c i x‖ ^ 2 + δ ^ 2)) ∧ ‖fderiv ℝ s x‖ ≤ C ∧
              ‖fderiv ℝ (fderiv ℝ s) x‖ ≤ C * δ⁻¹ := by
  set A := K * (1 + Fintype.card ι) with hA
  set A' := K + 2 * K * A with hA'
  have hA0 : 0 ≤ A := by positivity
  have hA'0 : 0 ≤ A' := by positivity
  refine ⟨A + A' + (A' + (2 * K * (K + A') + 6 * K ^ 2 * A + 4 * K * A')), by positivity,
    fun {c f s x δ} hδ hδ1 hc hf hcf hs => ?_⟩
  let w (i : ι) (y : E) : ℝ := (‖c i y‖ ^ 2 + δ ^ 2)⁻¹
  let l (i : ι) (y : E) : E →L[ℝ] ℝ := -(2 * (‖c i y‖ ^ 2 + δ ^ 2)⁻¹) •
    (innerSL ℝ (c i y)).comp (fderiv ℝ (c i) y)
  let r (i : ι) : ℝ := √(‖c i x‖ ^ 2 + δ ^ 2)
  have hr (i : ι) : 0 < r i := Real.sqrt_pos.2 (by positivity)
  have hr2 (i : ι) : r i ^ 2 = ‖c i x‖ ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have hcr (i : ι) : ‖c i x‖ ≤ r i := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg δ])
  have hδr (i : ι) : δ ≤ r i := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖c i x‖])
  have hw (i : ι) (y : E) : 0 < w i y := inv_pos.2 (by positivity)
  have hW (y : E) : 0 < ∑ i, w i y := sum_pos (fun i _ => hw i y) univ_nonempty
  have hl (i : ι) : r i * ‖l i x‖ ≤ 2 * K := sqrt_mul_norm_logDeriv_le hδ (hc i).2.1
  have hl' (i : ι) := mul_norm_fderiv_logDeriv_le (hc i).1 hδ (hc i).2.1 (hc i).2.2 (l := l i) rfl
  -- the distances from the mean
  have h1 (i : ι) : ‖s x - f i x‖ ≤ A * r i := by
    have h2 := norm_centerMass_sub_le_mul hr hK (f := fun i => f i x) (fun i j => (hcf i j).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hcr i) (hcr j)) hK)) i
    simpa only [hr2, hs] using h2
  have hl1 (i : ι) {t : ℝ} (ht : 0 ≤ t) : ‖l i x‖ * (t * r i) ≤ 2 * K * t := by
    calc ‖l i x‖ * (t * r i) = r i * ‖l i x‖ * t := by ring
      _ ≤ 2 * K * t := mul_le_mul_of_nonneg_right (hl i) ht
  -- the first derivative
  let g (i : ι) (y : E) : E →L[ℝ] F := fderiv ℝ (f i) y + (l i y).smulRight (f i y - s y)
  have hd : ∀ᶠ y in 𝓝 x, HasFDerivAt s (univ.centerMass (fun i => w i y) fun i => g i y) y := by
    have h2 : ∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ 2 (c i) y ∧ ContDiffAt ℝ 2 (f i) y :=
      Filter.eventually_all.2 fun i => ((hc i).1.eventually (by simp)).and
        ((hf i).1.eventually (by simp))
    filter_upwards [h2] with y hy
    have h3 := hasFDerivAt_centerMass (t := univ) (x := y) (w := w) (l := fun i => l i y) (f := f)
      (hW y).ne'
      (fun i _ => hasFDerivAt_inv_norm_sq_add ((hy i).1.differentiableAt (by norm_num)) hδ)
      fun i _ => ((hy i).2.differentiableAt (by norm_num)).hasFDerivAt
    simp only [g, hs]
    exact h3
  have hs1 : fderiv ℝ s x = univ.centerMass (fun i => w i x) fun i => g i x :=
    hd.self_of_nhds.fderiv
  have hg (i : ι) : ‖g i x‖ ≤ A' := by
    refine (norm_add_le _ _).trans (add_le_add (hf i).2.1 ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (h1 i) (norm_nonneg _)).trans (hl1 i hA0)
  have hs2 : ‖fderiv ℝ s x‖ ≤ A' := by
    have h2 := norm_centerMass_sub_le (t := univ) (fun i _ => (hw i x).le) (hW x)
      (f := fun i => g i x) (a := 0) (M := A') fun i _ => by simpa using hg i
    rwa [sub_zero, ← hs1] at h2
  -- the second derivative
  have hδ' : 1 ≤ δ⁻¹ := one_le_inv_iff₀.2 ⟨hδ, hδ1⟩
  have hrδ (i : ι) : (r i)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hδr i)
  have hsx : DifferentiableAt ℝ s x := hd.self_of_nhds.differentiableAt
  have hl2 (i : ι) : ‖l i x‖ ≤ 2 * K * δ⁻¹ := by
    have h2 : ‖l i x‖ ≤ 2 * K * (r i)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀' (hr i)]
      exact hl i
    exact h2.trans (mul_le_mul_of_nonneg_left (hrδ i) (by positivity))
  have hl3 (i : ι) : ‖fderiv ℝ (l i) x‖ * (A * r i) ≤ A * (2 * K + 6 * K ^ 2 * δ⁻¹) := by
    have h2 : r i * ‖fderiv ℝ (l i) x‖ ≤ 2 * K + 6 * K ^ 2 * (r i)⁻¹ := by
      have h3 := mul_le_mul_of_nonneg_left (hl' i).2 (inv_nonneg.2 (hr i).le)
      rw [← hr2] at h3
      have h4 := (hr i).ne'
      calc r i * ‖fderiv ℝ (l i) x‖ = (r i)⁻¹ * (r i ^ 2 * ‖fderiv ℝ (l i) x‖) := by field_simp
        _ ≤ _ := h3
        _ = 2 * K + 6 * K ^ 2 * (r i)⁻¹ := by
          rw [Real.sqrt_sq (hr i).le]
          field_simp
    calc ‖fderiv ℝ (l i) x‖ * (A * r i) = A * (r i * ‖fderiv ℝ (l i) x‖) := by ring
      _ ≤ A * (2 * K + 6 * K ^ 2 * δ⁻¹) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hA0
        gcongr
        exact hδr i
  have hg2 (i : ι) : DifferentiableAt ℝ (g i) x ∧ ‖fderiv ℝ (g i) x‖ ≤
      K + (2 * K * δ⁻¹ * (K + A') + A * (2 * K + 6 * K ^ 2 * δ⁻¹)) := by
    have hfi : DifferentiableAt ℝ (f i) x := (hf i).1.differentiableAt (by norm_num)
    have hfi2 : DifferentiableAt ℝ (fderiv ℝ (f i)) x :=
      ((hf i).1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    obtain ⟨h2, h3⟩ := norm_fderiv_bilin_le (ContinuousLinearMap.smulRightL ℝ E F)
      (fun u v => (ContinuousLinearMap.norm_smulRight_apply u v).le) (hl' i).1 (hfi.fun_sub hsx)
    refine ⟨hfi2.fun_add h2, ?_⟩
    have h4 : fderiv ℝ (g i) x = _ := fderiv_fun_add hfi2 h2
    rw [h4]
    refine (norm_add_le _ _).trans (add_le_add (hf i).2.2 (h3.trans (add_le_add ?_ ?_)))
    · rw [fderiv_fun_sub hfi hsx]
      exact mul_le_mul (hl2 i) ((norm_sub_le _ _).trans (add_le_add (hf i).2.1 hs2))
        (norm_nonneg _) (by positivity)
    · rw [norm_sub_rev]
      exact (mul_le_mul_of_nonneg_left (h1 i) (norm_nonneg _)).trans (hl3 i)
  have h2 := hasFDerivAt_centerMass (t := univ) (w := w) (l := fun i => l i x) (f := g) (hW x).ne'
    (fun i _ => hasFDerivAt_inv_norm_sq_add ((hc i).1.differentiableAt (by norm_num)) hδ)
    fun i _ => (hg2 i).1.hasFDerivAt
  have h3 : fderiv ℝ (fderiv ℝ s) x = _ :=
    (h2.congr_of_eventuallyEq (hd.mono fun y hy => hy.fderiv)).fderiv
  rw [← hs1] at h3
  set X := 2 * K * (K + A') + 6 * K ^ 2 * A + 4 * K * A' with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨fun i => (h1 i).trans (mul_le_mul_of_nonneg_right (by linarith) (hr i).le),
    hs2.trans (by linarith), ?_⟩
  · rw [h3]
    have h4 := norm_centerMass_sub_le (t := univ) (fun i _ => (hw i x).le) (hW x) (a := 0)
      (f := fun i => fderiv ℝ (g i) x + (l i x).smulRight (g i x - fderiv ℝ s x))
      (M := K + (2 * K * δ⁻¹ * (K + A') + A * (2 * K + 6 * K ^ 2 * δ⁻¹)) +
        2 * K * δ⁻¹ * (A' + A')) fun i _ => by
        rw [sub_zero]
        refine (norm_add_le (fderiv ℝ (g i) x) _).trans (add_le_add (hg2 i).2 ?_)
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hl2 i) ((norm_sub_le _ _).trans (add_le_add (hg i) hs2)) (norm_nonneg _)
          (by positivity)
    rw [sub_zero] at h4
    refine h4.trans ?_
    calc _ = A' + X * δ⁻¹ := by rw [hX, hA']; ring
      _ ≤ A' * δ⁻¹ + X * δ⁻¹ := add_le_add_left (le_mul_of_one_le_right hA'0 hδ') _
      _ ≤ (A + A' + (A' + X)) * δ⁻¹ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end WeightedMean
