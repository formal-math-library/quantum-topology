/-
More noise increases affinities by a power.
-/
import Canon.Lemmas.FerromagneticPoint.Affinity
import Mathlib.Analysis.MeanInequalities

/-!
# More noise increases affinities by a power

The affinity of two classes of errors increases when the bonds of a network become more noisy.  If
the noise of every bond grows by a definite amount, then the affinity `a` before is not only a lower
bound for the affinity after: the latter is at least `a ^ k`, where `k < 1` depends on the two
levels of the noise only, and not on the network or on the classes.

The reason is an inequality for one pair of errors, before and after the further noise, which
passes to products by Minkowski's inequality.

## Main definitions

* `ComparisonTheorems.RandomBond.IsRootSmoothing`: the inequality for one pair.

## Main results

* `ComparisonTheorems.RandomBond.isRootSmoothing_of_le`: it holds when no two values of `X` are told apart
  by `Y` for certain.
* `ComparisonTheorems.RandomBond.IsRootSmoothing.pi`: it passes to products.
* `ComparisonTheorems.RandomBond.affinity_rpow_le`: the affinity before and after further noise.
* `ComparisonTheorems.RandomBond.exists_affinity_rpow_le`: the same for the bonds of a network, with an
  exponent that does not depend on the network.
-/

open Finset

namespace ComparisonTheorems.RandomBond

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Interpolation** between the mean and the quadratic mean: the exponent `1 / (1 - θ / 2)` lies
between `1` and `2`. -/
theorem rpow_sum_mul_rpow_le {ι : Type*} {s : Finset ι} {μ h : ι → ℝ} (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (hh : ∀ i ∈ s, 0 ≤ h i) {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    (∑ i ∈ s, μ i * h i ^ (1 - θ / 2)⁻¹) ^ (1 - θ / 2) ≤
      (1 - θ) * ∑ i ∈ s, μ i * h i + θ * √(∑ i ∈ s, μ i * h i ^ 2) := by
  set k := 1 - θ / 2 with hk
  have hk₀ : 0 < k := by linarith
  set m := ∑ i ∈ s, μ i * h i with hm
  set M := √(∑ i ∈ s, μ i * h i ^ 2) with hM
  have hm₀ : 0 ≤ m := sum_nonneg fun i hi => mul_nonneg (hμ i hi) (hh i hi)
  have hM₀ : 0 ≤ M := Real.sqrt_nonneg _
  have hM₂ : M ^ 2 = ∑ i ∈ s, μ i * h i ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun i hi => mul_nonneg (hμ i hi) (sq_nonneg _))
  -- the case in which `h` vanishes
  have h₂ : (∀ i ∈ s, μ i * h i = 0) → (∑ i ∈ s, μ i * h i ^ k⁻¹) ^ k ≤ (1 - θ) * m + θ * M := by
    intro h₂
    rw [sum_eq_zero fun i hi => ?_, Real.zero_rpow hk₀.ne']
    · exact add_nonneg (mul_nonneg (by linarith) hm₀) (mul_nonneg h₀ hM₀)
    · rcases mul_eq_zero.1 (h₂ i hi) with h₃ | h₃
      · rw [h₃, zero_mul]
      · rw [h₃, Real.zero_rpow (inv_ne_zero hk₀.ne'), mul_zero]
  rcases hm₀.eq_or_lt with hm₁ | hm₁
  · exact h₂ ((sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hμ i hi) (hh i hi)).1 hm₁.symm)
  rcases hM₀.eq_or_lt with hM₁ | hM₁
  · rw [← hM₁, zero_pow two_ne_zero] at hM₂
    refine h₂ fun i hi => ?_
    have := (sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hμ i hi) (sq_nonneg _)).1 hM₂.symm
      i hi
    simpa using this
  have ha : 0 ≤ (1 - θ) / k := div_nonneg (by linarith) hk₀.le
  have hb : 0 ≤ θ / 2 / k := div_nonneg (by linarith) hk₀.le
  have hab : (1 - θ) / k + θ / 2 / k = 1 := by rw [← add_div, div_eq_one_iff_eq hk₀.ne', hk]; ring
  have h₃ : ∀ i ∈ s, h i ^ k⁻¹ ≤ m ^ ((1 - θ) / k) * (M ^ 2) ^ (θ / 2 / k) *
      ((1 - θ) / k * (h i / m) + θ / 2 / k * (h i ^ 2 / M ^ 2)) := fun i hi => by
    have h₄ := Real.geom_mean_le_arith_mean2_weighted ha hb (div_nonneg (hh i hi) hm₀)
      (div_nonneg (sq_nonneg (h i)) (sq_nonneg M)) hab
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₄ (by positivity))
    rw [Real.div_rpow (hh i hi) hm₀, Real.div_rpow (sq_nonneg _) (sq_nonneg _)]
    have h₅ : k⁻¹ = (1 - θ) / k + 2 * (θ / 2 / k) := by
      field_simp
      ring
    rw [h₅, Real.rpow_add_of_nonneg (hh i hi) ha (by linarith), Real.rpow_mul (hh i hi),
      Real.rpow_two]
    have := Real.rpow_pos_of_pos hm₁ ((1 - θ) / k)
    have := Real.rpow_pos_of_pos (pow_pos hM₁ 2) (θ / 2 / k)
    field_simp
  have h₄ : ∑ i ∈ s, μ i * h i ^ k⁻¹ ≤ m ^ ((1 - θ) / k) * (M ^ 2) ^ (θ / 2 / k) := by
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h₃ i hi) (hμ i hi)).trans_eq ?_
    have h₅ : ∀ i, μ i * (m ^ ((1 - θ) / k) * (M ^ 2) ^ (θ / 2 / k) *
        ((1 - θ) / k * (h i / m) + θ / 2 / k * (h i ^ 2 / M ^ 2))) =
        m ^ ((1 - θ) / k) * (M ^ 2) ^ (θ / 2 / k) *
        ((1 - θ) / k * (μ i * h i / m) + θ / 2 / k * (μ i * h i ^ 2 / M ^ 2)) := fun i => by ring
    simp only [h₅, ← mul_sum, sum_add_distrib, ← sum_div]
    rw [← hm, ← hM₂, div_self hm₁.ne', div_self (pow_pos hM₁ 2).ne', mul_one, mul_one, hab, mul_one]
  refine (Real.rpow_le_rpow (sum_nonneg fun i hi => mul_nonneg (hμ i hi)
    (Real.rpow_nonneg (hh i hi) _)) h₄ hk₀.le).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm₀, ← Real.rpow_mul
    (sq_nonneg M), div_mul_cancel₀ _ hk₀.ne', div_mul_cancel₀ _ hk₀.ne', ← Real.rpow_two,
    ← Real.rpow_mul hM₀, mul_div_cancel₀ _ two_ne_zero]
  exact Real.geom_mean_le_arith_mean2_weighted (by linarith) h₀ hm₀ hM₀ (by ring)

/-- The joint law `w` of a pair `(X, Y)` is **smoothing for roots** with the exponent `k`: for every
function `h` that is not negative, the mean over `Y` of the conditional quadratic mean of `h (X)` is
at least the mean of `h (X)` with the exponent `1 / k`. -/
def IsRootSmoothing (k : ℝ) (w : α → β → ℝ) : Prop :=
  ∀ h : α → ℝ, (∀ a, 0 ≤ h a) → (∑ a, (∑ b, w a b) * h a ^ k⁻¹) ^ k ≤
    ∑ b, √((∑ a, w a b) * ∑ a, w a b * h a ^ 2)

/-- The variance as a mean over two copies. -/
theorem sum_sum_mul_mul_sub_sq (x h : α → ℝ) : ∑ a, ∑ a', x a * x a' * (h a - h a') ^ 2 =
    2 * ((∑ a, x a) * ∑ a, x a * h a ^ 2 - (∑ a, x a * h a) ^ 2) := by
  have h₁ : ∀ a a', x a * x a' * (h a - h a') ^ 2 = x a * h a ^ 2 * x a' + x a * (x a' * h a' ^ 2) -
      2 * (x a * h a * (x a' * h a')) := fun a a' => by ring
  simp only [h₁, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

/-- **One pair.** If two independent copies of the pair have the same value of `Y` with a
probability that is bounded below, for any two values of `X`, then the pair is smoothing for roots
with an exponent below `1`. -/
theorem isRootSmoothing_of_le {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) (h1 : ∑ a, ∑ b, w a b = 1)
    {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (hθ : ∀ a a', 2 * θ * ((∑ b, w a b) * ∑ b, w a' b) ≤ ∑ b, w a b * w a' b) :
    IsRootSmoothing (1 - θ / 2) w := by
  intro h hh
  have hμ : ∀ a, 0 ≤ ∑ b, w a b := fun a => sum_nonneg fun b _ => hw a b
  refine (rpow_sum_mul_rpow_le (fun a _ => hμ a) (fun a _ => hh a) h₀ h₁).trans ?_
  set S := ∑ a, (∑ b, w a b) * h a ^ 2 with hS
  set m := ∑ a, (∑ b, w a b) * h a with hm
  have hm₀ : 0 ≤ m := sum_nonneg fun a _ => mul_nonneg (hμ a) (hh a)
  have hS₀ : 0 ≤ S := sum_nonneg fun a _ => mul_nonneg (hμ a) (sq_nonneg _)
  have hM := Real.sq_sqrt hS₀
  have hM₀ := Real.sqrt_nonneg S
  set M := √S
  have hT : ∀ b, 0 ≤ ∑ a, w a b * h a ^ 2 := fun b =>
    sum_nonneg fun a _ => mul_nonneg (hw a b) (sq_nonneg _)
  have hν₀ : ∀ b, 0 ≤ ∑ a, w a b := fun b => sum_nonneg fun a _ => hw a b
  have hν : ∀ b, ∑ a, w a b ≤ 1 := fun b => h1 ▸ sum_le_sum fun a _ =>
    single_le_sum (fun b _ => hw a b) (mem_univ b)
  have hT' : ∀ b, ∑ a, w a b * h a ^ 2 ≤ S := fun b => sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (single_le_sum (fun b _ => hw a b) (mem_univ b)) (sq_nonneg _)
  -- what is gained for one value of `Y`
  have h₂ : ∀ b, ∑ a, ∑ a', w a b * w a' b * (h a - h a') ^ 2 ≤
      4 * M * (√((∑ a, w a b) * ∑ a, w a b * h a ^ 2) - ∑ a, w a b * h a) := fun b => by
    have h₃ : 0 ≤ ∑ a, ∑ a', w a b * w a' b * (h a - h a') ^ 2 := sum_nonneg fun a _ =>
      sum_nonneg fun a' _ => mul_nonneg (mul_nonneg (hw a b) (hw a' b)) (sq_nonneg _)
    rw [sum_sum_mul_mul_sub_sq (fun a => w a b) h] at h₃ ⊢
    have h₄ := Real.sq_sqrt (mul_nonneg (hν₀ b) (hT b))
    have h₅ := Real.sqrt_le_sqrt ((mul_le_of_le_one_left (hT b) (hν b)).trans (hT' b))
    have h₆ : ∑ a, w a b * h a ≤ √((∑ a, w a b) * ∑ a, w a b * h a ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    nlinarith
  -- the mean of the gains
  have h₃ := sum_sum_mul_mul_sub_sq (fun a => ∑ b, w a b) h
  rw [h1, one_mul, ← hm, ← hS, ← hM] at h₃
  have h₄ : m ≤ M := by
    refine abs_le_of_sq_le_sq' ?_ hM₀ |>.2
    have : 0 ≤ ∑ a, ∑ a', (∑ b, w a b) * (∑ b, w a' b) * (h a - h a') ^ 2 := sum_nonneg fun a _ =>
      sum_nonneg fun a' _ => mul_nonneg (mul_nonneg (hμ a) (hμ a')) (sq_nonneg _)
    linarith
  have h₅ : 2 * θ * (2 * (M ^ 2 - m ^ 2)) ≤
      4 * M * (∑ b, √((∑ a, w a b) * ∑ a, w a b * h a ^ 2) - m) := by
    have h₆ : m = ∑ b, ∑ a, w a b * h a := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_mul _ _ _
    rw [← h₃, h₆, ← sum_sub_distrib, mul_sum, mul_sum]
    refine le_trans ?_ (sum_le_sum fun b _ => h₂ b)
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum, sum_comm]
    refine sum_le_sum fun a' _ => ?_
    rw [← sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hθ a a') (sq_nonneg _)
  rcases hM₀.eq_or_lt with h₆ | h₆
  · have h₇ : m = 0 := le_antisymm (h₄.trans_eq h₆.symm) hm₀
    rw [← h₆, h₇]
    simpa using sum_nonneg fun b _ => Real.sqrt_nonneg _
  · have : 4 * M * (θ * (M - m)) ≤
        4 * M * (∑ b, √((∑ a, w a b) * ∑ a, w a b * h a ^ 2) - m) := by
      refine le_trans ?_ h₅
      nlinarith [mul_nonneg h₀ (mul_nonneg hm₀ (sub_nonneg.2 h₄))]
    have := le_of_mul_le_mul_left this (by linarith)
    linarith

/-- **Minkowski's inequality** with weights, for a finite sum of functions. -/
theorem rpow_sum_mul_sum_rpow_le {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → ℝ} {f : κ → ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hf : ∀ j i, 0 ≤ f j i) {k : ℝ} (h₀ : 0 < k) (h₁ : k ≤ 1) :
    (∑ i, c i * (∑ j, f j i) ^ k⁻¹) ^ k ≤ ∑ j, (∑ i, c i * f j i ^ k⁻¹) ^ k := by
  have h₂ : ∀ i {x : ℝ}, 0 ≤ x → c i * x ^ k⁻¹ = (c i ^ k * x) ^ k⁻¹ := fun i x hx => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc i) k) hx, ← Real.rpow_mul (hc i),
      mul_inv_cancel₀ h₀.ne', Real.rpow_one]
  have h₃ := le_sum_of_subadditive_on_pred (fun f : ι → ℝ => (∑ i, c i * f i ^ k⁻¹) ^ k)
    (fun f => ∀ i, 0 ≤ f i) (by simp [h₀.ne']) (fun f g hf hg => ?_)
    (fun f g hf hg i => add_nonneg (hf i) (hg i)) f (s := univ) fun j _ => hf j
  · simpa only [Finset.sum_apply] using h₃
  · simp only [Pi.add_apply, h₂ _ (hf _), h₂ _ (hg _), h₂ _ (add_nonneg (hf _) (hg _)), mul_add]
    simpa only [one_div, inv_inv] using Real.Lp_add_le_of_nonneg univ ((one_le_inv₀ h₀).2 h₁)
      (fun i _ => mul_nonneg (Real.rpow_nonneg (hc i) k) (hf i))
      fun i _ => mul_nonneg (Real.rpow_nonneg (hc i) k) (hg i)

/-- Smoothing for roots passes to pairs of pairs. -/
theorem IsRootSmoothing.prod {α' β' : Type*} [Fintype α'] [Fintype β'] {k : ℝ} (h₀ : 0 < k)
    (h₁ : k ≤ 1) {w : α → β → ℝ} {w' : α' → β' → ℝ} (hw : ∀ a b, 0 ≤ w a b)
    (hw' : ∀ a b, 0 ≤ w' a b) (h : IsRootSmoothing k w) (h' : IsRootSmoothing k w') :
    IsRootSmoothing k fun (a : α × α') (b : β × β') => w a.1 b.1 * w' a.2 b.2 := by
  intro F hF
  have hμ : ∀ a, 0 ≤ ∑ b, w a b := fun a => sum_nonneg fun b _ => hw a b
  have hN : ∀ a, 0 ≤ ∑ a', (∑ b', w' a' b') * F (a, a') ^ k⁻¹ := fun a => sum_nonneg fun a' _ =>
    mul_nonneg (sum_nonneg fun b' _ => hw' a' b') (Real.rpow_nonneg (hF _) _)
  have hT : ∀ a b', 0 ≤ (∑ a', w' a' b') * ∑ a', w' a' b' * F (a, a') ^ 2 := fun a b' =>
    mul_nonneg (sum_nonneg fun a' _ => hw' a' b') (sum_nonneg fun a' _ =>
      mul_nonneg (hw' a' b') (sq_nonneg _))
  calc _ = (∑ a, (∑ b, w a b) * ((∑ a', (∑ b', w' a' b') * F (a, a') ^ k⁻¹) ^ k) ^ k⁻¹) ^ k := by
        refine congrArg (· ^ k) ((Fintype.sum_prod_type _).trans (sum_congr rfl fun a _ => ?_))
        rw [Real.rpow_rpow_inv (hN a) h₀.ne', mul_sum]
        refine sum_congr rfl fun a' _ => ?_
        rw [Fintype.sum_prod_type, ← sum_mul_sum, mul_assoc]
    _ ≤ (∑ a, (∑ b, w a b) *
          (∑ b', √((∑ a', w' a' b') * ∑ a', w' a' b' * F (a, a') ^ 2)) ^ k⁻¹) ^ k := by
        gcongr with a _
        · exact sum_nonneg fun a _ =>
            mul_nonneg (hμ a) (Real.rpow_nonneg (Real.rpow_nonneg (hN a) _) _)
        · exact hμ a
        · exact Real.rpow_nonneg (hN a) _
        · exact h' _ fun a' => hF _
    _ ≤ ∑ b', (∑ a, (∑ b, w a b) *
          √((∑ a', w' a' b') * ∑ a', w' a' b' * F (a, a') ^ 2) ^ k⁻¹) ^ k :=
        rpow_sum_mul_sum_rpow_le hμ (fun b' a => Real.sqrt_nonneg _) h₀ h₁
    _ ≤ ∑ b', ∑ b, √((∑ a, w a b) *
          ∑ a, w a b * √((∑ a', w' a' b') * ∑ a', w' a' b' * F (a, a') ^ 2) ^ 2) :=
        sum_le_sum fun b' _ => h _ fun a => Real.sqrt_nonneg _
    _ = _ := by
        rw [sum_comm, Fintype.sum_prod_type]
        refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => congrArg _ ?_
        simp only [Real.sq_sqrt (hT _ b'), Fintype.sum_prod_type]
        rw [← sum_mul_sum, mul_assoc]
        congr 1
        simp only [mul_left_comm (w _ b) (∑ a', w' a' b'), mul_assoc (w _ b), ← mul_sum]

/-- Smoothing for roots passes along renamings of the values. -/
theorem IsRootSmoothing.of_equiv {α' β' : Type*} [Fintype α'] [Fintype β'] {k : ℝ} {w : α → β → ℝ}
    {w' : α' → β' → ℝ} (h : IsRootSmoothing k w) (φ : α ≃ α') (ψ : β ≃ β')
    (hφ : ∀ a b, w' (φ a) (ψ b) = w a b) : IsRootSmoothing k w' := by
  intro f hf
  have := h (f ∘ φ) fun a => hf _
  simpa only [← φ.sum_comp, ← ψ.sum_comp, hφ, Function.comp_apply] using this

/-- **Tensorisation.** Smoothing for roots passes to any finite number of independent pairs, with
the same exponent. -/
theorem IsRootSmoothing.pi {E : Type*} [Fintype E] [DecidableEq E] {k : ℝ} (h₀ : 0 < k) (h₁ : k ≤ 1)
    {w : E → α → β → ℝ} (hw : ∀ e a b, 0 ≤ w e a b) (h : ∀ e, IsRootSmoothing k (w e)) :
    IsRootSmoothing k fun (x : E → α) (y : E → β) => ∏ e, w e (x e) (y e) := by
  classical
  suffices ∀ E : Type _, ∀ [Finite E], ∀ [Fintype E] [DecidableEq E] (w : E → α → β → ℝ),
      (∀ e a b, 0 ≤ w e a b) → (∀ e, IsRootSmoothing k (w e)) →
      IsRootSmoothing k fun (x : E → α) (y : E → β) => ∏ e, w e (x e) (y e) from
    this E w hw h
  intro E _
  induction E using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro _ _ w hw h
    have := Fintype.ofEquiv _ e.symm
    refine (ih (fun i => w (e i)) (fun _ => hw _) fun _ => h _).of_equiv
      (Equiv.piCongrLeft (fun _ => α) e) (Equiv.piCongrLeft (fun _ => β) e) fun x y => ?_
    rw [← e.prod_comp]
    simp [Equiv.piCongrLeft_apply_apply]
  | h_empty =>
    intro _ _ w hw h f hf
    simp [Real.sqrt_sq (hf _), Real.rpow_inv_rpow (hf _) h₀.ne']
  | @h_option E' _ ih =>
    intro inst _ w hw h
    obtain rfl : inst = instFintypeOption := Subsingleton.elim _ _
    refine ((h none).prod h₀ h₁ (hw none) (fun _ _ => prod_nonneg fun _ _ => hw _ _ _)
      (ih (fun i => w (some i)) (fun _ => hw _) fun _ => h _)).of_equiv
      (Equiv.piOptionEquivProd (β := fun _ => α)).symm
      (Equiv.piOptionEquivProd (β := fun _ => β)).symm fun x y => ?_
    rw [Fintype.prod_option]
    simp

section Affinity

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype A] [Fintype G] {ω ω' ρ : A → ℝ}
  {d : G →+ A}

/-- The inequality between the arithmetic and the geometric mean, for two numbers with the same
product as `x` and `y`. -/
theorem two_mul_sqrt_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℝ) :
    2 * √(x * y) ≤ x * √(y / x) ^ s + y * √(x / y) ^ s := by
  have h₁ : 0 ≤ x * √(y / x) ^ s := by positivity
  have h₂ : 0 ≤ y * √(x / y) ^ s := by positivity
  rcases hx.eq_or_lt with rfl | hx
  · simpa using h₂
  rcases hy.eq_or_lt with rfl | hy
  · simpa using h₁
  have h₃ : x * √(y / x) ^ s * (y * √(x / y) ^ s) = x * y := by
    rw [mul_mul_mul_comm, ← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hx.ne', div_self hy.ne', Real.sqrt_one,
      Real.one_rpow, mul_one]
  rw [← le_div_iff₀' two_pos]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [← h₃]
  nlinarith [sq_nonneg (x * √(y / x) ^ s - y * √(x / y) ^ s)]

/-- **More noise increases affinities by a power**, if the errors before and after the further noise
are smoothing for roots. -/
theorem affinity_rpow_le (hω : ∀ a, 0 ≤ ω a) (hρ : ∀ a, 0 ≤ ρ a) (hρ1 : ∑ n, ρ n = 1)
    (h : ∀ t, ω' t = ∑ n, ρ n * ω (t + n)) {k : ℝ} (hk : 0 ≤ k)
    (hR : IsRootSmoothing k fun a a' => ω a * ρ (a - a')) {g : A} (hg : g + g = 0) :
    affinity ω d g ^ k ≤ affinity ω' d g := by
  -- the likelihood ratio
  set R : A → ℝ := fun a => likelihood ω d (a + g) / likelihood ω d a with hR'
  have hL : ∀ a, 0 ≤ likelihood ω d a := fun a => sum_nonneg fun x _ => hω _
  have hR₀ : ∀ a, 0 ≤ R a := fun a => div_nonneg (hL _) (hL _)
  have hRd : ∀ a x, R (a + d x) = R a := fun a x => by
    simp only [hR', likelihood_add, add_right_comm a (d x) g]
  have key := hR (fun a => √(R a)) fun a => Real.sqrt_nonneg _
  refine (Real.rpow_le_rpow (affinity_nonneg _ _ _) ?_ hk).trans (key.trans ?_)
  · -- the mean of a power of the likelihood ratio
    have h₁ : ∀ a, ∑ b, ω a * ρ (a - b) = ω a := fun a => by
      rw [← mul_sum]
      exact (congrArg _ ((Equiv.sum_comp (Equiv.subLeft a) ρ).trans hρ1)).trans (mul_one _)
    have h₂ : ∑ t, likelihood ω d t * √(R t) ^ k⁻¹ = ∑ t, likelihood ω d (t + g) *
        √(likelihood ω d t / likelihood ω d (t + g)) ^ k⁻¹ := by
      rw [← Equiv.sum_comp (Equiv.addRight g)]
      simp only [hR', Equiv.coe_addRight, add_assoc, hg, add_zero]
    have h₃ := sum_le_sum fun t (_ : t ∈ univ) => two_mul_sqrt_mul_le (hL t) (hL (t + g)) k⁻¹
    rw [← mul_sum, sum_add_distrib, ← h₂] at h₃
    simp only [h₁]
    rw [sum_mul_eq_sum_likelihood (d := d) ω fun a x => by rw [hRd]]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · -- the hidden points
    set U : A → ℝ := fun y => ∑ n, ρ n * (ω (y + n) * R (y + n)) with hU
    have h₁ : ∀ b, √((∑ a, ω a * ρ (a - b)) * ∑ a, ω a * ρ (a - b) * √(R a) ^ 2) =
        √(ω' b * U b) := fun b => by
      congr 2
      · rw [h, ← Equiv.sum_comp (Equiv.addLeft b)]
        exact sum_congr rfl fun n _ => by simp [mul_comm]
      · rw [← Equiv.sum_comp (Equiv.addLeft b)]
        exact sum_congr rfl fun n _ => by simp [Real.sq_sqrt (hR₀ _)]; ring
    have h₂ := sum_mul_eq_sum_likelihood (d := d) (fun b => √(ω' b * U b)) (f := fun _ => 1)
      fun _ _ => rfl
    simp only [mul_one] at h₂
    refine ((sum_congr rfl fun b _ => h₁ b).trans h₂).trans_le
      (div_le_div_of_nonneg_right (sum_le_sum fun t _ => ?_) (Nat.cast_nonneg _))
    have h₃ : likelihood ω' d (t + g) = ∑ n, ρ n * likelihood ω d (t + n + g) := by
      simp only [likelihood, h, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun n _ => sum_congr rfl fun x _ => by congr 2; abel
    have h₄ : likelihood U d t = ∑ n, ρ n * (likelihood ω d (t + n) * R (t + n)) := by
      simp only [likelihood, hU, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => sum_congr rfl fun x _ => ?_
      rw [add_right_comm t (d x) n, hRd]
    have hω' : ∀ a, 0 ≤ ω' a := fun a => h a ▸ sum_nonneg fun n _ => mul_nonneg (hρ _) (hω _)
    have hU₀ : ∀ a, 0 ≤ U a := fun a => sum_nonneg fun n _ =>
      mul_nonneg (hρ _) (mul_nonneg (hω _) (hR₀ _))
    calc _ = ∑ x, √(ω' (t + d x)) * √(U (t + d x)) :=
          sum_congr rfl fun x _ => Real.sqrt_mul (hω' _) _
      _ ≤ √(likelihood ω' d t) * √(likelihood U d t) :=
          Real.sum_sqrt_mul_sqrt_le _ (fun x => hω' _) fun x => hU₀ _
      _ ≤ √(likelihood ω' d t) * √(likelihood ω' d (t + g)) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
          rw [h₃, h₄]
          refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (hρ n)
          rcases eq_or_ne (likelihood ω d (t + n)) 0 with h₅ | h₅
          · rw [h₅, zero_mul]
            exact hL _
          · exact (mul_div_cancel₀ _ h₅).le
      _ = _ := (Real.sqrt_mul (sum_nonneg fun x _ => hω' _) _).symm

end Affinity

section Noise

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The errors on the bonds before and after further noise are smoothing for roots, with an exponent
that does not depend on the number of bonds, if every bond is known for certain before and after, or
the rate `r` of the further noise is bounded away from `0` and `1`. -/
theorem isRootSmoothing_noise {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1 / 2) {p r : E → ℝ}
    (h : ∀ e, p e = 0 ∧ r e = 0 ∨ (0 ≤ p e ∧ p e ≤ 1) ∧ (0 ≤ r e ∧ r e ≤ 1) ∧
      θ ≤ r e * (1 - r e)) :
    IsRootSmoothing (1 - θ / 2) fun a a' => noise p a * noise r (a - a') := by
  have hp : ∀ e, (0 ≤ p e ∧ p e ≤ 1) ∧ 0 ≤ r e ∧ r e ≤ 1 := fun e => by
    rcases h e with h | h
    · rw [h.1, h.2]
      norm_num
    · exact ⟨h.1, h.2.1⟩
  have hw : ∀ e (a a' : ZMod 2), 0 ≤ (if a = 0 then 1 - p e else p e) *
      if a - a' = 0 then 1 - r e else r e := fun e a a' =>
    mul_nonneg (by split_ifs <;> linarith [(hp e).1]) (by split_ifs <;> linarith [(hp e).2])
  have key := IsRootSmoothing.pi (k := 1 - θ / 2) (α := ZMod 2) (β := ZMod 2) (by linarith)
    (by linarith) hw fun e => ?_
  · simpa only [prod_mul_distrib, noise, Pi.sub_apply] using key
  refine isRootSmoothing_of_le (hw e) ?_ h₀ (by linarith) fun a a' => ?_
  · simp [sum_zmod_two]
    ring
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h₂ : ∀ a, ∑ b : ZMod 2, (if a - b = 0 then 1 - r e else r e) = 1 := fun a => by
    rcases h01 a with rfl | rfl <;> simp [sum_zmod_two]
  have h₃ := (hp e).1.1
  have h₄ := sub_nonneg.2 (hp e).1.2
  simp only [← mul_sum, h₂, mul_one, sum_zmod_two]
  rcases h e with ⟨h₅, h₆⟩ | ⟨-, -, h₅⟩
  · rcases h01 a with rfl | rfl <;> rcases h01 a' with rfl | rfl <;> simp [h₅, h₆]
    linarith
  · have h₆ : 0 ≤ (1 - r e) ^ 2 + r e ^ 2 - 2 * θ := by linarith [sq_nonneg (1 - 2 * r e)]
    have h₇ : 0 ≤ 2 * (r e * (1 - r e)) - 2 * θ := by linarith
    rcases h01 a with rfl | rfl <;> rcases h01 a' with rfl | rfl <;> simp
    · linarith [mul_nonneg (mul_nonneg h₄ h₄) h₆]
    · linarith [mul_nonneg (mul_nonneg h₃ h₄) h₇]
    · linarith [mul_nonneg (mul_nonneg h₃ h₄) h₇]
    · linarith [mul_nonneg (mul_nonneg h₃ h₃) h₆]

/-- **More noise increases affinities by a power**, for networks of any size and with an exponent
below `1` that depends on `p` and `q` only: the noise grows from at most `p` to at least `q` on
every bond that is not known for certain before and after, and not erased. -/
theorem exists_affinity_rpow_le {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1 / 2) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ (E : Type*) [Fintype E] [DecidableEq E] (G : Type*) [AddCommGroup G]
      [Fintype G] (d : G →+ (E → ZMod 2)) (P Q : E → ℝ) (g : E → ZMod 2),
      (∀ e, P e = 0 ∧ Q e = 0 ∨ (0 ≤ P e ∧ P e ≤ 1) ∧ Q e = 1 / 2 ∨
        (0 ≤ P e ∧ P e ≤ p) ∧ q ≤ Q e ∧ Q e ≤ 1 / 2) →
      affinity (noise P) d g ^ k ≤ affinity (noise Q) d g := by
  have h2 : 0 < 1 - 2 * p := by linarith
  set r := (q - p) / (1 - 2 * p) with hr
  have hr0 : 0 < r := div_pos (by linarith) h2
  have hr1 : r ≤ 1 / 2 := (div_le_iff₀ h2).2 (by linarith)
  have hθ : 0 < r * (1 - r) := mul_pos hr0 (by linarith)
  have hθ' : r * (1 - r) ≤ 1 / 4 := by linarith [sq_nonneg (1 - 2 * r)]
  refine ⟨1 - r * (1 - r) / 2, by linarith, by linarith, fun E _ _ G _ _ d P Q g h => ?_⟩
  -- the further noise
  have hR : ∀ e, ∃ R, (P e = 0 ∧ R = 0 ∨ (0 ≤ P e ∧ P e ≤ 1) ∧ (0 ≤ R ∧ R ≤ 1) ∧
      r * (1 - r) ≤ R * (1 - R)) ∧ Q e = P e * (1 - R) + (1 - P e) * R := fun e => by
    rcases h e with h | h | ⟨h₀, h₁⟩
    · exact ⟨0, .inl ⟨h.1, rfl⟩, by rw [h.1, h.2]; ring⟩
    · exact ⟨1 / 2, .inr ⟨h.1, by norm_num, by linarith⟩, by rw [h.2]; ring⟩
    · have h3 : 0 < 1 - 2 * P e := by linarith
      have h4 : r ≤ (Q e - P e) / (1 - 2 * P e) := (div_le_div_iff₀ h2 h3).2 (by nlinarith)
      have h5 : (Q e - P e) / (1 - 2 * P e) ≤ 1 / 2 := (div_le_iff₀ h3).2 (by linarith)
      refine ⟨(Q e - P e) / (1 - 2 * P e), .inr ⟨⟨h₀.1, by linarith⟩, ⟨by linarith, by linarith⟩,
        by nlinarith⟩, ?_⟩
      linear_combination -div_mul_cancel₀ (Q e - P e) h3.ne'
  choose R hR hQ using hR
  have hPR : ∀ e, (0 ≤ P e ∧ P e ≤ 1) ∧ 0 ≤ R e ∧ R e ≤ 1 := fun e => by
    rcases hR e with h | h
    · rw [h.1, h.2]
      norm_num
    · exact ⟨h.1, h.2.1⟩
  exact affinity_rpow_le (noise_nonneg (fun e => (hPR e).1.1) fun e => (hPR e).1.2)
    (noise_nonneg (fun e => (hPR e).2.1) fun e => (hPR e).2.2) (sum_noise R) (noise_eq_sum hQ)
    (by linarith) (isRootSmoothing_noise hθ.le (by linarith) hR)
    (funext fun e => CharTwo.add_self_eq_zero (g e))

end Noise

end ComparisonTheorems.RandomBond
