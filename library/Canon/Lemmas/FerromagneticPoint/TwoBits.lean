/-
The weights of two bits in a planar network.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# The weights of two bits

Four weights `p`, `q`, `r`, `s` belong to the values `00`, `01`, `10`, `11` of two bits.  In a
planar network the weights of the two bits are split again and again, always such that
`p * s' + q * r' = p' * s + q' * r`.  We show that along such splittings the two bits stay nearly
independent if in the end their sum determines them, and that the law of the first bit hardly moves
as long as the second is open.

## Main definitions

* `ComparisonTheorems.RandomBond.defect`: a measure of the dependence of the two bits.
* `ComparisonTheorems.RandomBond.spread`: a function that controls the law of the first bit.
* `ComparisonTheorems.RandomBond.openBound`: a bound for the samples for which the second bit never
  becomes known while the first is open.

## Main results

* `ComparisonTheorems.RandomBond.defect_add_le`: the measure of dependence is subadditive.
* `ComparisonTheorems.RandomBond.spread_add_le`: the law of the first bit hardly moves.
* `ComparisonTheorems.RandomBond.le_openBound_leaf`, `ComparisonTheorems.RandomBond.le_openBound_add`: the bound
  holds at the last node and is inherited along the splittings.
-/

namespace ComparisonTheorems.RandomBond

section Defect

variable {a b c d a' b' c' d' e f g k : ℝ}

/-- The inequality of Cauchy and Schwarz for two vectors in the plane of lengths `e` and `f`. -/
theorem mul_add_mul_le (he : e ^ 2 = a ^ 2 + a' ^ 2) (hf : f ^ 2 = b ^ 2 + b' ^ 2) (he₀ : 0 ≤ e)
    (hf₀ : 0 ≤ f) : a * b + a' * b' ≤ e * f := by
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg he₀ hf₀)).2
  rw [mul_pow, he, hf]
  linarith [sq_nonneg (a * b' - a' * b)]

/-- The letters stand for the roots of the weights, `a` for `√p` up to `d` for `√s`.  If the weights
satisfy the planar relation, then `√(p * q * r' * s') + √(p' * q' * r * s)` is at most the geometric
mean of `p * s + q * r` and `p' * s' + q' * r'`. -/
theorem cross_le (h : a ^ 2 * d' ^ 2 + b ^ 2 * c' ^ 2 = a' ^ 2 * d ^ 2 + b' ^ 2 * c ^ 2) :
    a * b * (c' * d') + a' * b' * (c * d) ≤
      √(a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) * √(a' ^ 2 * d' ^ 2 + b' ^ 2 * c' ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le (sub_nonneg.1 ?_)
  have : (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) * (a' ^ 2 * d' ^ 2 + b' ^ 2 * c' ^ 2) -
      (a * b * (c' * d') + a' * b' * (c * d)) ^ 2 =
      (a * d * b' * c' - b * c * a' * d') ^ 2 + (a ^ 2 * d' ^ 2 - b' ^ 2 * c ^ 2) ^ 2 := by
    linear_combination (-(a ^ 2 * d' ^ 2) + b' ^ 2 * c ^ 2) * h
  rw [this]
  positivity

/-- In the same letters, the product of `√(p * q') + √(p' * q)` and `√(r * s') + √(r' * s)` is at
most the sum of `p * s' + q * r'` and the geometric mean in `cross_le`. -/
theorem mix_le (h : a ^ 2 * d' ^ 2 + b ^ 2 * c' ^ 2 = a' ^ 2 * d ^ 2 + b' ^ 2 * c ^ 2) :
    (a * b' + a' * b) * (c * d' + c' * d) ≤ a ^ 2 * d' ^ 2 + b ^ 2 * c' ^ 2 +
      √(a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) * √(a' ^ 2 * d' ^ 2 + b' ^ 2 * c' ^ 2) := by
  have h₁ : a * d * (b' * c') + b * c * (a' * d') ≤
      √(a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) * √(a' ^ 2 * d' ^ 2 + b' ^ 2 * c' ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (a * d * (a' * d') - b * c * (b' * c'))])
  linarith [sq_nonneg (a * d' - b' * c), sq_nonneg (b * c' - a' * d)]

/-- Bounds for `x ^ 2 - y ^ 2` and for `x + y` give a bound for `x - y`. -/
theorem le_add_sqrt {x y u v u' v' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : u' ≤ u) (hu' : 0 ≤ u')
    (hv : v' ≤ v) (hv' : 0 ≤ v')
    (h₁ : x ^ 2 - y ^ 2 ≤ 2 * √((u ^ 2 - u' ^ 2) * (v ^ 2 - v' ^ 2)))
    (h₂ : 2 * ((u + u') * (v + v')) ≤ (x + y) ^ 2) :
    x ≤ y + √(2 * ((u - u') * (v - v'))) := by
  have e₁ : 0 ≤ (u - u') * (v - v') := mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hv)
  have e₂ : 0 ≤ (u + u') * (v + v') := mul_nonneg (by linarith) (by linarith)
  have e₃ : (u ^ 2 - u' ^ 2) * (v ^ 2 - v' ^ 2) = (u - u') * (v - v') * ((u + u') * (v + v')) := by
    ring
  have h₃ : 2 * √((u ^ 2 - u' ^ 2) * (v ^ 2 - v' ^ 2)) ≤
      √(2 * ((u - u') * (v - v'))) * (x + y) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by rw [e₃]; positivity), Real.sq_sqrt (by positivity), e₃]
    calc _ = 2 * ((u - u') * (v - v')) * (2 * ((u + u') * (v + v'))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  rcases (add_nonneg hx hy).eq_or_lt with h₀ | h₀
  · exact (show x = 0 by linarith).trans_le (by positivity)
  · refine sub_le_iff_le_add'.1 (le_of_mul_le_mul_right ?_ h₀)
    calc _ = x ^ 2 - y ^ 2 := by ring
      _ ≤ _ := h₁.trans h₃

/-- The root of `p * s + q * r` at a node is at most the sum of the roots at its two parts and the
root of twice the product of what `√(p * q)` and `√(r * s)` gain when the parts are joined. -/
theorem sqrt_split_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') (hc' : 0 ≤ c') (hd' : 0 ≤ d') (he₀ : 0 ≤ e) (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g)
    (hk₀ : 0 ≤ k) (he : e ^ 2 = a ^ 2 + a' ^ 2) (hf : f ^ 2 = b ^ 2 + b' ^ 2)
    (hg : g ^ 2 = c ^ 2 + c' ^ 2) (hk : k ^ 2 = d ^ 2 + d' ^ 2)
    (h : a ^ 2 * d' ^ 2 + b ^ 2 * c' ^ 2 = a' ^ 2 * d ^ 2 + b' ^ 2 * c ^ 2) :
    √(e ^ 2 * k ^ 2 + f ^ 2 * g ^ 2) ≤
      √(a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) + √(a' ^ 2 * d' ^ 2 + b' ^ 2 * c' ^ 2) +
        √(2 * ((e * f - (a * b + a' * b')) * (g * k - (c * d + c' * d')))) := by
  have h₀₁ := cross_le (a := e) (b := f) (c := g) (d := k) (a' := a) (b' := b) (c' := c) (d' := d)
    (by rw [he, hf, hg, hk]; linear_combination -h)
  have h₀₂ := cross_le (a := e) (b := f) (c := g) (d := k) (a' := a') (b' := b') (c' := c')
    (d' := d') (by rw [he, hf, hg, hk]; linear_combination h)
  have h₁₂ := cross_le h
  have hmix := mix_le h
  have s₀ := Real.sq_sqrt (show 0 ≤ e ^ 2 * k ^ 2 + f ^ 2 * g ^ 2 by positivity)
  have s₁ := Real.sq_sqrt (show 0 ≤ a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 by positivity)
  have s₂ := Real.sq_sqrt (show 0 ≤ a' ^ 2 * d' ^ 2 + b' ^ 2 * c' ^ 2 by positivity)
  have n₀ := Real.sqrt_nonneg (e ^ 2 * k ^ 2 + f ^ 2 * g ^ 2)
  have n₁ := Real.sqrt_nonneg (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2)
  have n₂ := Real.sqrt_nonneg (a' ^ 2 * d' ^ 2 + b' ^ 2 * c' ^ 2)
  generalize √(e ^ 2 * k ^ 2 + f ^ 2 * g ^ 2) = x₀ at *
  generalize √(a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) = x₁ at *
  generalize √(a' ^ 2 * d' ^ 2 + b' ^ 2 * c' ^ 2) = x₂ at *
  refine le_add_sqrt n₀ (add_nonneg n₁ n₂) (mul_add_mul_le he hf he₀ hf₀) (by positivity)
    (mul_add_mul_le hg hk hg₀ hk₀) (by positivity) ?_ ?_
  · have e₁ : ((e * f) ^ 2 - (a * b + a' * b') ^ 2) * ((g * k) ^ 2 - (c * d + c' * d') ^ 2) =
        ((a * b' - a' * b) * (c * d' - c' * d)) ^ 2 := by
      rw [mul_pow, mul_pow, he, hf, hg, hk]
      ring
    have e₂ : x₀ ^ 2 = x₁ ^ 2 + x₂ ^ 2 + 2 * (a ^ 2 * d' ^ 2 + b ^ 2 * c' ^ 2) := by
      rw [s₀, s₁, s₂, he, hf, hg, hk]
      linear_combination -h
    have e₃ : (a ^ 2 * d' ^ 2 + b ^ 2 * c' ^ 2) ^ 2 - (x₁ * x₂) ^ 2 =
        (a * b' - a' * b) * (c * d' - c' * d) * ((a * b' + a' * b) * (c * d' + c' * d)) := by
      rw [mul_pow, s₁, s₂]
      linear_combination (a ^ 2 * d' ^ 2 + b ^ 2 * c' ^ 2) * h
    have e₄ : 0 ≤ a ^ 2 * d' ^ 2 + b ^ 2 * c' ^ 2 := by positivity
    have e₅ : 0 ≤ (a * b' + a' * b) * (c * d' + c' * d) := by positivity
    have e₆ := mul_nonneg n₁ n₂
    rw [e₁, Real.sqrt_sq_eq_abs]
    generalize (a * b' - a' * b) * (c * d' - c' * d) = ξ at *
    generalize (a * b' + a' * b) * (c * d' + c' * d) = m at *
    generalize a ^ 2 * d' ^ 2 + b ^ 2 * c' ^ 2 = y at *
    have e₇ : y ≤ x₁ * x₂ + |ξ| := by
      rcases (add_nonneg e₄ e₆).eq_or_lt with h₀ | h₀
      · linarith [abs_nonneg ξ]
      · refine sub_le_iff_le_add'.1 (le_of_mul_le_mul_right ?_ h₀)
        calc _ = y ^ 2 - (x₁ * x₂) ^ 2 := by ring
          _ = ξ * m := e₃
          _ ≤ |ξ| * m := mul_le_mul_of_nonneg_right (le_abs_self ξ) e₅
          _ ≤ _ := mul_le_mul_of_nonneg_left hmix (abs_nonneg ξ)
    linarith
  · linarith [sq_nonneg (e * k - f * g), sq_nonneg (a * d - b * c), sq_nonneg (a' * d' - b' * c')]

/-- The root of `2 * (u * v)` is superadditive. -/
theorem sqrt_mul_add_le {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : 0 ≤ u') (hv' : 0 ≤ v') :
    √(2 * (u * v)) + √(2 * (u' * v')) ≤ √(2 * ((u + u') * (v + v'))) := by
  simp only [Real.sqrt_mul zero_le_two, ← mul_add]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (Real.sqrt_nonneg 2)
  rw [Real.sqrt_mul hu, Real.sqrt_mul hu']
  have h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (√x * √y) ^ 2 = x * y := fun x y hx hy => by
    rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith [sq_nonneg (√u * √v' - √u' * √v), h u v hu hv, h u' v' hu' hv', h u v' hu hv',
    h u' v hu' hv]

/-- The square root is subadditive. -/
theorem sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    linarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]⟩

end Defect

/-- A measure of the dependence of two bits with the weights `p`, `q`, `r`, `s`. -/
noncomputable def defect (p q r s : ℝ) : ℝ :=
  √(p * s + q * r) - √(2 * (√(p * q) * √(r * s)))

variable {p q r s p' q' r' s' : ℝ}

/-- **The dependence is subadditive** at the splittings of a planar network. -/
theorem defect_add_le (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hp' : 0 ≤ p')
    (hq' : 0 ≤ q') (hr' : 0 ≤ r') (hs' : 0 ≤ s') (h : p * s' + q * r' = p' * s + q' * r) :
    defect (p + p') (q + q') (r + r') (s + s') ≤ defect p q r s + defect p' q' r' s' := by
  have root : ∀ x : ℝ, 0 ≤ x → ∃ y, 0 ≤ y ∧ y ^ 2 = x :=
    fun x hx => ⟨√x, Real.sqrt_nonneg x, Real.sq_sqrt hx⟩
  have hsq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → √(x ^ 2 * y ^ 2) = x * y := fun x y hx hy => by
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hx hy)]
  obtain ⟨e, he₀, he⟩ := root _ (add_nonneg hp hp')
  obtain ⟨f, hf₀, hf⟩ := root _ (add_nonneg hq hq')
  obtain ⟨g, hg₀, hg⟩ := root _ (add_nonneg hr hr')
  obtain ⟨k, hk₀, hk⟩ := root _ (add_nonneg hs hs')
  obtain ⟨a, ha, rfl⟩ := root p hp
  obtain ⟨b, hb, rfl⟩ := root q hq
  obtain ⟨c, hc, rfl⟩ := root r hr
  obtain ⟨d, hd, rfl⟩ := root s hs
  obtain ⟨a', ha', rfl⟩ := root p' hp'
  obtain ⟨b', hb', rfl⟩ := root q' hq'
  obtain ⟨c', hc', rfl⟩ := root r' hr'
  obtain ⟨d', hd', rfl⟩ := root s' hs'
  have key := sqrt_split_le ha hb hc hd ha' hb' hc' hd' he₀ hf₀ hg₀ hk₀ he hf hg hk h
  have h₁ := sqrt_mul_add_le (mul_nonneg ha hb) (mul_nonneg hc hd) (mul_nonneg ha' hb')
    (mul_nonneg hc' hd')
  have h₂ := sqrt_mul_add_le (u := a * b + a' * b') (v := c * d + c' * d') (by positivity)
    (by positivity) (sub_nonneg.2 (mul_add_mul_le he hf he₀ hf₀))
    (sub_nonneg.2 (mul_add_mul_le hg hk hg₀ hk₀))
  rw [add_sub_cancel, add_sub_cancel] at h₂
  rw [← he, ← hf, ← hg, ← hk]
  unfold defect
  rw [hsq _ _ he₀ hf₀, hsq _ _ hg₀ hk₀, hsq _ _ ha hb, hsq _ _ hc hd, hsq _ _ ha' hb',
    hsq _ _ hc' hd']
  linarith

/-- The product of `√(p * q)` and `√(r * s)` does not change when `q` and `s` are exchanged. -/
theorem sqrt_mul_sqrt_swap (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) :
    √(p * q) * √(r * s) = √(p * s) * √(q * r) := by
  rw [← Real.sqrt_mul (mul_nonneg hp hq), ← Real.sqrt_mul (mul_nonneg hp hs)]
  congr 1
  ring

/-- The measure of dependence is not negative. -/
theorem defect_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ defect p q r s := by
  refine sub_nonneg.2 (Real.sqrt_le_sqrt ?_)
  rw [sqrt_mul_sqrt_swap hp hq hs]
  linarith [sq_nonneg (√(p * s) - √(q * r)), Real.sq_sqrt (mul_nonneg hp hs),
    Real.sq_sqrt (mul_nonneg hq hr)]

/-- The dependence is small if the sum of the bits determines them. -/
theorem defect_le (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    defect p q r s ≤ √(p * s) + √(q * r) :=
  (sub_le_self _ (Real.sqrt_nonneg _)).trans (sqrt_add_le (by positivity) (by positivity))

/-- The dependence controls the covariance. -/
theorem sq_le_defect (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    4 * (p * s - q * r) ^ 2 ≤ (p + q + r + s) ^ 3 * defect p q r s := by
  have h₀ := defect_nonneg hp hq hr hs
  have hx := Real.sqrt_nonneg (p * s)
  have hy := Real.sqrt_nonneg (q * r)
  have hx₂ := Real.sq_sqrt (mul_nonneg hp hs)
  have hy₂ := Real.sq_sqrt (mul_nonneg hq hr)
  have hn : √(p * s) + √(q * r) ≤ (p + q + r + s) / 2 := by
    have h₁ := Real.sqrt_le_sqrt (show p * s ≤ ((p + s) / 2) ^ 2 by linarith [sq_nonneg (p - s)])
    have h₂ := Real.sqrt_le_sqrt (show q * r ≤ ((q + r) / 2) ^ 2 by linarith [sq_nonneg (q - r)])
    rw [Real.sqrt_sq (by positivity)] at h₁ h₂
    linarith
  have e₁ : (√(p * s) - √(q * r)) ^ 2 ≤ defect p q r s * (p + q + r + s) := by
    have e₂ : √(p * s + q * r) ≤ (p + q + r + s) / 2 :=
      (sqrt_add_le (by positivity) (by positivity)).trans hn
    have e₃ : √(2 * (√(p * q) * √(r * s))) ≤ √(p * s + q * r) := sub_nonneg.1 h₀
    have e₄ : (√(p * s) - √(q * r)) ^ 2 =
        defect p q r s * (√(p * s + q * r) + √(2 * (√(p * q) * √(r * s)))) := by
      have e₅ := Real.sq_sqrt (show 0 ≤ p * s + q * r by positivity)
      have e₆ := Real.sq_sqrt (show 0 ≤ 2 * (√(p * q) * √(r * s)) by positivity)
      rw [sqrt_mul_sqrt_swap hp hq hs] at e₆
      rw [defect, sqrt_mul_sqrt_swap hp hq hs]
      linarith
    rw [e₄]
    exact mul_le_mul_of_nonneg_left (by linarith) h₀
  calc 4 * (p * s - q * r) ^ 2 =
      (√(p * s) - √(q * r)) ^ 2 * (2 * (√(p * s) + √(q * r))) ^ 2 := by
        rw [show p * s - q * r = √(p * s) ^ 2 - √(q * r) ^ 2 by rw [hx₂, hy₂]]
        ring
    _ ≤ defect p q r s * (p + q + r + s) * (p + q + r + s) ^ 2 := by
        gcongr
        linarith
    _ = _ := by ring

/-- Let `R`, `S` be the means of the two bits at a node and `D` their covariance, and `R'`, `S'`,
`D'` those at one of its parts.  The quadratic form in their differences by which this part changes
`spread` is not positive. -/
theorem spread_term {κ δ R S D R' S' D' : ℝ} (hκ : 0 ≤ κ) (h₁ : κ ≤ S) (h₂ : κ ≤ 1 - S)
    (hD : |D| ≤ δ) (hδ : 4 * δ ≤ κ ^ 2) (hδ' : 4 * δ ≤ 1) (hS : 0 ≤ S') (hS' : S' ≤ 1)
    (h : (R' - R) * (S * (1 - S') + S' * (1 - S)) = D * (1 - 2 * S') - D' * (1 - 2 * S)) :
    κ ^ 2 / 2 * (R' - R) ^ 2 - 2 * (D' - D) ^ 2 + 4 * D * ((R' - R) * (S' - S)) -
      4 * δ * (S' - S) ^ 2 ≤ 0 := by
  have hδ₀ : 0 ≤ δ := (abs_nonneg D).trans hD
  have hB : κ ≤ S * (1 - S') + S' * (1 - S) := by nlinarith
  have e₁ : κ ^ 2 * (R' - R) ^ 2 ≤ 2 * (D' - D) ^ 2 + 8 * δ ^ 2 * (S' - S) ^ 2 := by
    have hD2 : D ^ 2 ≤ δ ^ 2 := sq_le_sq' (neg_le_of_abs_le hD) (le_of_abs_le hD)
    calc κ ^ 2 * (R' - R) ^ 2 ≤ (S * (1 - S') + S' * (1 - S)) ^ 2 * (R' - R) ^ 2 := by gcongr
      _ = ((1 - 2 * S) * (D' - D) + 2 * D * (S' - S)) ^ 2 := by rw [← mul_pow, mul_comm, h]; ring
      _ ≤ 2 * ((1 - 2 * S) ^ 2 * (D' - D) ^ 2) + 8 * (D ^ 2 * (S' - S) ^ 2) := by
        nlinarith [sq_nonneg ((1 - 2 * S) * (D' - D) - 2 * D * (S' - S))]
      _ ≤ 2 * (1 * (D' - D) ^ 2) + 8 * (δ ^ 2 * (S' - S) ^ 2) := by
        gcongr
        nlinarith
      _ = _ := by ring
  have e₂ : 4 * D * ((R' - R) * (S' - S)) ≤ 2 * δ * ((R' - R) ^ 2 + (S' - S) ^ 2) := by
    have h₃ := mul_le_mul hD (two_mul_le_add_sq |R' - R| |S' - S|) (by positivity) hδ₀
    rw [sq_abs, sq_abs, mul_assoc 2, ← abs_mul] at h₃
    have := le_abs_self (D * ((R' - R) * (S' - S)))
    rw [abs_mul] at this
    linarith
  have e₃ : 4 * δ * (R' - R) ^ 2 ≤ κ ^ 2 * (R' - R) ^ 2 := by gcongr
  have e₄ : 4 * δ * (δ * (S' - S) ^ 2) ≤ 1 * (δ * (S' - S) ^ 2) := by gcongr
  linarith

/-- The inequality `spread_add_le`, in terms of the total weights `n`, `n'` of the two parts, the
means of the bits and their covariances. -/
theorem spread_sum {κ δ ρ n n' R S D R₁ S₁ D₁ R₂ S₂ D₂ : ℝ} (hκ : 0 ≤ κ) (h₁ : κ ≤ S)
    (h₂ : κ ≤ 1 - S) (hD : |D| ≤ δ) (hδ : 4 * δ ≤ κ ^ 2) (hδ' : 4 * δ ≤ 1) (hn : 0 ≤ n)
    (hn' : 0 ≤ n') (hS₁ : 0 ≤ S₁) (hS₁' : S₁ ≤ 1) (hS₂ : 0 ≤ S₂) (hS₂' : S₂ ≤ 1)
    (eR : n * R₁ + n' * R₂ = (n + n') * R) (eS : n * S₁ + n' * S₂ = (n + n') * S)
    (eM : n * (R₁ * S₁ + D₁) + n' * (R₂ * S₂ + D₂) = (n + n') * (R * S + D))
    (e₁ : n ≠ 0 → (R₁ - R) * (S * (1 - S₁) + S₁ * (1 - S)) = D * (1 - 2 * S₁) - D₁ * (1 - 2 * S))
    (e₂ : n' ≠ 0 →
      (R₂ - R) * (S * (1 - S₂) + S₂ * (1 - S)) = D * (1 - 2 * S₂) - D₂ * (1 - 2 * S)) :
    n * (κ ^ 2 / 2 * (R₁ - ρ) ^ 2 - 2 * D₁ ^ 2 + 4 * δ * (S₁ * (1 - S₁))) +
        n' * (κ ^ 2 / 2 * (R₂ - ρ) ^ 2 - 2 * D₂ ^ 2 + 4 * δ * (S₂ * (1 - S₂))) ≤
      (n + n') * (κ ^ 2 / 2 * (R - ρ) ^ 2 - 2 * D ^ 2 + 4 * δ * (S * (1 - S))) := by
  have key : ∀ {m R' S' D' : ℝ}, 0 ≤ m → 0 ≤ S' → S' ≤ 1 → (m ≠ 0 →
      (R' - R) * (S * (1 - S') + S' * (1 - S)) = D * (1 - 2 * S') - D' * (1 - 2 * S)) →
      m * (κ ^ 2 / 2 * (R' - R) ^ 2 - 2 * (D' - D) ^ 2 + 4 * D * ((R' - R) * (S' - S)) -
        4 * δ * (S' - S) ^ 2) ≤ 0 := by
    intro m R' S' D' hm hS hS' h
    rcases eq_or_ne m 0 with rfl | h₀
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos hm (spread_term hκ h₁ h₂ hD hδ hδ' hS hS' (h h₀))
  have k₁ := key hn hS₁ hS₁' e₁
  have k₂ := key hn' hS₂ hS₂' e₂
  refine sub_nonpos.1 (le_trans (le_of_eq ?_) (add_nonpos k₁ k₂))
  linear_combination (κ ^ 2 * (R - ρ) + 4 * D * S) * eR + (4 * D * R + 4 * δ * (1 - 2 * S)) * eS -
    4 * D * eM

/-- A function that bounds how far the law of the first bit may move away from `ρ`: up to the factor
`p + q + r + s`, it is `κ² / 2 (R - ρ)² - 2 D² + 4 δ S (1 - S)`, where `R` and `S` are the means of
the two bits and `D` is their covariance. -/
noncomputable def spread (κ δ ρ p q r s : ℝ) : ℝ :=
  (p + q + r + s) * (κ ^ 2 / 2 * ((r + s) / (p + q + r + s) - ρ) ^ 2 -
    2 * ((p * s - q * r) / (p + q + r + s) ^ 2) ^ 2 +
    4 * δ * ((q + s) / (p + q + r + s) * (1 - (q + s) / (p + q + r + s))))

/-- The planar relation of two sets of weights as an equation between means and covariances. -/
theorem sub_mul_eq {P Q R S : ℝ} (h₀ : p + q + r + s ≠ 0) (h₁ : P + Q + R + S ≠ 0)
    (h : p * S + q * R = P * s + Q * r) :
    ((r + s) / (p + q + r + s) - (R + S) / (P + Q + R + S)) *
        ((Q + S) / (P + Q + R + S) * (1 - (q + s) / (p + q + r + s)) +
          (q + s) / (p + q + r + s) * (1 - (Q + S) / (P + Q + R + S))) =
      (P * S - Q * R) / (P + Q + R + S) ^ 2 * (1 - 2 * ((q + s) / (p + q + r + s))) -
        (p * s - q * r) / (p + q + r + s) ^ 2 * (1 - 2 * ((Q + S) / (P + Q + R + S))) := by
  field_simp
  linear_combination (-(p + q + r + s) * (P + Q + R + S)) * h

/-- The weight `s` of the value `11` in terms of the means of the bits and their covariance. -/
theorem mean_mul_mean_add (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (p + q + r + s) * ((r + s) / (p + q + r + s) * ((q + s) / (p + q + r + s)) +
      (p * s - q * r) / (p + q + r + s) ^ 2) = s := by
  rcases eq_or_ne (p + q + r + s) 0 with h | h
  · rw [h, zero_mul]
    linarith
  · field_simp
    ring

/-- **The law of the first bit hardly moves** at a splitting of a planar network, as long as the
second bit is open and the covariance is small. -/
theorem spread_add_le {κ δ ρ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp' : 0 ≤ p') (hq' : 0 ≤ q') (hr' : 0 ≤ r') (hs' : 0 ≤ s')
    (h : p * s' + q * r' = p' * s + q' * r) (hκ : 0 ≤ κ) (hδ : 4 * δ ≤ κ ^ 2) (hδ' : 4 * δ ≤ 1)
    (h₁ : κ * (p + p' + (q + q') + (r + r') + (s + s')) ≤ q + q' + (s + s'))
    (h₂ : κ * (p + p' + (q + q') + (r + r') + (s + s')) ≤ p + p' + (r + r'))
    (hD : |(p + p') * (s + s') - (q + q') * (r + r')| ≤
      δ * (p + p' + (q + q') + (r + r') + (s + s')) ^ 2) :
    spread κ δ ρ p q r s + spread κ δ ρ p' q' r' s' ≤
      spread κ δ ρ (p + p') (q + q') (r + r') (s + s') := by
  have hN : p + p' + (q + q') + (r + r') + (s + s') = p + q + r + s + (p' + q' + r' + s') := by ring
  rcases (show 0 ≤ p + p' + (q + q') + (r + r') + (s + s') by positivity).eq_or_lt with h₀ | h₀
  · have e₁ : p + q + r + s = 0 := by linarith
    have e₂ : p' + q' + r' + s' = 0 := by linarith
    simp only [spread, e₁, e₂, ← h₀, zero_mul, add_zero, le_refl]
  have hle : ∀ {a b c d : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → (b + d) / (a + b + c + d) ≤ 1 :=
    fun ha hb hc hd => div_le_one_of_le₀ (by linarith) (by positivity)
  unfold spread
  rw [hN]
  have hN' := hN ▸ h₀
  refine spread_sum hκ ?_ ?_ ?_ hδ hδ' (by positivity) (by positivity) (by positivity)
    (hle hp hq hr hs) (by positivity) (hle hp' hq' hr' hs') ?_ ?_ ?_ (fun h₃ => ?_) fun h₃ => ?_
  · rwa [le_div_iff₀ hN', ← hN]
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hN', sub_mul, ← hN]
    linarith
  · rwa [abs_div, abs_of_nonneg (sq_nonneg (p + q + r + s + _)), div_le_iff₀ (by positivity), ← hN]
  · rw [mul_div_cancel_of_imp', mul_div_cancel_of_imp', mul_div_cancel_of_imp']
    · ring
    all_goals intro; linarith
  · rw [mul_div_cancel_of_imp', mul_div_cancel_of_imp', mul_div_cancel_of_imp']
    · ring
    all_goals intro; linarith
  · rw [mean_mul_mean_add hp hq hr hs, mean_mul_mean_add hp' hq' hr' hs', ← hN,
      mean_mul_mean_add (add_nonneg hp hp') (add_nonneg hq hq') (add_nonneg hr hr')
        (add_nonneg hs hs')]
  · rw [← hN]
    exact sub_mul_eq h₃ h₀.ne' (by linear_combination h)
  · rw [← hN]
    exact sub_mul_eq h₃ h₀.ne' (by linear_combination -h)

/-- If `ρ` is the mean of the first bit, then `spread` is at most `δ` times the total weight. -/
theorem spread_self_le {δ : ℝ} (κ : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hδ : 0 ≤ δ) : spread κ δ ((r + s) / (p + q + r + s)) p q r s ≤ δ * (p + q + r + s) := by
  unfold spread
  rw [sub_self, mul_comm δ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_nonneg hδ (sq_nonneg (1 - 2 * ((q + s) / (p + q + r + s))))
  linarith [sq_nonneg ((p * s - q * r) / (p + q + r + s) ^ 2)]

/-- The bound for the share of the samples for which the second bit never becomes known while the
first is open; `ω` bounds the dependence of the two bits. -/
noncomputable def openBound (κ δ η ρ p q r s ω : ℝ) : ℝ :=
  8 / (κ ^ 2 * η ^ 2) * (spread κ δ ρ p q r s + ω / 4) + ω / (8 * δ ^ 2) + κ * (p + q + r + s)

/-- If `ρ` is the mean of the first bit, then `openBound` is bounded by multiples of the total
weight and of `ω`. -/
theorem openBound_self_le {κ δ η ω : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hδ : 0 ≤ δ) : openBound κ δ η ((r + s) / (p + q + r + s)) p q r s ω ≤
      (8 * δ / (κ ^ 2 * η ^ 2) + κ) * (p + q + r + s) +
        (2 / (κ ^ 2 * η ^ 2) + 1 / (8 * δ ^ 2)) * ω := by
  have h := mul_le_mul_of_nonneg_left (add_le_add_left (spread_self_le κ hp hq hr hs hδ) (ω / 4))
    (by positivity : 0 ≤ 8 / (κ ^ 2 * η ^ 2))
  refine (add_le_add_left (add_le_add_left h _) _).trans_eq ?_
  ring

/-- The second bit is known up to the error `κ`, and the first is open. -/
def IsHalfKnown (κ η p q r s : ℝ) : Prop :=
  (q + s ≤ κ * (p + q + r + s) ∨ p + r ≤ κ * (p + q + r + s)) ∧
    η / 2 * (p + q + r + s) ≤ r + s ∧ η / 2 * (p + q + r + s) ≤ p + q

/-- The distance of the mean of the first bit from `ρ` is bounded by `spread` and `ω`. -/
theorem le_spread {κ δ ρ ω : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hω : 2 * defect p q r s ≤ ω) :
    (p + q + r + s) * (κ ^ 2 / 2 * ((r + s) / (p + q + r + s) - ρ) ^ 2) ≤
      spread κ δ ρ p q r s + ω / 4 := by
  have hω₀ : 0 ≤ ω := (mul_nonneg two_pos.le (defect_nonneg hp hq hr hs)).trans hω
  rcases (show 0 ≤ p + q + r + s by positivity).eq_or_lt with h₀ | h₀
  · rw [spread, ← h₀, zero_mul, zero_mul]
    linarith
  have h₁ : (p + q + r + s) * (2 * ((p * s - q * r) / (p + q + r + s) ^ 2) ^ 2) ≤ ω / 4 := by
    have h₂ := (sq_le_defect hp hq hr hs).trans
      (mul_le_mul_of_nonneg_left (show defect p q r s ≤ ω / 2 by linarith) (by positivity))
    rw [show (p + q + r + s) * (2 * ((p * s - q * r) / (p + q + r + s) ^ 2) ^ 2) =
      2 * (p * s - q * r) ^ 2 / (p + q + r + s) ^ 3 by field_simp, div_le_iff₀ (by positivity)]
    linarith
  have h₃ : 0 ≤ (p + q + r + s) *
      (4 * δ * ((q + s) / (p + q + r + s) * (1 - (q + s) / (p + q + r + s)))) := by
    have : (q + s) / (p + q + r + s) ≤ 1 := div_le_one_of_le₀ (by linarith) h₀.le
    have := sub_nonneg.2 this
    positivity
  rw [spread]
  linarith

section OpenBound

variable {κ δ η ρ β ω : ℝ}

/-- The bound at a node where the second bit is known, or is not going to be known. -/
theorem le_openBound (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hκ : 0 < κ) (hδ : 0 < δ)
    (hη : 0 < η) (hρ : η ≤ ρ) (hρ' : ρ ≤ 1 - η) (hω : 2 * defect p q r s ≤ ω)
    (hβ : β ≤ p + q + r + s) (h : IsHalfKnown κ η p q r s → β ≤ κ * (p + q + r + s))
    (h' : κ * (p + q + r + s) < q + s → κ * (p + q + r + s) < p + r →
      η / 2 * (p + q + r + s) ≤ r + s → η / 2 * (p + q + r + s) ≤ p + q →
      |p * s - q * r| ≤ δ * (p + q + r + s) ^ 2 → β ≤ openBound κ δ η ρ p q r s ω) :
    β ≤ openBound κ δ η ρ p q r s ω := by
  have hω₀ : 0 ≤ ω := (mul_nonneg two_pos.le (defect_nonneg hp hq hr hs)).trans hω
  have hs₀ := le_spread (κ := κ) (ρ := ρ) hp hq hr hs hδ.le hω
  have hn : 0 ≤ p + q + r + s := by positivity
  have hs₁ : 0 ≤ spread κ δ ρ p q r s + ω / 4 := le_trans (by positivity) hs₀
  have t₁ : 0 ≤ 8 / (κ ^ 2 * η ^ 2) * (spread κ δ ρ p q r s + ω / 4) := by positivity
  have t₂ : 0 ≤ ω / (8 * δ ^ 2) := by positivity
  have t₃ : 0 ≤ κ * (p + q + r + s) := by positivity
  have far : η ^ 2 / 4 ≤ ((r + s) / (p + q + r + s) - ρ) ^ 2 →
      β ≤ openBound κ δ η ρ p q r s ω := fun h₁ => by
    have h₂ : p + q + r + s ≤ 8 / (κ ^ 2 * η ^ 2) * (spread κ δ ρ p q r s + ω / 4) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ κ ^ 2 / 2)) hn
      linarith
    unfold openBound
    linarith
  rcases hn.eq_or_lt with h₀ | h₀
  · unfold openBound
    linarith
  by_cases h₁ : η / 2 * (p + q + r + s) ≤ r + s
  · by_cases h₂ : η / 2 * (p + q + r + s) ≤ p + q
    · by_cases h₃ : q + s ≤ κ * (p + q + r + s) ∨ p + r ≤ κ * (p + q + r + s)
      · have := h ⟨h₃, h₁, h₂⟩
        unfold openBound
        linarith
      · push Not at h₃
        by_cases h₄ : |p * s - q * r| ≤ δ * (p + q + r + s) ^ 2
        · exact h' h₃.1 h₃.2 h₁ h₂ h₄
        · have h₅ : p + q + r + s ≤ ω / (8 * δ ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have h₆ : (δ * (p + q + r + s) ^ 2) ^ 2 ≤ (p * s - q * r) ^ 2 := by
              rw [← sq_abs (p * s - q * r)]
              exact pow_le_pow_left₀ (by positivity) (not_le.1 h₄).le 2
            have h₇ := (sq_le_defect hp hq hr hs).trans
              (mul_le_mul_of_nonneg_left (show defect p q r s ≤ ω / 2 by linarith) (by positivity))
            refine le_of_mul_le_mul_left ?_ (pow_pos h₀ 3)
            linarith
          unfold openBound
          linarith
    · refine far ?_
      have h₃ : η / 2 ≤ (r + s) / (p + q + r + s) - ρ := by
        rw [le_sub_iff_add_le, le_div_iff₀ h₀]
        have := mul_le_mul_of_nonneg_right hρ' hn
        linarith
      linarith [pow_le_pow_left₀ (by positivity) h₃ 2]
  · refine far ?_
    have h₃ : η / 2 ≤ ρ - (r + s) / (p + q + r + s) := by
      rw [le_sub_comm, div_le_iff₀ h₀]
      have := mul_le_mul_of_nonneg_right hρ hn
      linarith
    linarith [pow_le_pow_left₀ (by positivity) h₃ 2]

/-- The bound at the last node, where the sum of the two bits determines them. -/
theorem le_openBound_leaf (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hκ : 0 < κ)
    (hδ : 0 < δ) (hη : 0 < η) (hρ : η ≤ ρ) (hρ' : ρ ≤ 1 - η) (hδ' : 4 * δ ≤ 1)
    (hδη : 4 * δ ≤ η * κ) (hω : ω = 2 * (√(p * s) + √(q * r))) (hβ : β ≤ p + q + r + s)
    (h : IsHalfKnown κ η p q r s → β ≤ κ * (p + q + r + s)) :
    β ≤ openBound κ δ η ρ p q r s ω := by
  have hω' : 2 * defect p q r s ≤ ω := by linarith [defect_le hp hq hr hs]
  refine le_openBound hp hq hr hs hκ hδ hη hρ hρ' hω' hβ h fun h₁ h₂ h₃ h₄ h₅ => ?_
  have hn : 0 < p + q + r + s := by
    by_contra h₀
    have h₀' : p + q + r + s = 0 := le_antisymm (not_lt.1 h₀) (by positivity)
    rw [h₀', mul_zero] at h₁
    linarith
  have key : ∀ {x a b : ℝ}, κ * (p + q + r + s) < a → η / 2 * (p + q + r + s) ≤ b →
      b * a - δ * (p + q + r + s) ^ 2 ≤ x * (p + q + r + s) → η * κ / 4 * (p + q + r + s) ≤ x := by
    intro x a b ha hb hx
    refine le_of_mul_le_mul_right (le_trans ?_ hx) hn
    have e₁ := mul_le_mul hb ha.le (by positivity) (le_trans (by positivity) hb)
    have e₂ := mul_le_mul_of_nonneg_right hδη (sq_nonneg (p + q + r + s))
    linarith
  obtain ⟨h₆, h₇⟩ := abs_le.1 h₅
  have hp₁ := key h₂ h₄ (x := p) (by linarith)
  have hq₁ := key h₁ h₄ (x := q) (by linarith)
  have hr₁ := key h₂ h₃ (x := r) (by linarith)
  have hs₁ := key h₁ h₃ (x := s) (by linarith)
  have hroot : ∀ {x y : ℝ}, η * κ / 4 * (p + q + r + s) ≤ x → η * κ / 4 * (p + q + r + s) ≤ y →
      η * κ / 4 * (p + q + r + s) ≤ √(x * y) := fun hx hy => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx)
  have hω₁ : p + q + r + s ≤ ω / (8 * δ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have e₁ := hroot hp₁ hs₁
    have e₂ := hroot hq₁ hr₁
    have e₃ : 8 * δ ^ 2 ≤ η * κ := by linarith [mul_le_mul_of_nonneg_left hδ' hδ.le]
    linarith [mul_le_mul_of_nonneg_left e₃ hn.le]
  have hs₀ := le_spread (κ := κ) (ρ := ρ) hp hq hr hs hδ.le hω'
  have hs₁ : 0 ≤ spread κ δ ρ p q r s + ω / 4 := le_trans (by positivity) hs₀
  have t₁ : 0 ≤ 8 / (κ ^ 2 * η ^ 2) * (spread κ δ ρ p q r s + ω / 4) := by positivity
  have t₂ : 0 ≤ κ * (p + q + r + s) := by positivity
  unfold openBound
  linarith

/-- The bound is inherited along the splittings. -/
theorem le_openBound_add {β' ω' β₀ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp' : 0 ≤ p') (hq' : 0 ≤ q') (hr' : 0 ≤ r') (hs' : 0 ≤ s')
    (h : p * s' + q * r' = p' * s + q' * r) (hκ : 0 < κ) (hδ : 0 < δ) (hη : 0 < η) (hρ : η ≤ ρ)
    (hρ' : ρ ≤ 1 - η) (hδ' : 4 * δ ≤ 1) (hδκ : 4 * δ ≤ κ ^ 2) (hω : 2 * defect p q r s ≤ ω)
    (hω' : 2 * defect p' q' r' s' ≤ ω') (hβ : β ≤ openBound κ δ η ρ p q r s ω)
    (hβ' : β' ≤ openBound κ δ η ρ p' q' r' s' ω') (hβ₀ : β₀ ≤ β + β')
    (hβ₁ : β₀ ≤ p + p' + (q + q') + (r + r') + (s + s'))
    (hk : IsHalfKnown κ η (p + p') (q + q') (r + r') (s + s') →
      β₀ ≤ κ * (p + p' + (q + q') + (r + r') + (s + s'))) :
    β₀ ≤ openBound κ δ η ρ (p + p') (q + q') (r + r') (s + s') (ω + ω') := by
  refine le_openBound (add_nonneg hp hp') (add_nonneg hq hq') (add_nonneg hr hr')
    (add_nonneg hs hs') hκ hδ hη hρ hρ' ?_ hβ₁ hk fun h₁ h₂ h₃ h₄ h₅ => ?_
  · linarith [defect_add_le hp hq hr hs hp' hq' hr' hs' h]
  · have := spread_add_le (ρ := ρ) hp hq hr hs hp' hq' hr' hs' h hκ.le hδκ hδ' h₁.le h₂.le h₅
    refine hβ₀.trans ((add_le_add hβ hβ').trans ?_)
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 8 / (κ ^ 2 * η ^ 2))
    unfold openBound
    rw [add_div ω ω' (8 * δ ^ 2)]
    linarith

end OpenBound

end ComparisonTheorems.RandomBond
