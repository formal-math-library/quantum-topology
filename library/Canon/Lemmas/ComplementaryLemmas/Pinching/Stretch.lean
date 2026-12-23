/-
Stretching the large heights over the sides of a polygon.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Stretching

The heights `a`, `b`, `c` of a point over the sides of an ideal triangle satisfy
`a b + b c + c a = 1`. For an ideal quadrilateral with a short arc between two opposite sides, the
heights over these and over one of the other two sides satisfy a similar equation with an error
term. Stretching the part of the heights above a small number `σ` by a common factor relates the
solutions of the two equations, and leaves the heights below `σ` as they are.

## Main definitions and results

* `Pinching.exists_continuousOn_root`: the root of a strictly increasing function depends
  continuously on parameters.
* `Pinching.stretch`.
* `Pinching.exists_shrink`, `Pinching.exists_stretch`: the factors.
-/

open Set Filter Topology

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The root of a strictly increasing function depends continuously on parameters. -/
theorem exists_continuousOn_root {α : Type*} [TopologicalSpace α] {s : Set α} {F : α → ℝ → ℝ}
    {l u : ℝ} (hlu : l ≤ u) (hF : ∀ t ∈ Icc l u, ContinuousOn (fun a => F a t) s)
    (hF' : ∀ a ∈ s, ContinuousOn (F a) (Icc l u)) (hmono : ∀ a ∈ s, StrictMonoOn (F a) (Icc l u))
    (hl : ∀ a ∈ s, F a l ≤ 0) (hu : ∀ a ∈ s, 0 ≤ F a u) :
    ∃ r : α → ℝ, ContinuousOn r s ∧
      ∀ a ∈ s, r a ∈ Icc l u ∧ ∀ t ∈ Icc l u, F a t = 0 ↔ t = r a := by
  classical
  have hr : ∀ a, ∃ r, a ∈ s → r ∈ Icc l u ∧ F a r = 0 := fun a => by
    by_cases ha : a ∈ s
    · obtain ⟨r, hr, h⟩ := intermediate_value_Icc hlu (hF' a ha) ⟨hl a ha, hu a ha⟩
      exact ⟨r, fun _ => ⟨hr, h⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose r hr using hr
  refine ⟨r, fun a ha => tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩, fun a ha =>
    ⟨(hr a ha).1, fun t ht =>
      ⟨fun h => (hmono a ha).injOn ht (hr a ha).1 (h.trans (hr a ha).2.symm),
        fun h => h ▸ (hr a ha).2⟩⟩⟩
  · rcases lt_or_ge t l with h | h
    · filter_upwards [self_mem_nhdsWithin] with b hb using h.trans_le (hr b hb).1.1
    have ht' : t ∈ Icc l u := ⟨h, ht.le.trans (hr a ha).1.2⟩
    have h1 : F a t < 0 := (hr a ha).2 ▸ hmono a ha ht' (hr a ha).1 ht
    filter_upwards [self_mem_nhdsWithin, (hF t ht' a ha).eventually (gt_mem_nhds h1)] with b hb h2
    refine not_le.1 fun h3 => not_le.2 h2 ?_
    rw [← (hr b hb).2]
    exact (hmono b hb).monotoneOn (hr b hb).1 ht' h3
  · rcases lt_or_ge u t with h | h
    · filter_upwards [self_mem_nhdsWithin] with b hb using (hr b hb).1.2.trans_lt h
    have ht' : t ∈ Icc l u := ⟨(hr a ha).1.1.trans ht.le, h⟩
    have h1 : 0 < F a t := (hr a ha).2 ▸ hmono a ha (hr a ha).1 ht' ht
    filter_upwards [self_mem_nhdsWithin, (hF t ht' a ha).eventually (lt_mem_nhds h1)] with b hb h2
    refine not_le.1 fun h3 => not_le.2 h2 ?_
    rw [← (hr b hb).2]
    exact (hmono b hb).monotoneOn ht' (hr b hb).1 h3

/-- Stretching the part of a number above `σ` by a factor. -/
def stretch (σ μ t : ℝ) : ℝ := min t σ + μ * max (t - σ) 0

variable {σ μ ν t : ℝ}

/-- The two parts of a number. -/
theorem min_add_max (σ t : ℝ) : min t σ + max (t - σ) 0 = t := by
  rcases le_total t σ with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [min_eq_right h, max_eq_left (by linarith), add_sub_cancel]

/-- The factor one does nothing. -/
@[simp] theorem stretch_one : stretch σ 1 t = t := by
  rw [stretch, one_mul, min_add_max]

/-- The numbers up to `σ` are not moved. -/
theorem stretch_of_le (h : t ≤ σ) : stretch σ μ t = t := by
  rw [stretch, min_eq_left h, max_eq_right (by linarith), mul_zero, add_zero]

/-- The numbers from `σ` on are stretched. -/
theorem stretch_of_ge (h : σ ≤ t) : stretch σ μ t = σ + μ * (t - σ) := by
  rw [stretch, min_eq_right h, max_eq_left (by linarith)]

/-- Stretching twice. -/
theorem stretch_stretch (hμ : 0 ≤ μ) : stretch σ ν (stretch σ μ t) = stretch σ (ν * μ) t := by
  rcases le_total t σ with h | h
  · rw [stretch_of_le h, stretch_of_le h, stretch_of_le h]
  · have h1 : σ ≤ σ + μ * (t - σ) := le_add_of_nonneg_right (mul_nonneg hμ (by linarith))
    rw [stretch_of_ge h, stretch_of_ge h1, stretch_of_ge h]
    ring

/-- Stretching depends continuously on the factor and the number. -/
theorem Continuous.stretch {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => stretch σ (f x) (g x) := by
  unfold Pinching.stretch
  fun_prop

/-- Stretching keeps the numbers up to `σ`. -/
theorem stretch_le_iff (hμ : 0 < μ) : stretch σ μ t ≤ σ ↔ t ≤ σ := by
  rcases le_total t σ with h | h
  · rw [stretch_of_le h]
  · rw [stretch_of_ge h, add_le_iff_nonpos_right, mul_nonpos_iff_pos_imp_nonpos]
    constructor
    · rintro ⟨h1, -⟩
      linarith [h1 hμ]
    · intro h1
      exact ⟨fun _ => by linarith, fun h2 => by linarith⟩

/-- Stretching a nonnegative number. -/
theorem stretch_nonneg (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (ht : 0 ≤ t) : 0 ≤ stretch σ μ t :=
  add_nonneg (le_min ht hσ) (mul_nonneg hμ (le_max_right _ _))

/-- The sum of the products of two of three numbers. -/
def pairSum (a b c : ℝ) : ℝ := a * b + b * c + c * a

/-- Stretching three numbers increases the sum of their products, with a lower bound. -/
theorem le_pairSum_stretch_sub {a b c : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hμ : 1 / 2 ≤ μ) (hμν : μ ≤ ν) :
    (ν - μ) * (pairSum a b c - 3 * σ ^ 2) ≤
      pairSum (stretch σ ν a) (stretch σ ν b) (stretch σ ν c) -
        pairSum (stretch σ μ a) (stretch σ μ b) (stretch σ μ c) := by
  have split : ∀ t : ℝ, 0 ≤ t → ∃ m n, t = m + n ∧ 0 ≤ m ∧ m ≤ σ ∧ 0 ≤ n ∧
      ∀ μ, stretch σ μ t = m + μ * n := fun t ht =>
    ⟨min t σ, max (t - σ) 0, (min_add_max σ t).symm, le_min ht hσ, min_le_right _ _,
      le_max_right _ _, fun _ => rfl⟩
  obtain ⟨m₁, n₁, rfl, hm₁, hs₁, hn₁, h₁⟩ := split a ha
  obtain ⟨m₂, n₂, rfl, hm₂, hs₂, hn₂, h₂⟩ := split b hb
  obtain ⟨m₃, n₃, rfl, hm₃, hs₃, hn₃, h₃⟩ := split c hc
  simp only [h₁, h₂, h₃, pairSum]
  have hA : 0 ≤ n₁ * n₂ + n₂ * n₃ + n₃ * n₁ := by positivity
  have hm : m₁ * m₂ + m₂ * m₃ + m₃ * m₁ ≤ 3 * σ ^ 2 := by
    nlinarith [mul_le_mul hs₁ hs₂ hm₂ hσ, mul_le_mul hs₂ hs₃ hm₃ hσ, mul_le_mul hs₃ hs₁ hm₁ hσ]
  have key : (m₁ + n₁) * (m₂ + n₂) + (m₂ + n₂) * (m₃ + n₃) + (m₃ + n₃) * (m₁ + n₁) - 3 * σ ^ 2 ≤
      (m₁ * (n₂ + n₃) + m₂ * (n₁ + n₃) + m₃ * (n₁ + n₂)) +
        (μ + ν) * (n₁ * n₂ + n₂ * n₃ + n₃ * n₁) := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ μ + ν by linarith) hA]
  have := mul_le_mul_of_nonneg_left key (sub_nonneg.2 hμν)
  linarith

/-- The heights over three sides of an ideal quadrilateral, on one side of a short arc between the
first and the third side, for the points that are not close to both ends of the arc. -/
def farPart (σ k : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ (σ ≤ p.1 ∨ σ ≤ p.2.2) ∧
    2 * k * p.2.1 ≤ p.1 + p.2.2 ∧ pairSum p.1 p.2.1 p.2.2 = 1 + k + k * p.2.1 ^ 2}

/-- The middle height is bounded. -/
theorem mul_le_of_mem_farPart {k : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ farPart σ k) : pairSum p.1 p.2.1 p.2.2 ≤ 2 * (1 + k) ∧ σ * p.2.1 ≤ 2 * (1 + k) := by
  obtain ⟨ha, hb, hc, h, hh, he⟩ := hp
  have h1 : k * p.2.1 ^ 2 ≤ 1 + k := by
    have := mul_le_mul_of_nonneg_right hh hb
    rw [pairSum] at he
    nlinarith [mul_nonneg hc ha]
  refine ⟨by linarith, ?_⟩
  have h2 : σ ≤ p.1 + p.2.2 := by rcases h with h | h <;> linarith
  have := mul_le_mul_of_nonneg_right h2 hb
  rw [pairSum] at he
  nlinarith [mul_nonneg hc ha]

/-- **Shrinking** the heights in the quadrilateral gives heights in the triangle. -/
theorem exists_shrink {k : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) (hk : 0 ≤ k)
    (hk' : 100 * k ≤ σ ^ 2) : ∃ r : ℝ × ℝ × ℝ → ℝ, ContinuousOn r (farPart σ k) ∧
      ∀ p ∈ farPart σ k, r p ∈ Icc (1 / 2) 1 ∧ ∀ t ∈ Icc (1 / 2) 1,
        pairSum (stretch σ t p.1) (stretch σ t p.2.1) (stretch σ t p.2.2) = 1 ↔ t = r p := by
  have hσ2 : σ ^ 2 ≤ 1 / 16 := by nlinarith
  refine (exists_continuousOn_root (s := farPart σ k)
    (F := fun p t => pairSum (stretch σ t p.1) (stretch σ t p.2.1) (stretch σ t p.2.2) - 1)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (fun t _ => by
      unfold stretch pairSum
      fun_prop) (fun p _ => by
      unfold stretch pairSum
      fun_prop) (fun p hp t ht u hu htu => ?_) (fun p hp => ?_) fun p hp => ?_).imp fun r h =>
    ⟨h.1, fun p hp => ⟨(h.2 p hp).1, fun t ht => sub_eq_zero.symm.trans ((h.2 p hp).2 t ht)⟩⟩
  · obtain ⟨ha, hb, hc, -, -, he⟩ := hp
    have := le_pairSum_stretch_sub hσ.le ha hb hc ht.1 htu.le
    have h1 : 0 < pairSum p.1 p.2.1 p.2.2 - 3 * σ ^ 2 := by
      nlinarith [mul_nonneg hk (sq_nonneg p.2.1)]
    have := mul_pos (sub_pos.2 htu) h1
    dsimp only
    linarith
  · have hb' := (mul_le_of_mem_farPart hp).2
    obtain ⟨ha, hb, hc, -, -, he⟩ := hp
    have h1 := le_pairSum_stretch_sub hσ.le ha hb hc le_rfl (by norm_num : (1 / 2 : ℝ) ≤ 1)
    simp only [stretch_one] at h1
    have h2 : k * p.2.1 ^ 2 ≤ 1 / 10 := by
      have h3 : (σ * p.2.1) ^ 2 ≤ (2 * (1 + k)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hσ.le hb) hb' 2
      nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg p.2.1)]
    linarith
  · obtain ⟨ha, hb, hc, -, -, he⟩ := hp
    rw [stretch_one, stretch_one, stretch_one, he]
    linarith [mul_nonneg hk (sq_nonneg p.2.1)]

/-- The heights over the sides of an ideal triangle, for the points that are not close to both the
first and the third side. -/
def triangleFarPart (σ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ (σ ≤ p.1 ∨ σ ≤ p.2.2) ∧ pairSum p.1 p.2.1 p.2.2 = 1}

/-- **Stretching** the heights in the triangle gives heights in the quadrilateral. -/
theorem exists_stretch {k : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) (hk : 0 ≤ k)
    (hk' : 100 * k ≤ σ ^ 2) : ∃ r : ℝ × ℝ × ℝ → ℝ, ContinuousOn r (triangleFarPart σ) ∧
      ∀ p ∈ triangleFarPart σ, r p ∈ Icc 1 2 ∧ ∀ t ∈ Icc 1 2,
        pairSum (stretch σ t p.1) (stretch σ t p.2.1) (stretch σ t p.2.2) =
          1 + k + k * stretch σ t p.2.1 ^ 2 ↔ t = r p := by
  have hσ2 : σ ^ 2 ≤ 1 / 16 := by nlinarith
  have small : ∀ p ∈ triangleFarPart σ, k * p.2.1 ^ 2 ≤ 1 / 100 := fun p hp => by
    obtain ⟨ha, hb, hc, h, he⟩ := hp
    have h1 : σ ≤ p.1 + p.2.2 := by rcases h with h | h <;> linarith
    have h2 : σ * p.2.1 ≤ 1 := by
      rw [pairSum] at he
      nlinarith [mul_nonneg hc ha, mul_le_mul_of_nonneg_right h1 hb]
    have h3 : (σ * p.2.1) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hσ.le hb) h2
    nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg p.2.1)]
  have square : ∀ b t u : ℝ, 0 ≤ b → 1 ≤ t → t ≤ u → u ≤ 2 →
      stretch σ u b ^ 2 - stretch σ t b ^ 2 ≤ (u - t) * (4 * b ^ 2) := fun b t u hb ht htu hu => by
    have hn : max (b - σ) 0 ≤ b := max_le (by linarith) hb
    have hn0 : 0 ≤ max (b - σ) 0 := le_max_right _ _
    have hmn := min_add_max σ b
    have hm0 : 0 ≤ min b σ := le_min hb hσ.le
    rw [stretch, stretch]
    have h1 : (2 * min b σ + (u + t) * max (b - σ) 0) ≤ 4 * b := by nlinarith
    have h2 : max (b - σ) 0 * (2 * min b σ + (u + t) * max (b - σ) 0) ≤ b * (4 * b) :=
      mul_le_mul hn h1 (add_nonneg (mul_nonneg zero_le_two hm0)
        (mul_nonneg (by linarith) hn0)) hb
    have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 htu)
    linarith
  refine (exists_continuousOn_root (s := triangleFarPart σ)
    (F := fun p t => pairSum (stretch σ t p.1) (stretch σ t p.2.1) (stretch σ t p.2.2) -
      (1 + k + k * stretch σ t p.2.1 ^ 2))
    (by norm_num : (1 : ℝ) ≤ 2) (fun t _ => by
      unfold stretch pairSum
      fun_prop) (fun p _ => by
      unfold stretch pairSum
      fun_prop) (fun p hp t ht u hu htu => ?_) (fun p hp => ?_) fun p hp => ?_).imp fun r h =>
    ⟨h.1, fun p hp => ⟨(h.2 p hp).1, fun t ht => sub_eq_zero.symm.trans ((h.2 p hp).2 t ht)⟩⟩
  · have hs := small p hp
    obtain ⟨ha, hb, hc, -, he⟩ := hp
    have h1 := le_pairSum_stretch_sub hσ.le ha hb hc (by linarith [ht.1]) htu.le
    have h2 := mul_le_mul_of_nonneg_left (square p.2.1 t u hb ht.1 htu.le hu.2) hk
    have h3 : 0 < (u - t) * (pairSum p.1 p.2.1 p.2.2 - 3 * σ ^ 2 - 4 * (k * p.2.1 ^ 2)) :=
      mul_pos (sub_pos.2 htu) (by linarith)
    dsimp only
    linarith
  · obtain ⟨-, -, -, -, he⟩ := hp
    rw [stretch_one, stretch_one, stretch_one, he]
    linarith [mul_nonneg hk (sq_nonneg p.2.1)]
  · have hs := small p hp
    obtain ⟨ha, hb, hc, -, he⟩ := hp
    have h1 := le_pairSum_stretch_sub hσ.le ha hb hc (by norm_num : (1 / 2 : ℝ) ≤ 1) one_le_two
    have h2 := mul_le_mul_of_nonneg_left (square p.2.1 1 2 hb le_rfl one_le_two le_rfl) hk
    simp only [stretch_one] at h1 h2
    linarith

/-- Stretching three numbers by the same factor. -/
def stretchAll (σ μ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (stretch σ μ p.1, stretch σ μ p.2.1, stretch σ μ p.2.2)

/-- Stretching three numbers twice. -/
theorem stretchAll_stretchAll (hμ : 0 ≤ μ) (p : ℝ × ℝ × ℝ) :
    stretchAll σ ν (stretchAll σ μ p) = stretchAll σ (ν * μ) p := by
  simp only [stretchAll, stretch_stretch hμ]

/-- Stretching back. -/
theorem stretchAll_inv_stretchAll (hμ : 0 < μ) (p : ℝ × ℝ × ℝ) :
    stretchAll σ μ⁻¹ (stretchAll σ μ p) = p := by
  rw [stretchAll_stretchAll hμ.le, inv_mul_cancel₀ hμ.ne']
  simp only [stretchAll, stretch_one]

/-- Stretching keeps the numbers from `σ` on. -/
theorem le_stretch (hμ : 0 ≤ μ) (ht : σ ≤ t) : σ ≤ stretch σ μ t := by
  rw [stretch_of_ge ht]
  exact le_add_of_nonneg_right (mul_nonneg hμ (by linarith))

/-- **The correspondence between the quadrilateral and the triangle**, away from the short arc:
shrinking and stretching by factors that depend continuously on the point are inverse to each
other. -/
theorem exists_factors {k : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) (hk : 0 ≤ k)
    (hk' : 100 * k ≤ σ ^ 2) : ∃ r s : ℝ × ℝ × ℝ → ℝ,
      ContinuousOn r (farPart σ k) ∧ ContinuousOn s (triangleFarPart σ) ∧
      (∀ p ∈ farPart σ k, r p ∈ Icc (1 / 2) 1 ∧ stretchAll σ (r p) p ∈ triangleFarPart σ ∧
        s (stretchAll σ (r p) p) = (r p)⁻¹) ∧
      ∀ q ∈ triangleFarPart σ, s q ∈ Icc 1 2 ∧ stretchAll σ (s q) q ∈ farPart σ k ∧
        r (stretchAll σ (s q) q) = (s q)⁻¹ := by
  obtain ⟨r, hr, hr'⟩ := exists_shrink hσ hσ' hk hk'
  obtain ⟨s, hs, hs'⟩ := exists_stretch hσ hσ' hk hk'
  have inv1 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, t⁻¹ ∈ Icc (1 : ℝ) 2 := fun t ht => by
    have h0 : 0 < t := by linarith [ht.1]
    refine ⟨(one_le_inv₀ h0).2 ht.2, ?_⟩
    rw [inv_le_comm₀ h0 two_pos]
    linarith [ht.1]
  have inv2 : ∀ t ∈ Icc (1 : ℝ) 2, t⁻¹ ∈ Icc (1 / 2 : ℝ) 1 := fun t ht => by
    have h0 : 0 < t := by linarith [ht.1]
    refine ⟨?_, inv_le_one_of_one_le₀ ht.1⟩
    rw [one_div]
    exact inv_anti₀ h0 ht.2
  have hrT : ∀ p ∈ farPart σ k, stretchAll σ (r p) p ∈ triangleFarPart σ := fun p hp => by
    have h0 : 0 ≤ r p := by linarith [(hr' p hp).1.1]
    exact ⟨stretch_nonneg hσ.le h0 hp.1, stretch_nonneg hσ.le h0 hp.2.1,
      stretch_nonneg hσ.le h0 hp.2.2.1, hp.2.2.2.1.imp (le_stretch h0) (le_stretch h0),
      ((hr' p hp).2 _ (hr' p hp).1).2 rfl⟩
  have hsF : ∀ q ∈ triangleFarPart σ, stretchAll σ (s q) q ∈ farPart σ k := fun q hq => by
    obtain ⟨h1, h2⟩ := (hs' q hq).1
    have h0 : 0 ≤ s q := by linarith
    have ha := stretch_nonneg hσ.le h0 hq.1
    have hb := stretch_nonneg hσ.le h0 hq.2.1
    have hc := stretch_nonneg hσ.le h0 hq.2.2.1
    have hfar : σ ≤ stretch σ (s q) q.1 ∨ σ ≤ stretch σ (s q) q.2.2 :=
      hq.2.2.2.1.imp (le_stretch h0) (le_stretch h0)
    refine ⟨ha, hb, hc, hfar, ?_, ((hs' q hq).2 _ (hs' q hq).1).2 rfl⟩
    have hb2 : stretch σ (s q) q.2.1 ≤ 2 * q.2.1 := by
      have hn : 0 ≤ max (q.2.1 - σ) 0 := le_max_right _ _
      have hm : 0 ≤ min q.2.1 σ := le_min hq.2.1 hσ.le
      have := min_add_max σ q.2.1
      rw [stretch]
      nlinarith
    have hq1 : σ * q.2.1 ≤ 1 := by
      have h3 : σ ≤ q.1 + q.2.2 := by
        rcases hq.2.2.2.1 with h | h <;> linarith [hq.1, hq.2.2.1]
      have he := hq.2.2.2.2
      rw [pairSum] at he
      nlinarith [mul_nonneg hq.2.2.1 hq.1, mul_le_mul_of_nonneg_right h3 hq.2.1]
    have h4 : 2 * k * stretch σ (s q) q.2.1 ≤ σ := by
      have h5 : 100 * k * q.2.1 ≤ σ ^ 2 * q.2.1 := mul_le_mul_of_nonneg_right hk' hq.2.1
      have h6 : σ ^ 2 * q.2.1 ≤ σ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hb2 hk]
    show 2 * k * stretch σ (s q) q.2.1 ≤ stretch σ (s q) q.1 + stretch σ (s q) q.2.2
    rcases hfar with h | h <;> linarith
  refine ⟨r, s, hr, hs, fun p hp => ⟨(hr' p hp).1, hrT p hp, ?_⟩,
    fun q hq => ⟨(hs' q hq).1, hsF q hq, ?_⟩⟩
  · have h0 : 0 < r p := by linarith [(hr' p hp).1.1]
    refine (((hs' _ (hrT p hp)).2 _ (inv1 _ (hr' p hp).1)).1 ?_).symm
    have h1 := stretchAll_inv_stretchAll (σ := σ) h0 p
    have h2 := hp.2.2.2.2.2
    rw [← h1] at h2
    exact h2
  · have h0 : 0 < s q := by linarith [(hs' q hq).1.1]
    refine (((hr' _ (hsF q hq)).2 _ (inv2 _ (hs' q hq).1)).1 ?_).symm
    have h1 := stretchAll_inv_stretchAll (σ := σ) h0 q
    have h2 := hq.2.2.2.2
    rw [← h1] at h2
    exact h2

end ComplementaryLemmas.Pinching
