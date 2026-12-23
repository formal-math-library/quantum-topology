/-
Shrinking the heights hardly changes distances.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Stretch

/-!
# The distortion of the shrinking

For two points of the quadrilateral away from the short arc, with bounded heights, the quadratic
form that gives the distance changes under the shrinking by at most a constant times the parameter
`k` times the square of the difference of the heights.

## Main results

* `Pinching.exists_abs_pairSum_sub_le`.
-/

open Set

noncomputable section

namespace ComplementaryLemmas.Pinching

variable {σ : ℝ}

/-- The difference of two products of bounded numbers. -/
theorem abs_mul_sub_mul_le {x y x' y' R d : ℝ} (hx : |x| ≤ R) (hy' : |y'| ≤ R) (h1 : |x - x'| ≤ d)
    (h2 : |y - y'| ≤ d) : |x * y - x' * y'| ≤ 2 * R * d := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  rw [e]
  calc |x * (y - y') + (x - x') * y'| ≤ |x| * |y - y'| + |x - x'| * |y'| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ R * d + d * R := add_le_add (mul_le_mul hx h2 (abs_nonneg _) hR)
        (mul_le_mul h1 hy' (abs_nonneg _) ((abs_nonneg _).trans h1))
    _ = 2 * R * d := by ring

/-- Shrinking subtracts a multiple of the part above `σ`. -/
theorem stretch_eq_sub (σ t x : ℝ) : stretch σ t x = x - (1 - t) * max (x - σ) 0 := by
  have := min_add_max σ x
  rw [stretch]
  linarith

/-- The rate at which shrinking by `1 - δ` decreases the sum of the products. -/
def shrinkRate (σ δ a b c : ℝ) : ℝ :=
  a * max (b - σ) 0 + max (a - σ) 0 * b + (b * max (c - σ) 0 + max (b - σ) 0 * c) +
    (c * max (a - σ) 0 + max (c - σ) 0 * a) -
      δ * pairSum (max (a - σ) 0) (max (b - σ) 0) (max (c - σ) 0)

/-- The sum of products of three shrunk numbers. -/
theorem pairSum_stretch (σ t a b c : ℝ) :
    pairSum (stretch σ t a) (stretch σ t b) (stretch σ t c) =
      pairSum a b c - (1 - t) * shrinkRate σ (1 - t) a b c := by
  simp only [stretch_eq_sub, pairSum, shrinkRate]
  ring

/-- The part above `σ` of a number between `0` and `R`. -/
theorem abs_max_sub_le {x R : ℝ} (hσ : 0 ≤ σ) (hx : 0 ≤ x) (hR : x ≤ R) :
    |x| ≤ R ∧ |max (x - σ) 0| ≤ R := by
  refine ⟨by rwa [abs_of_nonneg hx], ?_⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) (by linarith)

/-- The part above `σ` does not increase distances. -/
theorem abs_max_sub_max_le {x x' d : ℝ} (h : |x - x'| ≤ d) :
    |max (x - σ) 0 - max (x' - σ) 0| ≤ d := by
  refine (abs_max_sub_max_le_abs (x - σ) (x' - σ) 0).trans ?_
  rwa [sub_sub_sub_cancel_right]

/-- The rate of the shrinking depends on the point in a Lipschitz way. -/
theorem abs_shrinkRate_sub_le {δ a b c a' b' c' R d : ℝ} (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (hR : a ≤ R ∧ b ≤ R ∧ c ≤ R) (hR' : a' ≤ R ∧ b' ≤ R ∧ c' ≤ R) (h1 : |a - a'| ≤ d)
    (h2 : |b - b'| ≤ d) (h3 : |c - c'| ≤ d) :
    |shrinkRate σ δ a b c - shrinkRate σ δ a' b' c'| ≤ 18 * R * d := by
  obtain ⟨a1, a2⟩ := abs_max_sub_le hσ ha hR.1
  obtain ⟨b1, b2⟩ := abs_max_sub_le hσ hb hR.2.1
  obtain ⟨c1, c2⟩ := abs_max_sub_le hσ hc hR.2.2
  obtain ⟨a1', a2'⟩ := abs_max_sub_le hσ ha' hR'.1
  obtain ⟨b1', b2'⟩ := abs_max_sub_le hσ hb' hR'.2.1
  obtain ⟨c1', c2'⟩ := abs_max_sub_le hσ hc' hR'.2.2
  have n1 := abs_max_sub_max_le (σ := σ) h1
  have n2 := abs_max_sub_max_le (σ := σ) h2
  have n3 := abs_max_sub_max_le (σ := σ) h3
  have p1 := abs_le.1 (abs_mul_sub_mul_le a1 b2' h1 n2)
  have p2 := abs_le.1 (abs_mul_sub_mul_le a2 b1' n1 h2)
  have p3 := abs_le.1 (abs_mul_sub_mul_le b1 c2' h2 n3)
  have p4 := abs_le.1 (abs_mul_sub_mul_le b2 c1' n2 h3)
  have p5 := abs_le.1 (abs_mul_sub_mul_le c1 a2' h3 n1)
  have p6 := abs_le.1 (abs_mul_sub_mul_le c2 a1' n3 h1)
  have q1 := abs_le.1 (abs_mul_sub_mul_le a2 b2' n1 n2)
  have q2 := abs_le.1 (abs_mul_sub_mul_le b2 c2' n2 n3)
  have q3 := abs_le.1 (abs_mul_sub_mul_le c2 a2' n3 n1)
  have hR0 : 0 ≤ 2 * R * d := by linarith [p1.1, p1.2]
  have q : |δ * (pairSum (max (a - σ) 0) (max (b - σ) 0) (max (c - σ) 0) -
      pairSum (max (a' - σ) 0) (max (b' - σ) 0) (max (c' - σ) 0))| ≤ 6 * R * d := by
    rw [abs_mul, abs_of_nonneg hδ]
    have : |pairSum (max (a - σ) 0) (max (b - σ) 0) (max (c - σ) 0) -
        pairSum (max (a' - σ) 0) (max (b' - σ) 0) (max (c' - σ) 0)| ≤ 6 * R * d := by
      rw [abs_le]
      simp only [pairSum]
      constructor <;> linarith
    calc _ ≤ 1 * (6 * R * d) := mul_le_mul hδ' this (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have q' := abs_le.1 q
  rw [abs_le]
  simp only [shrinkRate]
  constructor <;> linarith

/-- The shrinking factor is close to one. -/
theorem one_sub_le_of_mem_farPart {k R t : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) (hk : 0 ≤ k)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ farPart σ k) (hR : p.2.1 ≤ R) (ht : t ∈ Icc (1 / 2 : ℝ) 1)
    (h : pairSum (stretch σ t p.1) (stretch σ t p.2.1) (stretch σ t p.2.2) = 1) :
    1 - t ≤ 2 * k * (1 + R ^ 2) := by
  obtain ⟨ha, hb, hc, -, -, he⟩ := hp
  have h1 := le_pairSum_stretch_sub hσ.le ha hb hc ht.1 ht.2
  simp only [stretch_one] at h1
  rw [h, he] at h1
  have hσ2 : σ ^ 2 ≤ 1 / 16 := by nlinarith
  have h2 : p.2.1 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hb hR 2
  have h3 := mul_le_mul_of_nonneg_left h2 hk
  have h4 : 0 ≤ k * p.2.1 ^ 2 := mul_nonneg hk (sq_nonneg _)
  have h5 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have h6 : (1 - t) * (1 / 2) ≤ (1 - t) * (1 + k + k * p.2.1 ^ 2 - 3 * σ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) h5
  linarith

/-- The shrinking factor depends on the point in a Lipschitz way, with a small constant. -/
theorem factor_sub_le {k R d t t' : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) (hk : 0 ≤ k)
    {p p' : ℝ × ℝ × ℝ} (hp : p ∈ farPart σ k) (hp' : p' ∈ farPart σ k)
    (hR : p.1 ≤ R ∧ p.2.1 ≤ R ∧ p.2.2 ≤ R) (hR' : p'.1 ≤ R ∧ p'.2.1 ≤ R ∧ p'.2.2 ≤ R)
    (h1 : |p.1 - p'.1| ≤ d) (h2 : |p.2.1 - p'.2.1| ≤ d) (h3 : |p.2.2 - p'.2.2| ≤ d)
    (ht : t ∈ Icc (1 / 2 : ℝ) 1) (ht' : t' ∈ Icc (1 / 2 : ℝ) 1)
    (h : pairSum (stretch σ t p.1) (stretch σ t p.2.1) (stretch σ t p.2.2) = 1)
    (h' : pairSum (stretch σ t' p'.1) (stretch σ t' p'.2.1) (stretch σ t' p'.2.2) = 1) :
    t - t' ≤ k * d * (R * (76 + 72 * R ^ 2)) := by
  have hd : 0 ≤ d := (abs_nonneg _).trans h1
  have hδ := one_sub_le_of_mem_farPart hσ hσ' hk hp hR.2.1 ht h
  obtain ⟨ha, hb, hc, -, -, he⟩ := hp
  obtain ⟨ha', hb', hc', -, -, he'⟩ := hp'
  have hR0 : 0 ≤ R := ha.trans hR.1
  rcases le_total t t' with htt | htt
  · have : 0 ≤ k * d * (R * (76 + 72 * R ^ 2)) := by positivity
    linarith
  have hσ2 : σ ^ 2 ≤ 1 / 16 := by nlinarith
  have e1 := le_pairSum_stretch_sub hσ.le ha' hb' hc' ht'.1 htt
  rw [h', pairSum_stretch, he'] at e1
  rw [pairSum_stretch, he] at h
  have e2 := abs_le.1 (abs_shrinkRate_sub_le hσ.le (sub_nonneg.2 ht.2) (by linarith [ht.1])
    ha hb hc ha' hb' hc' hR hR' h1 h2 h3)
  have e3 := abs_le.1 (abs_mul_sub_mul_le (R := R) (by rw [abs_of_nonneg hb]; exact hR.2.1)
    (by rw [abs_of_nonneg hb']; exact hR'.2.1) h2 h2)
  have e4 : (1 - t) * (shrinkRate σ (1 - t) p.1 p.2.1 p.2.2 -
      shrinkRate σ (1 - t) p'.1 p'.2.1 p'.2.2) ≤ 2 * k * (1 + R ^ 2) * (18 * R * d) :=
    (mul_le_mul_of_nonneg_left e2.2 (sub_nonneg.2 ht.2)).trans
      (mul_le_mul_of_nonneg_right hδ (by positivity))
  have e5 : k * (p'.2.1 * p'.2.1 - p.2.1 * p.2.1) ≤ k * (2 * R * d) :=
    mul_le_mul_of_nonneg_left (by linarith) hk
  have e6 : (t - t') * (1 / 2) ≤ (t - t') * (1 + k + k * p'.2.1 ^ 2 - 3 * σ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hk (sq_nonneg p'.2.1)]) (sub_nonneg.2 htt)
  linarith

/-- **The distortion of the shrinking.** -/
theorem exists_abs_pairSum_sub_le {R : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 0 ≤ k → k ≤ 1 → ∀ p ∈ farPart σ k, ∀ p' ∈ farPart σ k,
      (p.1 ≤ R ∧ p.2.1 ≤ R ∧ p.2.2 ≤ R) → (p'.1 ≤ R ∧ p'.2.1 ≤ R ∧ p'.2.2 ≤ R) →
      ∀ d : ℝ, |p.1 - p'.1| ≤ d → |p.2.1 - p'.2.1| ≤ d → |p.2.2 - p'.2.2| ≤ d →
      ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∀ t' ∈ Icc (1 / 2 : ℝ) 1,
      pairSum (stretch σ t p.1) (stretch σ t p.2.1) (stretch σ t p.2.2) = 1 →
      pairSum (stretch σ t' p'.1) (stretch σ t' p'.2.1) (stretch σ t' p'.2.2) = 1 →
      |pairSum (stretch σ t p.1 - stretch σ t' p'.1) (stretch σ t p.2.1 - stretch σ t' p'.2.1)
        (stretch σ t p.2.2 - stretch σ t' p'.2.2) -
          pairSum (p.1 - p'.1) (p.2.1 - p'.2.1) (p.2.2 - p'.2.2)| ≤ C * k * d ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (1 + R ^ 2) + R * (76 + 72 * R ^ 2) * R := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨3 * M * (2 + M), by positivity, ?_⟩
  intro k hk hk1 p hp p' hp' hpR hpR' d h1 h2 h3 t ht t' ht' h h'
  have hd : 0 ≤ d := (abs_nonneg _).trans h1
  have hδ := one_sub_le_of_mem_farPart hσ hσ' hk hp hpR.2.1 ht h
  have l1 := factor_sub_le hσ hσ' hk hp hp' hpR hpR' h1 h2 h3 ht ht' h h'
  have l2 := factor_sub_le (d := d) hσ hσ' hk hp' hp hpR' hpR (by rwa [abs_sub_comm])
    (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) ht' ht h' h
  have key : ∀ x x' : ℝ, 0 ≤ x' → x' ≤ R → |x - x'| ≤ d →
      ∃ f, |f| ≤ M * k * d ∧ stretch σ t x - stretch σ t' x' = x - x' - f := by
    intro x x' hx' hR' hxx
    refine ⟨(1 - t) * (max (x - σ) 0 - max (x' - σ) 0) + (t' - t) * max (x' - σ) 0, ?_, ?_⟩
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2)]
      have m1 : (1 - t) * |max (x - σ) 0 - max (x' - σ) 0| ≤ 2 * k * (1 + R ^ 2) * d :=
        mul_le_mul hδ (abs_max_sub_max_le hxx) (abs_nonneg _) (by positivity)
      have m2 : |t' - t| * |max (x' - σ) 0| ≤ k * d * (R * (76 + 72 * R ^ 2)) * R :=
        mul_le_mul (abs_le.2 ⟨by linarith, l2⟩) (abs_max_sub_le hσ.le hx' hR').2 (abs_nonneg _)
          (by positivity)
      rw [hM]
      linarith
    · rw [stretch_eq_sub, stretch_eq_sub]
      ring
  obtain ⟨f1, b1, e1⟩ := key p.1 p'.1 hp'.1 hpR'.1 h1
  obtain ⟨f2, b2, e2⟩ := key p.2.1 p'.2.1 hp'.2.1 hpR'.2.1 h2
  obtain ⟨f3, b3, e3⟩ := key p.2.2 p'.2.2 hp'.2.2.1 hpR'.2.2 h3
  rw [e1, e2, e3]
  have prod : ∀ x y f g : ℝ, |x| ≤ d → |y| ≤ d → |f| ≤ M * k * d → |g| ≤ M * k * d →
      |(x - f) * (y - g) - x * y| ≤ M * (2 + M) * k * d ^ 2 := fun x y f g hx hy hf hg => by
    have hf0 : 0 ≤ M * k * d := by positivity
    have e : (x - f) * (y - g) - x * y = -(x * g) - f * y + f * g := by ring
    rw [e]
    have n1 : |x * g| ≤ d * (M * k * d) := by
      rw [abs_mul]
      exact mul_le_mul hx hg (abs_nonneg _) hd
    have n2 : |f * y| ≤ M * k * d * d := by
      rw [abs_mul]
      exact mul_le_mul hf hy (abs_nonneg _) hf0
    have n3 : |f * g| ≤ M * k * d * (M * 1 * d) := by
      rw [abs_mul]
      refine mul_le_mul hf (hg.trans ?_) (abs_nonneg _) hf0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 hM0) hd
    rw [abs_le] at n1 n2 n3 ⊢
    constructor <;> linarith
  have q1 := abs_le.1 (prod _ _ f1 f2 h1 h2 b1 b2)
  have q2 := abs_le.1 (prod _ _ f2 f3 h2 h3 b2 b3)
  have q3 := abs_le.1 (prod _ _ f3 f1 h3 h1 b3 b1)
  rw [abs_le]
  simp only [pairSum]
  constructor <;> linarith

end ComplementaryLemmas.Pinching
