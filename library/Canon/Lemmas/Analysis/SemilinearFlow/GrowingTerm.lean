/-
Scalar equations with a term that grows with the solution.
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Canon.Lemmas.Analysis.SemilinearFlow.ScalarEquation

/-!
# Scalar equations with a growing term

The solutions of the scalar equation `x' = -(Λ + K x)` come near each other where `K` grows.  So
they depend on the function `Λ` in a Lipschitz way, for all times.

## Main results

* `SemilinearFlow.le_of_hasDerivWithinAt`: comparison of functions.
* `SemilinearFlow.exists_attracted`: solutions which come near a stable zero.
* `SemilinearFlow.exists_forall_mem_Icc`: a solution for all times between two values.
* `SemilinearFlow.sub_le_of_forall_mem_Icc`: differences of such solutions.
-/

open Filter Metric Set Topology
open scoped ContDiff

namespace SemilinearFlow

/-- **Comparison.**  The function `x` stays below `B` if it grows more slowly whenever it is equal
to `B`. -/
theorem le_of_hasDerivWithinAt {x v B B' : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (v t) (Ici t₀) t)
    (hB : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt B (B' t) (Ici t₀) t) (h0 : x t₀ ≤ B t₀)
    (h : ∀ t ∈ Icc t₀ t₁, x t = B t → v t < B' t) : ∀ t ∈ Icc t₀ t₁, x t ≤ B t :=
  image_le_of_deriv_right_lt_deriv_boundary'
    (fun s hs => (hx s hs).continuousWithinAt.mono fun _ h => h.1)
    (fun s hs => (hx s (Ico_subset_Icc_self hs)).mono (Ici_subset_Ici.2 hs.1)) h0
    (fun s hs => (hB s hs).continuousWithinAt.mono fun _ h => h.1)
    (fun s hs => (hB s (Ico_subset_Icc_self hs)).mono (Ici_subset_Ici.2 hs.1))
    fun s hs => h s (Ico_subset_Icc_self hs)

/-- The differences of two solutions of `x' = -(Λ + K x)` where `K` grows at least at the rate
`c`. -/
theorem sub_le_of_hasDerivWithinAt {K : ℝ → ℝ} {S : Set ℝ} {c : ℝ} (hc : 0 < c)
    (hK : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → c * (y - x) ≤ K y - K x) {Λ Λ' x x' : ℝ → ℝ} {t₀ m M : ℝ}
    (hx : ∀ t ∈ Ici t₀, HasDerivWithinAt x (-(Λ t + K (x t))) (Ici t₀) t)
    (hx' : ∀ t ∈ Ici t₀, HasDerivWithinAt x' (-(Λ' t + K (x' t))) (Ici t₀) t)
    (hS : ∀ t ∈ Ici t₀, x t ∈ S ∧ x' t ∈ S) (hΛ : ∀ t ∈ Ici t₀, |Λ t - Λ' t| ≤ m)
    (h0 : x t₀ - x' t₀ ≤ M) (hM : m ≤ c * M) : ∀ t ∈ Ici t₀, x t - x' t ≤ M := fun t ht => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm : 0 ≤ m := (abs_nonneg _).trans (hΛ t ht)
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_right (hm.trans hM) hc
  refine le_of_hasDerivWithinAt (t₁ := t) (B' := fun _ => 0)
    (fun s hs => (hx s hs.1).sub (hx' s hs.1)) (fun s _ => hasDerivWithinAt_const _ _ _)
    (h0.trans (by linarith)) (fun s hs e => ?_) t ⟨ht, le_rfl⟩
  have e' : x s - x' s = M + ε := e
  have h1 := hK _ (hS s hs.1).2 _ (hS s hs.1).1 (by linarith)
  have h2 := (abs_le.1 (hΛ s hs.1)).1
  rw [e'] at h1
  nlinarith

/-- **A stable zero.**  Solutions of `x' = -(Λ + K x)` which start between `a` and `b` come near `a`
if `Λ` is near `l`, and they depend on `Λ` in a Lipschitz way. -/
theorem exists_attracted {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K) {a b l : ℝ} (hab : a < b)
    (ha : K a = -l) (hd : 0 < deriv K a) (hgt : ∀ x ∈ Ioc a b, -l < K x) {ν : ℝ} (hν : 0 < ν) :
    ∃ η > 0, ∃ C, ∀ {Λ Λ' x x' : ℝ → ℝ} {t₀ m : ℝ},
      (∀ t ∈ Ici t₀, HasDerivWithinAt x (-(Λ t + K (x t))) (Ici t₀) t) →
      (∀ t ∈ Ici t₀, HasDerivWithinAt x' (-(Λ' t + K (x' t))) (Ici t₀) t) →
      x t₀ ∈ Icc a b → x' t₀ ∈ Icc a b → |x t₀ - x' t₀| ≤ m →
      (∀ t ∈ Ici t₀, |Λ t - l| ≤ η ∧ |Λ' t - l| ≤ η ∧ |Λ t - Λ' t| ≤ m) →
      (∀ᶠ t in atTop, |x t - a| < ν) ∧
        ∀ t ∈ Ici t₀, x t ∈ Icc (a - ν) b ∧ |x t - x' t| ≤ C * m := by
  set c := deriv K a / 2 with hc
  have hc0 : 0 < c := half_pos hd
  -- near `a` the function `K` grows
  obtain ⟨w, hw, hwν, hwb, hKw⟩ : ∃ w > 0, w < ν ∧ w < b - a ∧
      ∀ x ∈ Icc (a - w) (a + w), ∀ y ∈ Icc (a - w) (a + w), x ≤ y → c * (y - x) ≤ K y - K x := by
    have h1 := (hK.continuous_deriv le_rfl).continuousAt.eventually_const_lt (half_lt_self hd)
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨min (r / 2) (min (ν / 2) ((b - a) / 2)), by
      have := sub_pos.2 hab
      positivity, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hν))
    · exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (sub_pos.2 hab)))
    · refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hK.continuous.continuousOn
        (hK.differentiable one_ne_zero).differentiableOn fun x hx => (h2 x ?_).le
      rw [interior_Icc] at hx
      have h3 := min_le_left (r / 2) (min (ν / 2) ((b - a) / 2))
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
  -- far from `a` it is greater than `-l`
  obtain ⟨μ, hμ, hKμ⟩ : ∃ μ > 0, ∀ x ∈ Icc (a + w) b, -l + μ ≤ K x := by
    obtain ⟨x, hx, h1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : a + w ≤ b))
      hK.continuous.continuousOn
    refine ⟨K x + l, by linarith [hgt x ⟨by linarith [hx.1], hx.2⟩], fun y hy => ?_⟩
    linarith [isMinOn_iff.1 h1 y hy]
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := a - w) (b := b)).exists_bound_of_continuousOn
    (hK.continuous_deriv le_rfl).continuousOn
  have hKL (x) (hx : x ∈ Icc (a - w) b) (y) (hy : y ∈ Icc (a - w) b) :
      |K x - K y| ≤ max L 1 * |x - y| :=
    (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hK.differentiable one_ne_zero z) (fun z hz => (hL z hz).trans (le_max_left _ _))
      hy hx
  set η := min μ (c * w) / 3 with hη
  have hη0 : 0 < η := by positivity
  have hημ : 3 * η ≤ μ := by linarith [min_le_left μ (c * w)]
  have hηw : 3 * η ≤ c * w := by linarith [min_le_right μ (c * w)]
  set T := (b - a - w) / η with hT
  have hT0 : 0 ≤ T := div_nonneg (by linarith) hη0.le
  -- where one solution is
  have key {Λ x : ℝ → ℝ} {t₀ : ℝ}
      (hx : ∀ t ∈ Ici t₀, HasDerivWithinAt x (-(Λ t + K (x t))) (Ici t₀) t) (h0 : x t₀ ∈ Icc a b)
      (hΛ : ∀ t ∈ Ici t₀, |Λ t - l| ≤ η) :
      (∀ t ∈ Ici t₀, x t ∈ Icc (a - w) b) ∧ ∀ t ∈ Ici (t₀ + T), x t ≤ a + w := by
    have h1 : x (t₀ + T) ≤ a + w := by
      refine (le_of_hasDerivWithinAt (t₁ := t₀ + T) (B := fun t => b - η * (t - t₀))
        (B' := fun _ => -η) (fun s hs => hx s hs.1) (fun s _ => ?_) ?_ (fun s hs e => ?_) (t₀ + T)
          ⟨by linarith, le_rfl⟩).trans_eq ?_
      · simpa using (((hasDerivWithinAt_id s (Ici t₀)).sub_const t₀).const_mul η).const_sub b
      · simpa using h0.2
      · have h2 : η * (s - t₀) ≤ b - a - w := by
          rw [← mul_div_cancel₀ (b - a - w) hη0.ne', ← hT]
          exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hη0.le
        have h3 := hKμ (x s) ⟨by linarith, by nlinarith [hs.1]⟩
        linarith [(abs_le.1 (hΛ s hs.1)).1]
      · have h2 : η * T = b - a - w := mul_div_cancel₀ _ hη0.ne'
        simp only [add_sub_cancel_left]
        linarith
    refine ⟨fun t ht => ⟨?_, ?_⟩, fun t ht => ?_⟩
    · refine le_of_hasDerivWithinAt (t₁ := t) (x := fun _ => a - w) (v := fun _ => 0)
        (fun s _ => hasDerivWithinAt_const _ _ _) (fun s hs => hx s hs.1) (by linarith [h0.1])
        (fun s hs e => ?_) t ⟨ht, le_rfl⟩
      have h2 := hKw (a - w) ⟨le_rfl, by linarith⟩ a ⟨by linarith, by linarith⟩ (by linarith)
      rw [← show a - w = x s from e]
      linarith [(abs_le.1 (hΛ s hs.1)).2]
    · refine le_of_hasDerivWithinAt (t₁ := t) (B := fun _ => b) (B' := fun _ => 0)
        (fun s hs => hx s hs.1) (fun s _ => hasDerivWithinAt_const _ _ _) h0.2
        (fun s hs e => ?_) t ⟨ht, le_rfl⟩
      have h2 := hKμ b ⟨by linarith, le_rfl⟩
      rw [show x s = b from e]
      linarith [(abs_le.1 (hΛ s hs.1)).1]
    · refine le_of_hasDerivWithinAt (t₀ := t₀ + T) (t₁ := t) (B := fun _ => a + w)
        (B' := fun _ => 0) (fun s hs => (hx s (by simp only [mem_Ici]; linarith [hs.1])).mono
          (Ici_subset_Ici.2 (by linarith)))
        (fun s _ => hasDerivWithinAt_const _ _ _) h1 (fun s hs e => ?_) t ⟨ht, le_rfl⟩
      have h2 := hKμ (a + w) ⟨le_rfl, by linarith⟩
      rw [show x s = a + w from e]
      linarith [(abs_le.1 (hΛ s (by simp only [mem_Ici]; linarith [hs.1]))).1]
  refine ⟨η, hη0, 2 * Real.exp (max L 1 * T) + 1 / c,
    fun {Λ Λ' x x' t₀ m} hx hx' h0 h0' h1 hΛ => ?_⟩
  obtain ⟨h2, h3⟩ := key hx h0 fun t ht => (hΛ t ht).1
  obtain ⟨h2', h3'⟩ := key hx' h0' fun t ht => (hΛ t ht).2.1
  have hm : 0 ≤ m := (abs_nonneg _).trans h1
  have hT' : t₀ + T ∈ Ici t₀ := by simpa using hT0
  have h4 (t) (ht : t ∈ Icc t₀ (t₀ + T)) : |x t - x' t| ≤ 2 * Real.exp (max L 1 * T) * m := by
    refine (norm_le_gronwallBound_of_norm_deriv_right_le (δ := m) (K := max L 1) (ε := m)
      (fun s hs => ((hx s hs.1).sub (hx' s hs.1)).continuousWithinAt.mono fun _ h => h.1)
      (fun s hs => ((hx s hs.1).sub (hx' s hs.1)).mono (Ici_subset_Ici.2 hs.1)) h1
      (fun s hs => ?_) t ht).trans ?_
    · have h5 := hKL _ (h2 s hs.1) _ (h2' s hs.1)
      have h6 := (hΛ s hs.1).2.2
      show |-(Λ s + K (x s)) - -(Λ' s + K (x' s))| ≤ max L 1 * |x s - x' s| + m
      rw [abs_le] at h5 h6 ⊢
      constructor <;> linarith
    · have h7 : 1 ≤ max L 1 := le_max_right _ _
      have h8 : Real.exp (max L 1 * (t - t₀)) ≤ Real.exp (max L 1 * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity))
      have h9 : m / max L 1 ≤ m := div_le_self hm h7
      have h10 : 1 ≤ Real.exp (max L 1 * (t - t₀)) :=
        Real.one_le_exp (mul_nonneg (by positivity) (by linarith [ht.1]))
      rw [gronwallBound_of_K_ne_0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h9 (sub_nonneg.2 h10), mul_le_mul_of_nonneg_left h8 hm]
  have h5 (t) (ht : t ∈ Ici (t₀ + T)) : t ∈ Ici t₀ := Ici_subset_Ici.2 hT' ht
  refine ⟨?_, fun t ht => ⟨⟨by linarith [(h2 t ht).1], (h2 t ht).2⟩, ?_⟩⟩
  · filter_upwards [Ici_mem_atTop (t₀ + T)] with t ht
    rw [abs_lt]
    constructor <;> linarith [(h2 t (h5 t ht)).1, h3 t ht]
  · have h6 : 0 ≤ 1 / c * m := by positivity
    have h7 : 0 ≤ 2 * Real.exp (max L 1 * T) * m := by positivity
    rw [add_mul]
    rcases le_total t (t₀ + T) with h8 | h8
    · exact (h4 t ⟨ht, h8⟩).trans (le_add_of_nonneg_right h6)
    have h9 : m ≤ c * (2 * Real.exp (max L 1 * T) * m + 1 / c * m) := by
      rw [mul_add, ← mul_assoc c (1 / c), mul_one_div_cancel hc0.ne', one_mul]
      exact le_add_of_nonneg_left (mul_nonneg hc0.le h7)
    have h10 := abs_le.1 (h4 _ (right_mem_Icc.2 hT'))
    have h11 {Λ x : ℝ → ℝ} (hx : ∀ t ∈ Ici t₀, HasDerivWithinAt x (-(Λ t + K (x t))) (Ici t₀) t)
        (t) (ht : t ∈ Ici (t₀ + T)) :
        HasDerivWithinAt x (-(Λ t + K (x t))) (Ici (t₀ + T)) t :=
      (hx t (h5 t ht)).mono (Ici_subset_Ici.2 hT')
    rw [abs_le', neg_sub]
    constructor
    · exact sub_le_of_hasDerivWithinAt hc0 hKw (h11 hx) (h11 hx') (fun s hs =>
        ⟨⟨(h2 s (h5 s hs)).1, h3 s hs⟩, (h2' s (h5 s hs)).1, h3' s hs⟩)
        (fun s hs => (hΛ s (h5 s hs)).2.2) (by linarith) h9 t h8
    · exact sub_le_of_hasDerivWithinAt hc0 hKw (h11 hx') (h11 hx) (fun s hs =>
        ⟨⟨(h2' s (h5 s hs)).1, h3' s hs⟩, (h2 s (h5 s hs)).1, h3 s hs⟩)
        (fun s hs => abs_sub_comm (Λ s) (Λ' s) ▸ (hΛ s (h5 s hs)).2.2) (by linarith) h9 t h8

/-- **Bounded functions on the line.**  A function which is bounded above and falls at a positive
speed wherever it is above `b` is never above `b`. -/
theorem le_of_forall_le_neg {f v : ℝ → ℝ} {b B σ : ℝ} (hσ : 0 < σ)
    (hf : ∀ t, HasDerivAt f (v t) t) (hB : ∀ t, f t ≤ B) (h : ∀ t, b < f t → v t ≤ -σ) (t : ℝ) :
    f t ≤ b := by
  by_contra! h0
  have h1 (s : ℝ) (hs : 0 ≤ s) : f t + σ / 2 * s ≤ f (t - s) := by
    refine le_of_hasDerivWithinAt (t₀ := 0) (t₁ := s) (x := fun s => f t + σ / 2 * s)
      (v := fun _ => σ / 2) (B := fun s => f (t - s)) (B' := fun s => -v (t - s))
      (fun u _ => ?_) (fun u _ => ?_) (by simp) (fun u hu e => ?_) s ⟨hs, le_rfl⟩
    · simpa using ((hasDerivWithinAt_id u (Ici 0)).const_mul (σ / 2)).const_add (f t)
    · exact ((hf (t - u)).comp_const_sub t u).hasDerivWithinAt
    · have h2 := h (t - u) (h0.trans_le ((le_add_of_nonneg_right (by
        have := hu.1
        positivity)).trans_eq e))
      linarith
  have h2 := h1 (2 * (|B - f t| + 1) / σ) (by positivity)
  have h3 : σ / 2 * (2 * (|B - f t| + 1) / σ) = |B - f t| + 1 := by field_simp
  linarith [hB (t - 2 * (|B - f t| + 1) / σ), le_abs_self (B - f t)]

/-- **A bounded solution between two values.**  If `K` grows between `a` and `b`, then
`x' = -(Λ + K x)` has a solution between these values for all times if `-Λ` is between the values
of `K`. -/
theorem exists_forall_mem_Icc {K : ℝ → ℝ} (hK : Continuous K) {a b c d : ℝ} (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (hcK : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      c * (y - x) ≤ K y - K x ∧ K y - K x ≤ d * (y - x)) {Λ : ℝ → ℝ} (hΛ : Continuous Λ)
    (h : ∀ t, -Λ t ∈ Icc (K a) (K b)) :
    ∃ x : ℝ → ℝ, (∀ t, x t ∈ Icc a b) ∧ ∀ t, HasDerivAt x (-(Λ t + K (x t))) t := by
  have h1 {s : ℝ} (hs : s ∈ Icc (-((b - a) / 2)) ((b - a) / 2)) : (a + b) / 2 + s ∈ Icc a b :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 := exists_hasDerivAt_scalar_of_le
    (ψ := fun t s => d * s - Λ t - K ((a + b) / 2 + s)) (by fun_prop) hc hcd
    (η := (b - a) / 2) (by linarith) (fun t s hs s' hs' => ?_) fun t s hs => ?_
  · obtain ⟨θ, hθ, hθ'⟩ := h2
    exact ⟨fun t => (a + b) / 2 + θ t, fun t => h1 (abs_le.1 (hθ t)), fun t =>
      ((hθ' t).const_add _).congr_deriv (by ring)⟩
  · rcases le_total s s' with h2 | h2
    · have h3 := hcK _ (h1 hs) _ (h1 hs') (by linarith)
      rw [abs_of_nonpos (sub_nonpos.2 h2), abs_le]
      constructor <;> linarith [h3.1, h3.2]
    · have h3 := hcK _ (h1 hs') _ (h1 hs) (by linarith)
      rw [abs_of_nonneg (sub_nonneg.2 h2), abs_le]
      constructor <;> linarith [h3.1, h3.2]
  · have h2 := (hcK _ ⟨le_rfl, hab⟩ _ (h1 hs) (h1 hs).1).2
    have h3 := (hcK _ (h1 hs) _ ⟨hab, le_rfl⟩ (h1 hs).2).2
    rw [abs_le]
    constructor <;> linarith [(h t).1, (h t).2]

/-- The difference of two solutions of `x' = -(Λ + K x)` for all times in an interval where `K`
grows at least at the rate `c`. -/
theorem sub_le_of_forall_mem_Icc {K : ℝ → ℝ} {a b c : ℝ} (hc : 0 < c)
    (hK : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → c * (y - x) ≤ K y - K x) {Λ Λ' x x' : ℝ → ℝ}
    {m : ℝ} (hx : ∀ t, HasDerivAt x (-(Λ t + K (x t))) t)
    (hx' : ∀ t, HasDerivAt x' (-(Λ' t + K (x' t))) t) (hab : ∀ t, x t ∈ Icc a b)
    (hab' : ∀ t, x' t ∈ Icc a b) (hΛ : ∀ t, |Λ t - Λ' t| ≤ m) (t : ℝ) : x t - x' t ≤ m / c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm : 0 ≤ m / c := div_nonneg ((abs_nonneg _).trans (hΛ t)) hc.le
  refine le_of_forall_le_neg (B := b - a) (mul_pos hc hε) (fun t => (hx t).sub (hx' t))
    (fun t => sub_le_sub (hab t).2 (hab' t).1) (fun t ht => ?_) t
  have ht' : m / c + ε < x t - x' t := ht
  have h1 := hK _ (hab' t) _ (hab t) (by linarith)
  have h2 : c * (m / c + ε) = m + c * ε := by field_simp
  linarith [(abs_le.1 (hΛ t)).1, mul_le_mul_of_nonneg_left ht'.le hc.le]

end SemilinearFlow
