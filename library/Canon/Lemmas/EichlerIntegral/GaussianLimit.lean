/-
Radial limits of periodic sums with Gaussian weights.
-/
import Canon.Lemmas.EichlerIntegral.PeriodicLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Periodic sums with Gaussian weights

Let `u : ℕ → ℂ` be periodic with period `L` and sum `0` over a period.  When the complex parameter
`s` tends to `0` inside a cone `‖s‖ ≤ C re s` with `0 < re s`,

* `EichlerIntegral.tendsto_tsum_mul_exp_sq`:
  `∑ u n exp (-s n²)` tends to `-(1/L) ∑_{n<L} n u n`, the value `L(0, u)`;
* `EichlerIntegral.tendsto_tsum_mul_nat_mul_exp_sq`:
  `∑ u n n exp (-s n²)` tends to `-(1/(2L)) ∑_{n<L} (n² - L n) u n`, the value `L(-1, u)`.

These give the limits of Eichler integrals of unary theta series at rational points, along every
path that is not tangent to the real axis.
-/

open Filter Topology Finset

namespace EichlerIntegral

/-- A sum of exponentials of squares is `O(r ^ (-1/2))`. -/
theorem summable_exp_neg_sq_and_tsum_le {r : ℝ} (hr : 0 < r) :
    (Summable fun n : ℕ => Real.exp (-(r * (n : ℝ) ^ 2))) ∧
      Real.sqrt r * ∑' n : ℕ, Real.exp (-(r * (n : ℝ) ^ 2)) ≤
        Real.exp (1 / 4) * (Real.sqrt r + 1) := by
  set q := Real.sqrt r with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hr
  have hle : ∀ n : ℕ, Real.exp (-(r * (n : ℝ) ^ 2)) ≤ Real.exp (1 / 4) * Real.exp (-q) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_nonneg (q * n - 1 / 2), Real.sq_sqrt hr.le]
  have h1 : Real.exp (-q) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg : HasSum (fun n : ℕ => Real.exp (1 / 4) * Real.exp (-q) ^ n)
      (Real.exp (1 / 4) * (1 - Real.exp (-q))⁻¹) :=
    (hasSum_geometric_of_lt_one (Real.exp_pos _).le h1).mul_left _
  have hs : Summable fun n : ℕ => Real.exp (-(r * (n : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hg.summable
  refine ⟨hs, ?_⟩
  calc q * ∑' n : ℕ, Real.exp (-(r * (n : ℝ) ^ 2))
      ≤ q * (Real.exp (1 / 4) * (1 - Real.exp (-q))⁻¹) :=
        mul_le_mul_of_nonneg_left (hasSum_le hle hs.hasSum hg) hq0.le
    _ ≤ Real.exp (1 / 4) * (q + 1) := by
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        have h2 : Real.exp (-q) * (1 + q) ≤ 1 := by
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos q), mul_one]
          linarith [Real.add_one_le_exp q]
        nlinarith

/-- The polynomial factors of the derivatives of a Gaussian are absorbed by half of its decay. -/
theorem one_add_sq_mul_exp_le {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ 2 * Real.exp (-y) ≤ 8 * Real.exp (-(y / 2)) := by
  have h := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ y / 2)
  have h2 : (1 + y) ^ 2 ≤ 8 * Real.exp (y / 2) := by nlinarith
  calc (1 + y) ^ 2 * Real.exp (-y) ≤ 8 * Real.exp (y / 2) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Third differences of a function are bounded by its third derivative. -/
theorem norm_diff3_le {G G₁ G₂ G₃ : ℝ → ℂ} (h1 : ∀ x, HasDerivAt G (G₁ x) x)
    (h2 : ∀ x, HasDerivAt G₁ (G₂ x) x) (h3 : ∀ x, HasDerivAt G₂ (G₃ x) x) (n : ℕ) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (n : ℝ) (n + 3), ‖G₃ x‖ ≤ M) :
    ‖diff (diff (diff fun k : ℕ => G k)) n‖ ≤ M := by
  have step : ∀ {F F' : ℝ → ℂ}, (∀ x, HasDerivAt F (F' x) x) → ∀ {a b : ℝ},
      (∀ x ∈ Set.Icc a (b + 1), ‖F' x‖ ≤ M) → ∀ x ∈ Set.Icc a b, ‖F (x + 1) - F x‖ ≤ M := by
    intro F F' hF a b hb x hx
    have hmem : ∀ y ∈ Set.Icc x (x + 1), ‖F' y‖ ≤ M :=
      fun y hy => hb y ⟨hx.1.trans hy.1, hy.2.trans (by linarith [hx.2])⟩
    simpa using (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hF y).hasDerivWithinAt) hmem (Set.left_mem_Icc.2 (by linarith))
      (Set.right_mem_Icc.2 (by linarith))
  have hsh : ∀ {F F' : ℝ → ℂ}, (∀ x, HasDerivAt F (F' x) x) →
      ∀ x, HasDerivAt (fun y => F (y + 1) - F y) (F' (x + 1) - F' x) x :=
    fun hF x => ((hF (x + 1)).comp_add_const x 1).sub (hF x)
  have e1 := step (F := G₂) h3 (a := n) (b := n + 2)
    (fun x hx => hM x ⟨hx.1, hx.2.trans (by linarith)⟩)
  have e2 := step (hsh h2) (a := (n : ℝ)) (b := n + 1)
    (fun x hx => e1 x ⟨hx.1, hx.2.trans (by linarith)⟩)
  have e3 := step (hsh (hsh h1)) (a := (n : ℝ)) (b := (n : ℝ))
    (fun x hx => e2 x hx) (n : ℝ) ⟨le_rfl, le_rfl⟩
  norm_num [diff, add_assoc] at e3 ⊢
  exact e3

/-- The weight `exp (-s x²)`. -/
noncomputable def gaussWeight (s : ℂ) (x : ℝ) : ℂ := Complex.exp (-s * (x : ℂ) ^ 2)

/-- The derivative of `exp (-s x²)`. -/
theorem hasDerivAt_gaussWeight (s : ℂ) (x : ℝ) :
    HasDerivAt (gaussWeight s) (-2 * s * x * gaussWeight s x) x := by
  have := ((((hasDerivAt_id (x : ℂ)).comp_ofReal).pow 2).const_mul (-s)).cexp
  exact this.congr_deriv (by simp [gaussWeight]; ring)

/-- The derivative of a polynomial times `exp (-s x²)`. -/
theorem hasDerivAt_mul_gaussWeight {p : ℝ → ℂ} {p' : ℂ} (s : ℂ) {x : ℝ}
    (hp : HasDerivAt p p' x) {d : ℂ} (hd : d = p' - 2 * s * x * p x) :
    HasDerivAt (fun y => p y * gaussWeight s y) (d * gaussWeight s x) x :=
  (hp.mul (hasDerivAt_gaussWeight s x)).congr_deriv (by rw [hd]; ring)

/-- The absolute value of a Gaussian weight. -/
theorem norm_gaussWeight (s : ℂ) (x : ℝ) : ‖gaussWeight s x‖ = Real.exp (-(s.re * x ^ 2)) := by
  rw [gaussWeight, Complex.norm_exp, ← Complex.ofReal_pow, neg_mul, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Bound of the third derivative of the weight by half of its decay. -/
theorem exists_norm_third_le (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ C * s.re → ∀ x : ℝ,
      ‖(-6 * s + 24 * s ^ 2 * (x : ℂ) ^ 2 - 8 * s ^ 3 * (x : ℂ) ^ 4) * gaussWeight s x‖ ≤
          K * s.re * Real.exp (-(s.re / 2 * x ^ 2)) ∧
      ‖(12 * s ^ 2 * (x : ℂ) - 8 * s ^ 3 * (x : ℂ) ^ 3) * gaussWeight s x‖ ≤
          K * (s.re * Real.sqrt s.re) * Real.exp (-(s.re / 2 * x ^ 2)) := by
  set D := 1 + C with hD
  refine ⟨8 * (40 * D ^ 3), by positivity, fun s hr hs x => ?_⟩
  set r := s.re with hrdef
  have hs' : ‖s‖ ≤ D * r := hs.trans (by nlinarith)
  have hD1 : 1 ≤ D := by linarith
  set y := r * x ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have e := one_add_sq_mul_exp_le hy0
  have he : Real.exp (-(r / 2 * x ^ 2)) = Real.exp (-(y / 2)) := by rw [hy]; ring_nf
  have n2 : ‖s‖ ^ 2 ≤ (D * r) ^ 2 := by gcongr
  have n3 : ‖s‖ ^ 3 ≤ (D * r) ^ 3 := by gcongr
  have d2 : D ^ 2 ≤ D ^ 3 := pow_le_pow_right₀ hD1 (by norm_num)
  have d1 : D ≤ D ^ 3 := le_self_pow₀ hD1 (by norm_num)
  rw [norm_mul, norm_mul, norm_gaussWeight, he]
  refine ⟨?_, ?_⟩
  · calc ‖-6 * s + 24 * s ^ 2 * (x : ℂ) ^ 2 - 8 * s ^ 3 * (x : ℂ) ^ 4‖ * Real.exp (-y)
        ≤ 40 * D ^ 3 * r * (1 + y) ^ 2 * Real.exp (-y) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine (norm_sub_le _ _).trans ?_
          refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
          simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_ofNat,
            Real.norm_eq_abs, Even.pow_abs (by decide : Even 2), Even.pow_abs (by decide : Even 4)]
          have t1 : ‖s‖ ≤ D ^ 3 * r := hs'.trans (by gcongr)
          have t2 : ‖s‖ ^ 2 * x ^ 2 ≤ D ^ 3 * r * y := by
            calc ‖s‖ ^ 2 * x ^ 2 ≤ (D * r) ^ 2 * x ^ 2 := by gcongr
              _ = D ^ 2 * r * y := by rw [hy]; ring
              _ ≤ _ := by gcongr
          have t3 : ‖s‖ ^ 3 * x ^ 4 ≤ D ^ 3 * r * y ^ 2 := by
            calc ‖s‖ ^ 3 * x ^ 4 ≤ (D * r) ^ 3 * x ^ 4 := by gcongr
              _ = D ^ 3 * r * y ^ 2 := by rw [hy]; ring
          have : 0 ≤ D ^ 3 * r := by positivity
          nlinarith [mul_nonneg this hy0, mul_nonneg this (sq_nonneg y)]
      _ ≤ 40 * D ^ 3 * r * (8 * Real.exp (-(y / 2))) := by
          rw [mul_assoc (40 * D ^ 3 * r)]
          exact mul_le_mul_of_nonneg_left e (by positivity)
      _ = _ := by ring
  · have hx : |x| * Real.sqrt r = Real.sqrt y := by
      rw [hy, Real.sqrt_mul hr.le, Real.sqrt_sq_eq_abs, mul_comm]
    have hsy : Real.sqrt y ≤ 1 + y := by nlinarith [Real.sq_sqrt hy0, sq_nonneg (Real.sqrt y - 1)]
    calc ‖12 * s ^ 2 * (x : ℂ) - 8 * s ^ 3 * (x : ℂ) ^ 3‖ * Real.exp (-y)
        ≤ 40 * D ^ 3 * (r * Real.sqrt r) * (1 + y) ^ 2 * Real.exp (-y) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine (norm_sub_le _ _).trans ?_
          simp only [norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
          have hrr : r ^ 2 * |x| = r * Real.sqrt r * Real.sqrt y := by
            rw [← hx]; linear_combination (-(r * |x|)) * Real.mul_self_sqrt hr.le
          have t2 : ‖s‖ ^ 2 * |x| ≤ D ^ 3 * (r * Real.sqrt r) * (1 + y) := by
            calc ‖s‖ ^ 2 * |x| ≤ (D * r) ^ 2 * |x| := by gcongr
              _ = D ^ 2 * (r * Real.sqrt r) * Real.sqrt y := by linear_combination D ^ 2 * hrr
              _ ≤ _ := by gcongr
          have t3 : ‖s‖ ^ 3 * |x| ^ 3 ≤ D ^ 3 * (r * Real.sqrt r) * ((1 + y) * y) := by
            calc ‖s‖ ^ 3 * |x| ^ 3 ≤ (D * r) ^ 3 * |x| ^ 3 := by gcongr
              _ = D ^ 3 * (r * Real.sqrt r) * (Real.sqrt y * y) := by
                have hy' : r * |x| ^ 2 = y := by rw [sq_abs, hy]
                linear_combination (D ^ 3 * r * |x| ^ 2) * hrr +
                  (D ^ 3 * r * Real.sqrt r * Real.sqrt y) * hy'
              _ ≤ _ := by gcongr
          have : 0 ≤ D ^ 3 * (r * Real.sqrt r) := by positivity
          nlinarith [mul_nonneg this hy0, mul_nonneg this (sq_nonneg y)]
      _ ≤ 40 * D ^ 3 * (r * Real.sqrt r) * (8 * Real.exp (-(y / 2))) := by
          rw [mul_assoc (40 * D ^ 3 * (r * Real.sqrt r))]
          exact mul_le_mul_of_nonneg_left e (by positivity)
      _ = _ := by ring

variable {u : ℕ → ℂ} {L : ℕ} {ι : Type*} {l : Filter ι} {s : ι → ℂ} {C : ℝ}

/-- Third differences of weights dominated by a multiple of `√re s` times a half Gaussian have
absolute sums tending to `0`. -/
theorem tendsto_tsum_norm_diff3 {g : ι → ℕ → ℂ} {c : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ c r)
    (hc : Tendsto (fun r => c r / Real.sqrt r) (𝓝[>] 0) (𝓝 0))
    (hs : Tendsto s l (𝓝 0)) (hre : ∀ᶠ i in l, 0 < (s i).re)
    (hb : ∀ᶠ i in l, ∀ n : ℕ, ‖diff (diff (diff (g i))) n‖ ≤
      c (s i).re * Real.exp (-((s i).re / 2 * (n : ℝ) ^ 2))) :
    Tendsto (fun i => ∑' n, ‖diff (diff (diff (g i))) n‖) l (𝓝 0) := by
  have hr0 : Tendsto (fun i => (s i).re) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp hs, hre⟩
  have hroot : Tendsto (fun r : ℝ => Real.exp (1 / 4) * (Real.sqrt (r / 2) + 1) * Real.sqrt 2)
      (𝓝[>] 0) (𝓝 (Real.exp (1 / 4) * (Real.sqrt (0 / 2) + 1) * Real.sqrt 2)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have hlim := (hc.mul hroot).comp hr0
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hb, hre] with i hi hri
  obtain ⟨hsum, hle⟩ := summable_exp_neg_sq_and_tsum_le (half_pos hri)
  have hsn : Summable fun n => ‖diff (diff (diff (g i))) n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hi (hsum.mul_left _)
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  refine (hasSum_le hi hsn.hasSum (hsum.hasSum.mul_left _)).trans ?_
  rw [Function.comp_apply, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hri), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hc0 _ hri)
  calc (∑' n : ℕ, Real.exp (-((s i).re / 2 * (n : ℝ) ^ 2))) * Real.sqrt (s i).re
      = Real.sqrt ((s i).re / 2) * (∑' n : ℕ, Real.exp (-((s i).re / 2 * (n : ℝ) ^ 2))) *
          Real.sqrt 2 := by
        rw [mul_right_comm, ← Real.sqrt_mul (by linarith), mul_comm]
        ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)

/-- The weights `n exp (-s n²)` are absolutely summable. -/
theorem summable_nat_mul_gaussWeight {z : ℂ} (hz : 0 < z.re) :
    Summable fun n : ℕ => ‖(n : ℂ) * gaussWeight z n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (Real.summable_pow_mul_exp_neg_nat_mul 1 hz)
  rw [norm_mul, norm_gaussWeight, Complex.norm_natCast, pow_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hz.le (Nat.cast_nonneg (α := ℝ) n))]

/-- **Radial limit, weight `0`.**  `∑ u n exp (-s n²)` tends to `L(0, u)` as `s` tends to `0` in a
cone. -/
theorem tendsto_tsum_mul_exp_sq (hL : 0 < L) (hu : Function.Periodic u L)
    (h0 : ∑ j ∈ range L, u j = 0) (hC : 0 < C) (hs : Tendsto s l (𝓝 0))
    (hcone : ∀ᶠ i in l, 0 < (s i).re ∧ ‖s i‖ ≤ C * (s i).re) :
    Tendsto (fun i => ∑' n : ℕ, u n * Complex.exp (-s i * (n : ℂ) ^ 2)) l
      (𝓝 (-(∑ n ∈ range L, (n : ℂ) * u n) / L)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_third_le C hC
  have hg : ∀ i (n : ℕ), gaussWeight (s i) (n : ℝ) = Complex.exp (-s i * (n : ℂ) ^ 2) :=
    fun i n => by simp [gaussWeight]
  simp only [← hg]
  have hcont : ∀ x : ℝ, Tendsto (fun i => gaussWeight (s i) x) l (𝓝 1) := fun x => by
    simpa [gaussWeight, Function.comp_def] using
      ((by fun_prop : Continuous fun w : ℂ => Complex.exp (-w * (x : ℂ) ^ 2)).tendsto 0).comp hs
  have := tendsto_tsum_mul_of_sum_eq_zero (l := l) hL hu h0
    (g := fun i n => gaussWeight (s i) n) (a := 1) (b := 0) ?_ (hcont _) ?_ ?_ ?_
  · simpa using this
  · filter_upwards [hcone] with i hi
    simpa only [norm_gaussWeight] using (summable_exp_neg_sq_and_tsum_le hi.1).1
  · simpa [diff] using (hcont (1 : ℕ)).sub (hcont (0 : ℕ))
  · simpa [diff] using ((hcont (2 : ℕ)).sub (hcont (1 : ℕ))).sub
      ((hcont (1 : ℕ)).sub (hcont (0 : ℕ)))
  · refine tendsto_tsum_norm_diff3 (c := fun r => K * (r * Real.sqrt r))
      (fun r hr => by positivity) ?_ hs (hcone.mono fun i h => h.1) ?_
    · refine (((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).mono_left
        nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have := Real.sqrt_pos.2 (show (0 : ℝ) < r from hr)
      field_simp
    · filter_upwards [hcone] with i ⟨hr, hsr⟩ n
      set z := s i
      refine norm_diff3_le (G := gaussWeight z) (G₁ := fun x => -2 * z * x * gaussWeight z x)
        (G₂ := fun x : ℝ => (-2 * z + 4 * z ^ 2 * (x : ℂ) ^ 2) * gaussWeight z x)
        (G₃ := fun x : ℝ => (12 * z ^ 2 * (x : ℂ) - 8 * z ^ 3 * (x : ℂ) ^ 3) * gaussWeight z x)
        (hasDerivAt_gaussWeight z) (fun x => ?_) (fun x => ?_) n (fun x hx => ?_)
      · exact hasDerivAt_mul_gaussWeight z
          (((hasDerivAt_id (x : ℂ)).comp_ofReal).const_mul (-2 * z)) (by simp; ring)
      · exact hasDerivAt_mul_gaussWeight z
          (((((hasDerivAt_id (x : ℂ)).comp_ofReal).pow 2).const_mul (4 * z ^ 2)).const_add (-2 * z))
          (by simp; ring)
      · refine ((hK z hr hsr x).2).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hx.1 2) (by positivity)

/-- **Radial limit, weight `1`.**  `∑ u n n exp (-s n²)` tends to `L(-1, u)` as `s` tends to `0`
in a cone. -/
theorem tendsto_tsum_mul_nat_mul_exp_sq (hL : 0 < L) (hu : Function.Periodic u L)
    (h0 : ∑ j ∈ range L, u j = 0) (hC : 0 < C) (hs : Tendsto s l (𝓝 0))
    (hcone : ∀ᶠ i in l, 0 < (s i).re ∧ ‖s i‖ ≤ C * (s i).re) :
    Tendsto (fun i => ∑' n : ℕ, u n * ((n : ℂ) * Complex.exp (-s i * (n : ℂ) ^ 2))) l
      (𝓝 (-(∑ n ∈ range L, ((n : ℂ) ^ 2 - L * n) * u n) / (2 * L))) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_third_le C hC
  have hg : ∀ i (n : ℕ), gaussWeight (s i) (n : ℝ) = Complex.exp (-s i * (n : ℂ) ^ 2) :=
    fun i n => by simp [gaussWeight]
  simp only [← hg]
  have hcont : ∀ x : ℝ, Tendsto (fun i => (x : ℂ) * gaussWeight (s i) x) l (𝓝 x) := fun x => by
    simpa [gaussWeight, Function.comp_def] using (((by fun_prop :
      Continuous fun w : ℂ => (x : ℂ) * Complex.exp (-w * (x : ℂ) ^ 2)).tendsto 0).comp hs)
  have := tendsto_tsum_mul_of_sum_eq_zero (l := l) hL hu h0
    (g := fun i n => (n : ℂ) * gaussWeight (s i) n) (a := 0) (b := 1) ?_ (by simpa using tendsto_const_nhds) ?_ ?_ ?_
  · simpa [neg_div] using this
  · exact hcone.mono fun i hi => summable_nat_mul_gaussWeight hi.1
  · simpa [diff] using (hcont (1 : ℕ)).sub (hcont (0 : ℕ))
  · have := ((hcont (2 : ℕ)).sub (hcont (1 : ℕ))).sub ((hcont (1 : ℕ)).sub (hcont (0 : ℕ)))
    norm_num at this
    simpa [diff] using this
  · refine tendsto_tsum_norm_diff3 (c := fun r => K * r)
      (fun r hr => by positivity) ?_ hs (hcone.mono fun i h => h.1) ?_
    · refine ((((continuous_const_mul K).comp Real.continuous_sqrt).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [Function.comp_apply, mul_div_assoc, Real.div_sqrt]
    · filter_upwards [hcone] with i ⟨hr, hsr⟩ n
      set z := s i
      refine norm_diff3_le (G := fun x : ℝ => (x : ℂ) * gaussWeight z x)
        (G₁ := fun x : ℝ => (1 - 2 * z * (x : ℂ) ^ 2) * gaussWeight z x)
        (G₂ := fun x : ℝ => (-6 * z * (x : ℂ) + 4 * z ^ 2 * (x : ℂ) ^ 3) * gaussWeight z x)
        (G₃ := fun x : ℝ => (-6 * z + 24 * z ^ 2 * (x : ℂ) ^ 2 - 8 * z ^ 3 * (x : ℂ) ^ 4) *
          gaussWeight z x) (fun x => ?_) (fun x => ?_) (fun x => ?_) n (fun x hx => ?_)
      · exact hasDerivAt_mul_gaussWeight z ((hasDerivAt_id (x : ℂ)).comp_ofReal) (by simp; ring)
      · exact hasDerivAt_mul_gaussWeight z
          (((((hasDerivAt_id (x : ℂ)).comp_ofReal).pow 2).const_mul (2 * z)).const_sub 1)
          (by simp; ring)
      · exact hasDerivAt_mul_gaussWeight z
          ((((hasDerivAt_id (x : ℂ)).comp_ofReal).const_mul (-6 * z)).add
            ((((hasDerivAt_id (x : ℂ)).comp_ofReal).pow 3).const_mul (4 * z ^ 2))) (by simp; ring)
      · refine ((hK z hr hsr x).1).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hx.1 2) (by positivity)

end EichlerIntegral
