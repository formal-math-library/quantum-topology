/-
Arcs of the unit circle, maps between them, and holomorphic functions on the disc that are
determined by their values on the circle.
-/
import Canon.Lemmas.HeegaardFloer.Winding
import Canon.Lemmas.HeegaardFloer.Translation

/-!
# Holomorphic functions on the disc with values in given arcs of the circle

The count of holomorphic discs in an empty bigon or square reduces, in a coordinate that maps
the closed polygon onto the closed disc, to functions on the closed disc whose boundary values
lie in arcs cut out by the corners.

## Main results

* `FloerAnalysis.NICE.mapsTo_arc`: an injective path in the circle stays on the arc of its ends.
* `FloerAnalysis.NICE.hasWinding_one_of_arcs`: a function that sends the two halves of the circle
  to two complementary arcs, ends to ends, winds once.
* `FloerAnalysis.NICE.exists_forall_eq_comp_blaschke`: two automorphisms of the disc differ by an
  automorphism.
* `FloerAnalysis.NICE.exists_automorphism`: there is an automorphism of the disc that sends `-i`
  and `i` to two given points of the circle and the halves of the circle to their arcs.
* `FloerAnalysis.NICE.exists_eq_affine`: a holomorphic `f` with `f w = w * conj (f w)` on the
  circle is `w ↦ a + conj a * w`.
-/

noncomputable section

namespace FloerAnalysis

namespace NICE

open Set Metric Complex
open HeegaardFloer HeegaardFloer.ModelDisk
open scoped Real ComplexConjugate

/-! ### Arcs -/

/-- The point of the unit circle at the angle `t`. -/
def circlePoint (t : ℝ) : ℂ := Complex.exp (t * I)

/-- The closed arc of the unit circle between the angles `φ₀` and `φ₁`. -/
def arc (φ₀ φ₁ : ℝ) : Set ℂ := circlePoint '' Icc φ₀ φ₁

/-- A point of the circle has modulus one. -/
theorem norm_circlePoint (t : ℝ) : ‖circlePoint t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

/-- The point of the circle depends continuously on the angle. -/
theorem continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint
  fun_prop

/-- The angle of a product is the sum of the angles. -/
theorem circlePoint_add (s t : ℝ) : circlePoint (s + t) = circlePoint s * circlePoint t := by
  simp [circlePoint, add_mul, Complex.exp_add]

/-- A full turn does not move a point of the circle. -/
theorem circlePoint_add_two_pi (t : ℝ) : circlePoint (t + 2 * π) = circlePoint t := by
  rw [circlePoint_add]
  simp [circlePoint]

/-- A point of the circle lies at the angle of its argument. -/
theorem circlePoint_arg {ξ : ℂ} (hξ : ‖ξ‖ = 1) : circlePoint (arg ξ) = ξ := by
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I ξ, hξ, ofReal_one, one_mul]
  rfl

/-- Every point of the circle has an angle in every half-open turn. -/
theorem exists_circlePoint_eq (a : ℝ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ∃ s ∈ Ico a (a + 2 * π), circlePoint s = ξ := by
  refine ⟨toIcoMod Real.two_pi_pos a ξ.arg, toIcoMod_mem_Ico _ _ _, ?_⟩
  have h : Function.Periodic circlePoint (2 * π) := circlePoint_add_two_pi
  rw [← self_sub_toIcoDiv_zsmul, h.sub_zsmul_eq, circlePoint_arg hξ]

/-- Points of the circle at angles less than a full turn apart are different. -/
theorem circlePoint_ne {s t : ℝ} (h1 : s < t) (h2 : t < s + 2 * π) :
    circlePoint s ≠ circlePoint t := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hk
  simp at him
  have h3 : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
  have h4 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
  have h5 : k < 0 := by exact_mod_cast h3
  have h6 : (-1 : ℤ) < k := by exact_mod_cast h4
  omega

/-- The principal argument of a point of the circle at an angle of `(-π, π]`. -/
theorem arg_circlePoint {t : ℝ} (h1 : -π < t) (h2 : t ≤ π) : arg (circlePoint t) = t := by
  rw [circlePoint, Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h1, by linarith⟩

/-- The difference of two points of the circle. -/
theorem circlePoint_sub (s t : ℝ) :
    circlePoint s - circlePoint t =
      2 * I * (Real.sin ((s - t) / 2) : ℂ) * circlePoint ((s + t) / 2) := by
  have h1 : circlePoint s = circlePoint ((s + t) / 2) * circlePoint ((s - t) / 2) := by
    rw [← circlePoint_add]
    ring_nf
  have h2 : circlePoint t = circlePoint ((s + t) / 2) * circlePoint (-((s - t) / 2)) := by
    rw [← circlePoint_add]
    ring_nf
  rw [h1, h2]
  simp only [circlePoint, Complex.exp_mul_I, ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin]
  ring

/-- An angle in an open half turn around `m` is recovered from the point by the argument. -/
theorem arg_mul_circlePoint_neg {m t : ℝ} (h1 : m - π < t) (h2 : t ≤ m + π) :
    arg (circlePoint t * circlePoint (-m)) = t - m := by
  rw [← circlePoint_add, arg_circlePoint (by linarith) (by linarith)]
  ring

/-- A continuous injective path in the circle that avoids one point stays on the arc between its
ends that avoids the point. -/
theorem mapsTo_arc {f : ℝ → ℂ} {t₀ t₁ φ₀ φ₁ m : ℝ} (hf : ContinuousOn f (Icc t₀ t₁))
    (h1 : ∀ t ∈ Icc t₀ t₁, ‖f t‖ = 1) (hinj : InjOn f (Icc t₀ t₁)) (ht : t₀ ≤ t₁)
    (h0f : f t₀ = circlePoint φ₀) (h1f : f t₁ = circlePoint φ₁)
    (havoid : ∀ t ∈ Icc t₀ t₁, f t ≠ circlePoint (m + π))
    (hm : m - π < φ₀) (h01 : φ₀ ≤ φ₁) (hm' : φ₁ < m + π) :
    MapsTo f (Icc t₀ t₁) (arc φ₀ φ₁) := by
  set ψ : ℝ → ℝ := fun t => m + arg (f t * circlePoint (-m)) with hψ
  have hu : ∀ t ∈ Icc t₀ t₁, ‖f t * circlePoint (-m)‖ = 1 := fun t htm => by
    rw [norm_mul, h1 t htm, norm_circlePoint, one_mul]
  have hexp : ∀ t ∈ Icc t₀ t₁, circlePoint (ψ t) = f t := by
    intro t htm
    have h2 : circlePoint (arg (f t * circlePoint (-m))) = f t * circlePoint (-m) :=
      circlePoint_arg (hu t htm)
    rw [hψ, circlePoint_add, h2, mul_left_comm, ← circlePoint_add]
    simp [circlePoint]
  have hcont : ContinuousOn ψ (Icc t₀ t₁) := by
    refine continuousOn_const.add (ContinuousOn.comp (t := slitPlane)
      (fun z hz => (Complex.continuousAt_arg hz).continuousWithinAt)
      (hf.mul continuousOn_const) fun t htm => ?_)
    refine mem_slitPlane_of_norm_eq_one (hu t htm) fun h => havoid t htm ?_
    have h2 : f t * circlePoint (-m) = -1 := h
    have h3 : circlePoint (-m) * circlePoint m = 1 := by
      rw [← circlePoint_add]
      simp [circlePoint]
    have h4 : circlePoint π = -1 := by
      simp [circlePoint]
    rw [circlePoint_add, h4, ← h2, mul_left_comm, mul_comm (circlePoint m), h3, mul_one]
  have hψ0 : ψ t₀ = φ₀ := by
    simp only [hψ, h0f]
    rw [arg_mul_circlePoint_neg hm (by linarith)]
    ring
  have hψ1 : ψ t₁ = φ₁ := by
    simp only [hψ, h1f]
    rw [arg_mul_circlePoint_neg (by linarith) hm'.le]
    ring
  intro t htm
  refine ⟨ψ t, ⟨?_, ?_⟩, hexp t htm⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨t', ht', he⟩ := intermediate_value_Icc htm.2 (hcont.mono (Icc_subset_Icc_left htm.1))
      ⟨hlt.le, hψ1 ▸ h01⟩
    have ht'm : t' ∈ Icc t₀ t₁ := ⟨htm.1.trans ht'.1, ht'.2⟩
    have heq : t' = t₀ := hinj ht'm (left_mem_Icc.2 ht) (by rw [← hexp t' ht'm, he, h0f])
    have : t = t₀ := le_antisymm (heq ▸ ht'.1) htm.1
    rw [this, hψ0] at hlt
    exact lt_irrefl _ hlt
  · by_contra hlt
    push Not at hlt
    obtain ⟨t', ht', he⟩ := intermediate_value_Icc htm.1 (hcont.mono (Icc_subset_Icc_right htm.2))
      ⟨hψ0 ▸ h01, hlt.le⟩
    have ht'm : t' ∈ Icc t₀ t₁ := ⟨ht'.1, ht'.2.trans htm.2⟩
    have heq : t' = t₁ := hinj ht'm (right_mem_Icc.2 ht) (by rw [← hexp t' ht'm, he, h1f])
    have : t = t₁ := le_antisymm htm.2 (heq ▸ ht'.2)
    rw [this, hψ1] at hlt
    exact lt_irrefl _ hlt

/-- A continuous function on the circle that sends the arc of non-negative real part into the
arc from `φ₀` to `φ₁` and the other into the arc from `φ₁` to `φ₀ + 2π`, with the ends to the
ends, winds once. -/
theorem hasWinding_one_of_arcs {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1)) {φ₀ φ₁ : ℝ}
    (h01 : φ₀ < φ₁) (h10 : φ₁ < φ₀ + 2 * π)
    (hr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → g z ∈ arc φ₀ φ₁)
    (hl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → g z ∈ arc φ₁ (φ₀ + 2 * π))
    (hm : g (-I) = circlePoint φ₀) (hp : g I = circlePoint φ₁) : HasWinding g 1 := by
  have hmem : ∀ t : ℝ, Complex.exp (t * I) ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hgc : Continuous fun t : ℝ => g (Complex.exp (t * I)) :=
    hg.comp_continuous (by fun_prop) hmem
  set m₁ := (φ₀ + φ₁) / 2 with hm₁
  set m₂ := (φ₁ + (φ₀ + 2 * π)) / 2 with hm₂
  set θ₁ : ℝ → ℝ := fun t => m₁ + arg (g (Complex.exp (t * I)) * circlePoint (-m₁)) with hθ₁
  set θ₂ : ℝ → ℝ := fun t => m₂ + arg (g (Complex.exp (t * I)) * circlePoint (-m₂)) with hθ₂
  have key : ∀ {a b m : ℝ} {t : ℝ}, a ≤ b → b - a < 2 * π → m = (a + b) / 2 →
      g (Complex.exp (t * I)) ∈ arc a b →
      g (Complex.exp (t * I)) * circlePoint (-m) ∈ slitPlane ∧
        circlePoint (m + arg (g (Complex.exp (t * I)) * circlePoint (-m))) =
          g (Complex.exp (t * I)) / ‖g (Complex.exp (t * I))‖ := by
    rintro a b m t hab hlen rfl ⟨ψ, hψ, he⟩
    rw [← he, arg_mul_circlePoint_neg (by linarith [hψ.1]) (by linarith [hψ.2])]
    refine ⟨?_, by simp [norm_circlePoint]⟩
    refine mem_slitPlane_iff_arg.2 ⟨?_, by
      rw [← norm_ne_zero_iff, norm_mul, norm_circlePoint, norm_circlePoint]; norm_num⟩
    rw [arg_mul_circlePoint_neg (by linarith [hψ.1]) (by linarith [hψ.2])]
    intro h
    linarith [hψ.2]
  have hI : ∀ t ∈ Icc (-(π / 2)) (π / 2), g (Complex.exp (t * I)) ∈ arc φ₀ φ₁ := fun t ht =>
    hr _ (Complex.norm_exp_ofReal_mul_I t)
      (by rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
  have hJ : ∀ t ∈ Icc (π / 2) (3 * π / 2),
      g (Complex.exp (t * I)) ∈ arc φ₁ (φ₀ + 2 * π) := fun t ht =>
    hl _ (Complex.norm_exp_ofReal_mul_I t)
      (by
        rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  refine ⟨θ₁, θ₂, ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · exact continuousOn_const.add (ContinuousOn.comp (t := slitPlane)
      (fun z hz => (Complex.continuousAt_arg hz).continuousWithinAt)
      (hgc.mul continuous_const).continuousOn
      fun t ht => (key h01.le (by linarith) hm₁ (hI t ht)).1)
  · exact continuousOn_const.add (ContinuousOn.comp (t := slitPlane)
      (fun z hz => (Complex.continuousAt_arg hz).continuousWithinAt)
      (hgc.mul continuous_const).continuousOn
      fun t ht => (key h10.le (by linarith) hm₂ (hJ t ht)).1)
  · exact (key h01.le (by linarith) hm₁ (hI t ht)).2
  · exact (key h10.le (by linarith) hm₂ (hJ t ht)).2
  · simp only [hθ₁, hθ₂, ModelDisk.exp_pi_div_two_mul_I', ModelDisk.exp_three_pi_div_two_mul_I,
      ModelDisk.exp_neg_pi_div_two_mul_I, hm, hp]
    conv_lhs =>
      arg 2
      rw [← circlePoint_add_two_pi φ₀]
    rw [arg_mul_circlePoint_neg (by linarith) (by linarith),
      arg_mul_circlePoint_neg (by linarith) (by linarith),
      arg_mul_circlePoint_neg (by linarith) (by linarith),
      arg_mul_circlePoint_neg (by linarith) (by linarith)]
    push_cast
    ring

/-! ### Automorphisms of the disc -/

/-- The factor `(z - a) / (1 - conj a z)` maps the open disc into itself. -/
theorem norm_blaschke_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖blaschke a z‖ < 1 := by
  have hne := one_sub_conj_mul_ne_zero ha hz.le
  have h := normSq_one_sub_sub_normSq_sub a z
  have hpos : 0 < (1 - normSq a) * (1 - normSq z) := by
    have e1 : normSq a < 1 := by
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg a]
    have e2 : normSq z < 1 := by
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    exact mul_pos (by linarith) (by linarith)
  rw [blaschke, norm_div, div_lt_one (norm_pos_iff.2 hne)]
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- The factor `(z - a) / (1 - conj a z)` maps the closed disc into itself. -/
theorem norm_blaschke_le_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : ‖blaschke a z‖ ≤ 1 := by
  rcases hz.lt_or_eq with h | h
  · exact (norm_blaschke_lt_one ha h).le
  · exact (norm_blaschke_of_norm_eq_one ha h).le

/-- The factor for `-a` inverts the factor for `a`. -/
theorem blaschke_neg_blaschke {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    blaschke (-a) (blaschke a z) = z := by
  have hu : blaschke a z * (1 - conj a * z) = z - a := by
    rw [blaschke, div_mul_cancel₀ _ (one_sub_conj_mul_ne_zero ha hz)]
  have h3 := one_sub_conj_mul_ne_zero (a := -a) (z := blaschke a z)
    (by rwa [norm_neg]) (norm_blaschke_le_one ha hz)
  rw [blaschke, div_eq_iff h3, map_neg]
  linear_combination hu

/-- The factor `(z - a) / (1 - conj a z)` is continuous on the closed disc. -/
theorem continuousOn_blaschke {a : ℂ} (ha : ‖a‖ < 1) :
    ContinuousOn (blaschke a) (closedBall 0 1) := by
  unfold blaschke
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz =>
    one_sub_conj_mul_ne_zero ha (mem_closedBall_zero_iff.1 hz)

/-- The factor `(z - a) / (1 - conj a z)` is holomorphic on the open disc. -/
theorem differentiableOn_blaschke {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (blaschke a) (ball 0 1) := by
  unfold blaschke
  exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz =>
    one_sub_conj_mul_ne_zero ha (mem_ball_zero_iff.1 hz).le

/-- Two automorphisms of the disc differ by an automorphism. -/
theorem exists_forall_eq_comp_blaschke {a a' c c' : ℂ} (ha : ‖a‖ < 1) (ha' : ‖a'‖ < 1)
    (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) :
    ∃ a₂ c₂ : ℂ, ‖a₂‖ < 1 ∧ ‖c₂‖ = 1 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      c' * blaschke a' z = c * blaschke a (c₂ * blaschke a₂ z) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; norm_num)
  set l := c' / c with hl
  have hl1 : ‖l‖ = 1 := by rw [hl, norm_div, hc, hc', div_one]
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl1]; norm_num)
  have hlc : conj l = l⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hl1]
    simp
  set N := l + a * -conj a' with hN
  set D := 1 + conj a * l * -a' with hD
  have hN0 : N ≠ 0 := by
    intro h
    have h1 : ‖a * conj a'‖ = 1 := by
      rw [show a * conj a' = l by rw [hN] at h; linear_combination -h, hl1]
    rw [norm_mul, RCLike.norm_conj] at h1
    nlinarith [norm_nonneg a, norm_nonneg a']
  have hD0 : D ≠ 0 := by
    intro h
    have h1 : ‖conj a * l * -a'‖ = 1 := by
      rw [show conj a * l * -a' = -1 by rw [hD] at h; linear_combination h]
      simp
    rw [norm_mul, norm_mul, RCLike.norm_conj, hl1, norm_neg] at h1
    nlinarith [norm_nonneg a, norm_nonneg a']
  set a₂ := (l * a' - a) / N with ha₂
  have ha₂1 : a₂ = blaschke (-a') (-(a / l)) := by
    simp only [blaschke, ha₂, hN, map_neg, sub_neg_eq_add, neg_mul_neg]
    rw [show -(a / l) + a' = (l * a' - a) / l by field_simp; ring,
      show 1 - conj a' * (a / l) = (l + a * -conj a') / l by field_simp; ring,
      div_div_div_cancel_right₀ hl0]
  have ha₂' : ‖a₂‖ < 1 := by
    rw [ha₂1]
    refine norm_blaschke_lt_one (by rwa [norm_neg]) ?_
    rw [norm_neg, norm_div, hl1, div_one]
    exact ha
  have hND : ‖N / D‖ = 1 := by
    have e3 : l * conj l = 1 := by rw [hlc, mul_inv_cancel₀ hl0]
    have e4 : l * conj N = D := by
      simp only [hN, hD, map_add, map_mul, map_neg, conj_conj]
      linear_combination e3
    rw [← e4, norm_div, norm_mul, RCLike.norm_conj, hl1, one_mul,
      div_self (norm_ne_zero_iff.2 hN0)]
  refine ⟨a₂, N / D, ha₂', hND, fun z hz => ?_⟩
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖l * blaschke a' z‖ ≤ 1 := fun z hz => by
    rw [norm_mul, hl1, one_mul]
    exact norm_blaschke_le_one ha' hz
  have key : N / D * blaschke a₂ z = blaschke (-a) (l * blaschke a' z) := by
    have h1 := one_sub_conj_mul_ne_zero ha' hz
    have h2 := one_sub_conj_mul_ne_zero ha₂' hz
    have h3 := one_sub_conj_mul_ne_zero (a := -a) (z := l * blaschke a' z)
      (by rwa [norm_neg]) (hb z hz)
    have e1 : N * a₂ = l * a' - a := by rw [ha₂, mul_div_cancel₀ _ hN0]
    have e2 : conj N * conj a₂ = conj l * conj a' - conj a := by
      rw [← map_mul, e1, map_sub, map_mul]
    have e3 : l * conj l = 1 := by rw [hlc, mul_inv_cancel₀ hl0]
    have e5 : D * conj a₂ = conj a' - conj a * l := by
      rw [show D = l * conj N by
        simp only [hN, hD, map_add, map_mul, map_neg, conj_conj]
        linear_combination -e3, mul_assoc, e2]
      linear_combination conj a' * e3
    have hu : blaschke a' z * (1 - conj a' * z) = z - a' := by
      rw [blaschke, div_mul_cancel₀ _ h1]
    rw [map_neg] at h3
    rw [blaschke, blaschke, div_mul_div_comm, map_neg, div_eq_div_iff (mul_ne_zero hD0 h2) h3]
    refine mul_right_cancel₀ h1 ?_
    linear_combination (N * (z - a₂) * conj a * l - D * (1 - conj a₂ * z) * l) * hu
      + (-(1 - conj a' * z) + (-conj a * l) * (z - a')) * e1
      + (l * (z - a') + a * (1 - conj a' * z)) * z * e5
  rw [key]
  have h4 : blaschke a (blaschke (-a) (l * blaschke a' z)) = l * blaschke a' z := by
    simpa using blaschke_neg_blaschke (a := -a) (by rwa [norm_neg]) (hb z hz)
  rw [h4, hl]
  field_simp

/-- There is an automorphism of the disc that sends `-i` and `i` to the points of two given
angles and the two halves of the circle onto the arcs between them. -/
theorem exists_automorphism {φ₀ φ₁ : ℝ} (h01 : φ₀ < φ₁) (h10 : φ₁ < φ₀ + 2 * π) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧ c * blaschke a (-I) = circlePoint φ₀ ∧
      c * blaschke a I = circlePoint φ₁ ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → c * blaschke a z ∈ arc φ₀ φ₁) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → c * blaschke a z ∈ arc φ₁ (φ₀ + 2 * π) := by
  set β := (φ₁ - φ₀) / 2 with hβ
  set μ := (φ₀ + φ₁) / 2 with hμ
  have hs : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi (by simp only [hβ]; linarith) (by simp only [hβ]; linarith)
  set t : ℝ := -(Real.cos β / (1 + Real.sin β)) with ht
  have ht1 : |t| < 1 := by
    rw [ht, abs_neg, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + Real.sin β),
      div_lt_one (by linarith)]
    linarith [Real.abs_cos_le_one β]
  have hta : ‖(t : ℂ)‖ < 1 := by rwa [norm_real]
  set f : ℂ → ℂ := fun z => circlePoint μ * blaschke (t : ℂ) z with hf
  have hcp : ∀ γ : ℝ, circlePoint γ = (Real.cos γ : ℂ) + (Real.sin γ : ℂ) * I := fun γ => by
    rw [circlePoint, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have htE : (t : ℂ) * (1 + (Real.sin β : ℂ)) = -(Real.cos β : ℂ) := by
    have : t * (1 + Real.sin β) = -Real.cos β := by rw [ht]; field_simp
    exact_mod_cast this
  have htF : (t : ℂ) * (Real.cos β : ℂ) = (Real.sin β : ℂ) - 1 := by
    have : t * Real.cos β = Real.sin β - 1 := by
      rw [ht]
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq β]
    exact_mod_cast this
  have hbI : blaschke (t : ℂ) I = circlePoint β := by
    rw [blaschke, div_eq_iff (one_sub_conj_mul_ne_zero hta (by simp)), conj_ofReal, hcp]
    linear_combination (-1 : ℂ) * htE + I * htF + (t : ℂ) * (Real.sin β : ℂ) * I_sq
  have hbmI : blaschke (t : ℂ) (-I) = circlePoint (-β) := by
    rw [blaschke, div_eq_iff (one_sub_conj_mul_ne_zero hta (by simp)), conj_ofReal, hcp,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg (Real.sin β)]
    linear_combination (-1 : ℂ) * htE - I * htF + (t : ℂ) * (Real.sin β : ℂ) * I_sq
  have hf0 : f (-I) = circlePoint φ₀ := by
    simp only [hf, hbmI, ← circlePoint_add, hμ, hβ]
    ring_nf
  have hf1 : f I = circlePoint φ₁ := by
    simp only [hf, hbI, ← circlePoint_add, hμ, hβ]
    ring_nf
  have hcc : circlePoint μ ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_circlePoint]; norm_num)
  have hinj : InjOn f (sphere 0 1) := by
    intro z hz z' hz' h
    rw [mem_sphere_zero_iff_norm] at hz hz'
    rw [← blaschke_neg_blaschke hta hz.le, ← blaschke_neg_blaschke hta hz'.le,
      mul_left_cancel₀ hcc h]
  have hf1' : f 1 = circlePoint μ := by
    have : (1 : ℂ) - (t : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.2 (abs_lt.1 ht1).2.ne'
    simp [hf, blaschke, div_self this]
  have hfm1 : f (-1) = circlePoint (μ + π) := by
    have : (1 : ℂ) + (t : ℂ) ≠ 0 := by
      have : (1 : ℝ) + t ≠ 0 := by linarith [(abs_lt.1 ht1).1]
      exact_mod_cast this
    rw [circlePoint_add, show circlePoint π = -1 by simp [circlePoint]]
    simp only [hf, blaschke, conj_ofReal]
    congr 1
    rw [div_eq_iff (by simpa using this)]
    ring
  have hexp : ∀ s : ℝ, Complex.exp (s * I) ∈ sphere (0 : ℂ) 1 := fun s => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hfc : Continuous fun s : ℝ => f (circlePoint s) :=
    ((continuousOn_blaschke hta).mono sphere_subset_closedBall).comp_continuous
      continuous_circlePoint hexp |>.const_mul _ |>.congr fun _ => rfl
  have hnf : ∀ s : ℝ, ‖f (circlePoint s)‖ = 1 := fun s => by
    simp only [hf, norm_mul, norm_circlePoint, norm_blaschke_of_norm_eq_one hta
      (norm_circlePoint s), one_mul]
  have hinj' : ∀ t₀ t₁ : ℝ, t₁ - t₀ < 2 * π → InjOn (fun s => f (circlePoint s)) (Icc t₀ t₁) := by
    intro t₀ t₁ hlen s hs' s' hs'' h
    have h2 := hinj (hexp s) (hexp s') h
    rcases lt_trichotomy s s' with h3 | h3 | h3
    · exact absurd h2 (circlePoint_ne h3 (by linarith [hs'.1, hs''.2]))
    · exact h3
    · exact absurd h2.symm (circlePoint_ne h3 (by linarith [hs''.1, hs'.2]))
  have hI' : circlePoint (π / 2) = I := exp_pi_div_two_mul_I'
  have hI'' : circlePoint (-(π / 2)) = -I := ModelDisk.exp_neg_pi_div_two_mul_I
  have hI3 : circlePoint (3 * π / 2) = -I := exp_three_pi_div_two_mul_I
  refine ⟨(t : ℂ), circlePoint μ, hta, norm_circlePoint μ, hf0, hf1, fun z hz hre => ?_,
    fun z hz hre => ?_⟩
  · obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (-(π / 2)) (π / 2), circlePoint s = z := by
      refine ⟨arg z, ?_, ?_⟩
      · exact abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre)
      · conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
        simp [circlePoint, hz]
    refine mapsTo_arc (m := μ) hfc.continuousOn (fun s _ => hnf s)
      (hinj' _ _ (by linarith [Real.pi_pos])) (by linarith [Real.pi_pos])
      (by simp [hI'', hf0]) (by simp [hI', hf1]) (fun s hs' h => ?_)
      (by linarith) h01.le (by linarith) hs
    have h2 := hinj (hexp s) (by simp) (h.trans hfm1.symm)
    have h3 := congrArg Complex.re h2
    simp only [Complex.exp_ofReal_mul_I_re, neg_re, one_re] at h3
    linarith [Real.cos_nonneg_of_mem_Icc hs']
  · obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (π / 2) (3 * π / 2), circlePoint s = z := by
      refine ⟨arg (-z) + π, ?_, ?_⟩
      · have := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2
          (show 0 ≤ (-z).re by simpa using hre))
        constructor <;> linarith [this.1, this.2]
      · rw [circlePoint_add, show circlePoint π = -1 by simp [circlePoint]]
        have := Complex.norm_mul_exp_arg_mul_I (-z)
        rw [norm_neg, hz, ofReal_one, one_mul] at this
        rw [circlePoint, this]
        ring
    refine mapsTo_arc (m := μ + π) hfc.continuousOn (fun s _ => hnf s)
      (hinj' _ _ (by linarith [Real.pi_pos])) (by linarith [Real.pi_pos])
      (by simp [hI', hf1]) (by simp [hI3, hf0, circlePoint_add_two_pi]) (fun s hs' h => ?_)
      (by linarith) h10.le (by linarith) hs
    rw [show μ + π + π = μ + 2 * π by ring, circlePoint_add_two_pi] at h
    have h2 := hinj (hexp s) (by simp) (h.trans hf1'.symm)
    have h3 := congrArg Complex.re h2
    simp only [Complex.exp_ofReal_mul_I_re, one_re] at h3
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hs'.1 (by linarith [hs'.2])]

/-! ### Functions real on the circle -/

/-- A function continuous on the closed disc, holomorphic inside and real on the circle is
constant. -/
theorem eq_apply_zero_of_im_eq_zero {k : ℂ → ℂ} (hc : ContinuousOn k (closedBall 0 1))
    (hd : DifferentiableOn ℂ k (ball 0 1)) (hr : ∀ z : ℂ, ‖z‖ = 1 → (k z).im = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, k z = k 0 := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have bound : ∀ l : ℂ, (l = I ∨ l = -I) →
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖Complex.exp (l * k z)‖ ≤ 1 := by
    intro l hl z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => Complex.exp (l * k z))
      isBounded_ball ⟨(hd.const_mul l).cexp, by rw [hcl]; exact (hc.const_smul l).cexp⟩
      (fun w hw => ?_) (by rwa [hcl])
    rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hw
    rw [Complex.norm_exp]
    rcases hl with rfl | rfl <;> simp [hr w hw]
  have him : ∀ z ∈ closedBall (0 : ℂ) 1, (k z).im = 0 := fun z hz => by
    have h1 := bound I (Or.inl rfl) z hz
    have h2 := bound (-I) (Or.inr rfl) z hz
    rw [Complex.norm_exp, Real.exp_le_one_iff] at h1 h2
    simp at h1 h2
    linarith
  have hone : ∀ z ∈ closedBall (0 : ℂ) 1, ‖Complex.exp (I * k z)‖ = 1 := fun z hz => by
    simp [Complex.norm_exp, him z hz]
  have hmax : IsMaxOn (norm ∘ fun z => Complex.exp (I * k z)) (ball 0 1) 0 := fun z hz => by
    simp [hone z (ball_subset_closedBall hz), hone 0 (by simp)]
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
    isOpen_ball (hd.const_mul I).cexp (mem_ball_self one_pos) hmax
  have hderiv : EqOn (deriv k) 0 (ball 0 1) := by
    intro z hz
    have h1 : HasDerivAt (fun z => Complex.exp (I * k z))
        (Complex.exp (I * k z) * (I * deriv k z)) z :=
      ((hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul I).cexp
    have h2 : HasDerivAt (fun z => Complex.exp (I * k z)) 0 z :=
      (hasDerivAt_const z (Complex.exp (I * k 0))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hconst)
    have h3 := h1.unique h2
    rw [mul_eq_zero, mul_eq_zero] at h3
    exact ((h3.resolve_left (Complex.exp_ne_zero _)).resolve_left I_ne_zero)
  have hball : EqOn k (fun _ => k 0) (ball 0 1) := fun z hz =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 1).isPreconnected hd hderiv hz
      (mem_ball_self one_pos)
  exact hball.of_subset_closure hc continuousOn_const ball_subset_closedBall hcl.ge

/-- A function continuous on the closed disc and holomorphic inside with `f w = w * conj (f w)`
on the circle is affine: it is `w ↦ a + conj a * w` for `a = f 0`. -/
theorem exists_eq_affine {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hs : ∀ w : ℂ, ‖w‖ = 1 → f w = w * conj (f w)) :
    ∀ w ∈ closedBall (0 : ℂ) 1, f w = f 0 + conj (f 0) * w := by
  set a := f 0
  set h : ℂ → ℂ := dslope f 0
  set g : ℂ → ℂ := fun w => f w - conj a * w
  have hnhds : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := ball_mem_nhds 0 one_pos
  have hhd : DifferentiableOn ℂ h (ball 0 1) := (Complex.differentiableOn_dslope hnhds).2 hd
  have hhc : ContinuousOn h (closedBall 0 1) :=
    (continuousOn_dslope (closedBall_mem_nhds 0 one_pos)).2
      ⟨hc, hd.differentiableAt hnhds⟩
  have hgc : ContinuousOn g (closedBall 0 1) := hc.sub (continuousOn_const.mul continuousOn_id)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := hd.sub (differentiableOn_id.const_mul _)
  have hsl : ∀ w, w * h w = f w - a := fun w => by
    have := sub_smul_dslope f 0 w
    simpa using this
  have hcirc : ∀ w : ℂ, ‖w‖ = 1 → h w = conj (g w) := by
    intro w hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; norm_num)
    apply mul_left_cancel₀ hw0
    have h1 : w * conj w = 1 := by rw [Complex.mul_conj, normSq_eq_norm_sq, hw]; simp
    rw [hsl w]
    simp only [g, map_sub, map_mul, conj_conj]
    linear_combination hs w hw + a * h1
  have hsum := eq_apply_zero_of_im_eq_zero (hgc.add hhc) (hgd.add hhd)
    fun z hz => by simp [hcirc z hz]
  have hdif := eq_apply_zero_of_im_eq_zero ((hgc.sub hhc).const_smul I)
    ((hgd.sub hhd).const_mul I) fun z hz => by simp [hcirc z hz]
  have hg : ∀ w ∈ closedBall (0 : ℂ) 1, g w = g 0 := by
    intro w hw
    have e1 : g w + h w = g 0 + h 0 := hsum w hw
    have e2 : I * (g w - h w) = I * (g 0 - h 0) := hdif w hw
    have e3 := mul_left_cancel₀ I_ne_zero e2
    linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e3
  intro w hw
  have := hg w hw
  simp only [g, mul_zero, sub_zero] at this
  linear_combination this

end NICE

end FloerAnalysis
