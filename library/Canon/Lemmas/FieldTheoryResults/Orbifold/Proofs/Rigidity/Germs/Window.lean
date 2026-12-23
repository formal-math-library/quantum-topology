/-
A leg straightened in a window next to its port.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Shear

/-!
# Straightened legs stay near

A leg that is a graph over the distance `s` from the base is blended with a target curve of the
same first order at the port: the target up to the distance `e`, the leg from `2 e` on.  The new
leg is close to the port with its velocity, however small `e` is.

## Main definitions

* `FieldTheoryResults.Orbifold.Germs.hold e`: the weight of the target.
* `FieldTheoryResults.Orbifold.Germs.straightLeg`: the blended leg.

## Main results

* `FieldTheoryResults.Orbifold.Germs.exists_straightLeg_near`: it is near the port with its velocity.
-/

open RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Germs

/-- The weight of the target: one up to the distance `e` on either side, zero from `2 e` on. -/
def hold (e s : ℝ) : ℝ :=
  (1 - gate e s) * (1 - gate e (-s))

/-- The weight of the target is smooth. -/
theorem contDiff_hold (e : ℝ) : ContDiff ℝ ∞ (hold e) :=
  (contDiff_const.sub (contDiff_gate e)).mul
    (contDiff_const.sub ((contDiff_gate e).comp contDiff_neg))

/-- Outside the base the two weights add up to one. -/
theorem hold_eq {e s : ℝ} (he : 0 < e) (hs : -e ≤ s) : hold e s = 1 - gate e s := by
  rw [hold, gate_of_le he (show -s ≤ e by linarith), sub_zero, mul_one]

/-- Beyond the distance `2 e` the target has no weight. -/
theorem hold_of_ge {e s : ℝ} (he : 0 < e) (hs : 2 * e ≤ |s|) : hold e s = 0 := by
  rcases le_abs.1 hs with h | h
  · rw [hold, gate_of_ge he h, sub_self, zero_mul]
  · rw [hold, gate_of_ge he h, sub_self, mul_zero]

/-- The weight of the target takes values in the unit interval. -/
theorem hold_mem (e s : ℝ) : hold e s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := gate_mem e s
  obtain ⟨h3, h4⟩ := gate_mem e (-s)
  exact ⟨mul_nonneg (by linarith) (by linarith), mul_le_one₀ (by linarith) (by linarith)
    (by linarith)⟩

/-- The correction of the ordinate of a leg in the shear. -/
def ordinateShift (e a : ℝ) (Y X ρ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Y s - a - ρ s * (hold e s * X s)

/-- The leg with the target `H` near the port. -/
def straightLeg (e : ℝ) (top : Bool) (a : ℝ) (H Y X ρ : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (a + hold e s * (H s - a) + gate e s * ordinateShift e a Y X ρ s, fromEnd top s,
    gate e s * X s)

variable {e a m : ℝ} {top : Bool} {H Y X ρ : ℝ → ℝ}

/-- The correction of the ordinate is smooth. -/
theorem contDiff_ordinateShift (hY : ContDiff ℝ ∞ Y) (hX : ContDiff ℝ ∞ X) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (ordinateShift e a Y X ρ) :=
  (hY.sub contDiff_const).sub (hρ.mul ((contDiff_hold e).mul hX))

/-- The straightened leg is smooth. -/
theorem contDiff_straightLeg (hH : ContDiff ℝ ∞ H) (hY : ContDiff ℝ ∞ Y) (hX : ContDiff ℝ ∞ X)
    (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (straightLeg e top a H Y X ρ) :=
  ((contDiff_const.add ((contDiff_hold e).mul (hH.sub contDiff_const))).add
    ((contDiff_gate e).mul (contDiff_ordinateShift hY hX hρ))).prodMk
    ((contDiff_fromEnd top).prodMk ((contDiff_gate e).mul hX))

/-- Up to the distance `e` it is the target. -/
theorem straightLeg_of_le (he : 0 < e) {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ e) :
    straightLeg e top a H Y X ρ s = (H s, fromEnd top s, 0) := by
  simp [straightLeg, hold_eq he (show -e ≤ s by linarith), gate_of_le he hs]

/-- A weight that changes only next to `e`, times a function that vanishes to first order at
zero, is small with its derivative, uniformly in `e`. -/
theorem exists_weighted_small {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0)
    (h1 : deriv F 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ l > (0 : ℝ), ∀ (e : ℝ) (k : ℝ → ℝ), 0 < e → (∀ s, DifferentiableAt ℝ k s) →
      (∀ s, |k s| ≤ 1) → (∀ s, |deriv k s| ≤ 22 / e) → (∀ s, 2 * e < s → deriv k s = 0) →
      ∀ s ∈ Icc 0 l, |k s * F s| ≤ η ∧ |deriv (fun t => k t * F t) s| ≤ η := by
  set η' := η / 45 with hη'
  have hη'0 : 0 < η' := by positivity
  have hev : ∀ᶠ s in 𝓝 0, |deriv F s| < η' := by
    refine (hF.continuous_deriv (by simp)).abs.continuousAt.eventually_lt_const ?_
    simpa [h1] using hη'0
  obtain ⟨l, hl, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (l / 2) 1, lt_min (half_pos hl) one_pos,
    fun e k he hkd hk hk' hk0 s hs => ?_⟩
  have hs1 : s ≤ 1 := hs.2.trans (min_le_right _ _)
  have hmem : ∀ t ∈ Icc 0 s, dist t 0 < l := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2, hs.2, min_le_left (l / 2) 1]
  have hd := hF.differentiable (by simp)
  have hFs : |F s| ≤ η' * s := by
    have := (convex_Icc 0 s).norm_image_sub_le_of_norm_deriv_le (f := F) (fun t _ => hd t)
      (fun t ht => (hball (hmem t ht)).le) (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1)
    simpa [h0, Real.norm_eq_abs, abs_of_nonneg hs.1] using this
  have hF's : |deriv F s| ≤ η' := (hball (hmem s (right_mem_Icc.2 hs.1))).le
  refine ⟨?_, ?_⟩
  · rw [abs_mul]
    calc |k s| * |F s| ≤ 1 * (η' * s) := by gcongr; exact hk s
      _ ≤ η := by nlinarith [hs.1]
  · rw [((hkd s).hasDerivAt.fun_mul (hd s).hasDerivAt).deriv]
    have hb : |deriv k s * F s| ≤ 44 * η' := by
      rcases lt_or_ge (2 * e) s with h | h
      · rw [hk0 s h, zero_mul, abs_zero]
        positivity
      · rw [abs_mul]
        calc |deriv k s| * |F s| ≤ 22 / e * (η' * (2 * e)) := by
              gcongr
              · exact hk' s
              · exact hFs.trans (by gcongr)
          _ = 44 * η' := by field_simp; ring
    calc |deriv k s * F s + k s * deriv F s| ≤ |deriv k s * F s| + |k s| * |deriv F s| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul (k s)])
      _ ≤ 44 * η' + 1 * η' := by gcongr; exact hk s
      _ = η := by rw [hη']; ring

/-- Beyond `2 e` the cut-off rests. -/
theorem deriv_gate_of_gt (he : 0 < e) {s : ℝ} (hs : 2 * e < s) : deriv (gate e) s = 0 := by
  rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
    (Filter.mem_of_superset (Ioi_mem_nhds hs) fun t ht => gate_of_ge he (mem_Ioi.1 ht).le),
    deriv_const]

/-- **The straightened leg is near the port with its velocity.** -/
theorem exists_straightLeg_near (top : Bool) (hH : ContDiff ℝ ∞ H) (hY : ContDiff ℝ ∞ Y)
    (hX : ContDiff ℝ ∞ X) (hρ : ContDiff ℝ ∞ ρ) (hH0 : H 0 = a ∧ deriv H 0 = m)
    (hY0 : Y 0 = a ∧ deriv Y 0 = m) (hX0 : X 0 = 0 ∧ deriv X 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ l > (0 : ℝ), ∀ e > (0 : ℝ), ∀ s ∈ Icc 0 l,
      ‖straightLeg e top a H Y X ρ s - (a, level top, 0)‖ ≤ η ∧
      ‖deriv (straightLeg e top a H Y X ρ) s - (m, outward top, 0)‖ ≤ η := by
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨l₁, hl₁, h₁⟩ := exists_weighted_small (F := fun s => Y s - H s) (hY.sub hH)
    (by simp [hH0.1, hY0.1])
    (by rw [deriv_fun_sub (hY.differentiable (by simp) 0) (hH.differentiable (by simp) 0),
      hH0.2, hY0.2, sub_self]) hη3
  obtain ⟨l₂, hl₂, h₂⟩ := exists_weighted_small (F := fun s => ρ s * X s) (hρ.mul hX)
    (by simp [hX0.1])
    (by rw [deriv_fun_mul (hρ.differentiable (by simp) 0) (hX.differentiable (by simp) 0),
      hX0.1, hX0.2]; simp) hη3
  obtain ⟨l₃, hl₃, h₃⟩ := exists_weighted_small hX hX0.1 hX0.2 hη3
  have hev : ∀ᶠ s in 𝓝 0, |H s - a| < η / 3 ∧ |deriv H s - m| < η / 3 ∧ |s| < η := by
    refine (((hH.continuous.sub continuous_const).abs.continuousAt.eventually_lt_const
      (by simpa [hH0.1] using hη3)).and
      ((((hH.continuous_deriv (by simp)).sub continuous_const).abs.continuousAt.eventually_lt_const
      (by simpa [hH0.2] using hη3)).and (continuous_abs.continuousAt.eventually_lt_const
      (by simpa using hη))))
  obtain ⟨l₄, hl₄, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (min l₁ l₂) (min l₃ (l₄ / 2)),
    lt_min (lt_min hl₁ hl₂) (lt_min hl₃ (half_pos hl₄)), fun e he s hs => ?_⟩
  have hg : ∀ t, DifferentiableAt ℝ (gate e) t := (contDiff_gate e).differentiable (by simp)
  have hgabs : ∀ t, |gate e t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (gate_mem e t).1]
    exact (gate_mem e t).2
  have hk : ∀ t, |gate e t * (1 - gate e t)| ≤ 1 := fun t => by
    obtain ⟨b1, b2⟩ := gate_mem e t
    rw [abs_of_nonneg (mul_nonneg b1 (by linarith))]
    nlinarith
  have hk' : ∀ t, deriv (fun t => gate e t * (1 - gate e t)) t =
      deriv (gate e) t * (1 - 2 * gate e t) := fun t => by
    rw [((hg t).hasDerivAt.fun_mul ((hg t).hasDerivAt.const_sub 1)).deriv]
    ring
  obtain ⟨s1, s2⟩ := hs
  obtain ⟨m1, m2⟩ := le_min_iff.1 s2
  obtain ⟨n1, n2⟩ := le_min_iff.1 m1
  obtain ⟨n3, n4⟩ := le_min_iff.1 m2
  have b1 := h₁ e (gate e) he hg hgabs (abs_deriv_gate_le he) (fun t => deriv_gate_of_gt he) s
    ⟨s1, n1⟩
  have b2 := h₂ e (fun t => gate e t * (1 - gate e t)) he
    (fun t => (hg t).mul ((hg t).const_sub 1)) hk (fun t => by
      obtain ⟨b1, b2⟩ := gate_mem e t
      rw [hk' t, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans
        (abs_deriv_gate_le he t))
    (fun t ht => by rw [hk', deriv_gate_of_gt he ht, zero_mul]) s ⟨s1, n2⟩
  have b3 := h₃ e (gate e) he hg hgabs (abs_deriv_gate_le he) (fun t => deriv_gate_of_gt he) s
    ⟨s1, n3⟩
  obtain ⟨c1, c2, c3⟩ := hball (y := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg s1]
    linarith)
  set F := fun t => H t + gate e t * (Y t - H t) - gate e t * (1 - gate e t) * (ρ t * X t)
  have hev' : straightLeg e top a H Y X ρ =ᶠ[𝓝 s]
      fun t => (F t, fromEnd top t, gate e t * X t) := by
    filter_upwards [Ioi_mem_nhds (show -e < s by linarith)] with t ht
    have ht' : -e ≤ t := (mem_Ioi.1 ht).le
    simp only [straightLeg, ordinateShift, hold_eq he ht', F, Prod.mk.injEq, and_true]
    ring
  have hF : HasDerivAt F (deriv H s + deriv (fun t => gate e t * (Y t - H t)) s -
      deriv (fun t => gate e t * (1 - gate e t) * (ρ t * X t)) s) s := by
    refine ((hH.differentiable (by simp) s).hasDerivAt.add ?_).sub ?_
    · exact ((hg s).mul ((hY.differentiable (by simp) s).sub
        (hH.differentiable (by simp) s))).hasDerivAt
    · exact (((hg s).mul ((hg s).const_sub 1)).mul ((hρ.differentiable (by simp) s).mul
        (hX.differentiable (by simp) s))).hasDerivAt
  have hfe : HasDerivAt (fromEnd top) (outward top) s := by
    unfold fromEnd
    simpa using ((hasDerivAt_id s).const_mul (outward top)).const_add (level top)
  rw [hev'.self_of_nhds, hev'.deriv_eq, (hF.prodMk (hfe.prodMk
    ((hg s).fun_mul (hX.differentiable (by simp) s)).hasDerivAt)).deriv]
  constructor <;> simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
    max_le_iff, sub_zero, F]
  · refine ⟨?_, ?_, b3.1.trans (by linarith)⟩
    · calc |H s + gate e s * (Y s - H s) - gate e s * (1 - gate e s) * (ρ s * X s) - a|
          ≤ |H s - a| + |gate e s * (Y s - H s)| +
              |gate e s * (1 - gate e s) * (ρ s * X s)| := by
            rw [show H s + gate e s * (Y s - H s) - gate e s * (1 - gate e s) * (ρ s * X s) - a =
              (H s - a + gate e s * (Y s - H s)) - gate e s * (1 - gate e s) * (ρ s * X s) by ring]
            exact (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ η := by linarith [b1.1, b2.1]
    · rw [fromEnd, add_sub_cancel_left, abs_mul,
        show |outward top| = 1 by cases top <;> simp [outward], one_mul]
      exact c3.le
  · refine ⟨?_, by simpa using hη.le, b3.2.trans (by linarith)⟩
    calc |deriv H s + deriv (fun t => gate e t * (Y t - H t)) s -
          deriv (fun t => gate e t * (1 - gate e t) * (ρ t * X t)) s - m|
        ≤ |deriv H s - m| + |deriv (fun t => gate e t * (Y t - H t)) s| +
            |deriv (fun t => gate e t * (1 - gate e t) * (ρ t * X t)) s| := by
          rw [show ∀ p q r : ℝ, deriv H s + p - q - r = deriv H s - r + p - q from
            fun p q r => by ring]
          exact (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ η := by linarith [b1.2, b2.2]

end FieldTheoryResults.Orbifold.Germs

end
