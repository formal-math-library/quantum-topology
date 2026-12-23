/-
Closing up an arc of `ℝ × ℝ × ℝ` to a closed curve, and the linking integral of a closed curve with
a vertical segment: it is the winding of the closed curve around the vertical line, which is
computed for closed-up arcs.
-/
import Canon.Lemmas.Analysis.GaussLinking.ArcLinking
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# Closed-up arcs and linking with a vertical segment

* `GaussLinking.arcLinking_comp_one_sub`, `GaussLinking.arcLinking_comp_neg`: reversing the arc
  or the closed curve changes the sign of the linking integral `GaussLinking.arcLinking`.
* `GaussLinking.arcLinking_vertical`, `GaussLinking.arcLinking_vertical_up`: the linking integral
  of a closed curve with a vertical segment closed up by vertical half-lines is `∓2` times the
  integral along the closed curve of the angular form around the vertical line.
* `GaussLinking.closeUp`: the closed curve obtained from an arc `γ` by running along `γ`, moving
  sideways by `(0, d, 0)`, running back along the translate of `γ`, and moving back.  It is a
  smooth closed curve of period `1`, also in families, because it stops at its four corners.
* `GaussLinking.integral_angular_upper`, `GaussLinking.integral_angular_lower`: the integral of
  the angular form along a plane curve that stays in a slit plane.
* `GaussLinking.integral_angular_closeUp_above`, `GaussLinking.integral_angular_closeUp_below`:
  the winding of a closed-up arc around a vertical line which the arc passes on one side.
-/

open MeasureTheory Set
open scoped ContDiff

namespace GaussLinking

/-! ### Reversing the curves -/
/-- Reversing the arc changes the sign of the linking integral of a closed curve and an arc, the
two unit vectors at the end points being exchanged. -/
theorem arcLinking_comp_one_sub (n₀ n₁ : ℝ × ℝ × ℝ) (T : ℝ) (β α : ℝ → ℝ × ℝ × ℝ) :
    arcLinking n₀ n₁ T β (fun v => α (1 - v)) = -arcLinking n₁ n₀ T β α := by
  have hd : ∀ v, deriv (fun v => α (1 - v)) v = -deriv α (1 - v) := fun v =>
    deriv_comp_const_sub (f := α) 1 v
  have hin : ∀ u, (∫ v in (0:ℝ)..1, gaussIntegrand (deriv β u) (deriv (fun v => α (1 - v)) v)
      (β u - α (1 - v))) =
      -∫ v in (0:ℝ)..1, gaussIntegrand (deriv β u) (deriv α v) (β u - α v) := by
    intro u
    simp only [hd, gaussIntegrand_neg_right, intervalIntegral.integral_neg]
    have := intervalIntegral.integral_comp_sub_left
      (fun w => gaussIntegrand (deriv β u) (deriv α w) (β u - α w)) (a := 0) (b := 1) 1
    simp only [sub_self, sub_zero] at this
    rw [this]
  unfold arcLinking
  simp only [hin, intervalIntegral.integral_neg, sub_self, sub_zero]
  ring

/-- The monopole potential is odd in the vector on which it is evaluated. -/
theorem monopole_neg_right (n r ξ : ℝ × ℝ × ℝ) : monopole n r (-ξ) = -monopole n r ξ := by
  simp only [monopole, det3, Prod.fst_neg, Prod.snd_neg]
  ring

/-- Running the closed curve backwards changes the sign of the linking integral of a closed curve
and an arc. -/
theorem arcLinking_comp_neg {β : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hp : Function.Periodic β T)
    (n₀ n₁ : ℝ × ℝ × ℝ) (α : ℝ → ℝ × ℝ × ℝ) :
    arcLinking n₀ n₁ T (fun s => β (-s)) α = -arcLinking n₀ n₁ T β α := by
  have hd : ∀ s, deriv (fun s => β (-s)) s = -deriv β (-s) := fun s => deriv_comp_neg β s
  have hp' := periodic_deriv hp
  have hflip : ∀ F : ℝ → ℝ, Function.Periodic F T →
      ∫ u in (0:ℝ)..T, F (-u) = ∫ u in (0:ℝ)..T, F u := by
    intro F hF
    rw [intervalIntegral.integral_comp_neg]
    have := hF.intervalIntegral_add_eq (-T) 0
    simpa using this
  unfold arcLinking
  simp only [hd, gaussIntegrand_neg_left, monopole_neg_right, intervalIntegral.integral_neg]
  rw [hflip (fun u => ∫ v in (0:ℝ)..1, gaussIntegrand (deriv β u) (deriv α v) (β u - α v))
      (fun u => by simp only [hp u, hp' u]),
    hflip (fun u => monopole n₁ (β u - α 1) (deriv β u)) (fun u => by simp only [hp u, hp' u]),
    hflip (fun u => monopole n₀ (β u - α 0) (deriv β u)) (fun u => by simp only [hp u, hp' u])]
  ring

/-! ### Linking with a vertical segment -/

/-- A vector off the vertical axis is off both vertical half-lines. -/
theorem sqrt_add_dot3_vertical_pos {r : ℝ × ℝ × ℝ} (hr : r.1 ≠ 0 ∨ r.2.1 ≠ 0) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : 0 < Real.sqrt (dot3 r r) + dot3 (0, 0, ε) r := by
  have h1 : dot3 (0, 0, ε) r = ε * r.2.2 := by simp [dot3]
  have h2 : (ε * r.2.2) ^ 2 < dot3 r r := by
    have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
    have : 0 < r.1 ^ 2 + r.2.1 ^ 2 := by rcases hr with h | h <;> positivity
    rw [mul_pow, hε2, dot3]
    nlinarith
  have h3 : |ε * r.2.2| < Real.sqrt (dot3 r r) :=
    Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; exact h2)
  rw [h1]
  linarith [neg_abs_le (ε * r.2.2)]

/-- A primitive of `h / (c + (a + h v)²)^(3/2)`. -/
theorem hasDerivAt_div_sqrt_add_sq {c : ℝ} (hc : 0 < c) (a h v : ℝ) :
    HasDerivAt (fun v => (a + h * v) / (c * Real.sqrt (c + (a + h * v) ^ 2)))
      (h / Real.sqrt (c + (a + h * v) ^ 2) ^ 3) v := by
  have hq : 0 < c + (a + h * v) ^ 2 := by positivity
  have hw : HasDerivAt (fun v => a + h * v) h v := by
    simpa using ((hasDerivAt_id v).const_mul h).const_add a
  have hq' : HasDerivAt (fun v => c + (a + h * v) ^ 2) (2 * (a + h * v) * h) v := by
    simpa using (hw.pow 2).const_add c
  have hs := (hq'.sqrt hq.ne').const_mul c
  have hS : 0 < Real.sqrt (c + (a + h * v) ^ 2) := Real.sqrt_pos.2 hq
  have hd := hw.div hs (mul_pos hc hS).ne'
  refine HasDerivAt.congr_deriv hd ?_
  have hsq := Real.sq_sqrt hq.le
  set S := Real.sqrt (c + (a + h * v) ^ 2) with hSdef
  field_simp
  linear_combination h * hsq

/-- The field of a vertical segment and its two vertical half-lines: for a point `p` off the
vertical line over `(x₀, 0)` and a vector `ξ`, the integral of the Gauss integrand along the
segment from `(x₀, 0, h)` to `(x₀, 0, 0)`, corrected by the monopole potentials of the two end
points, is `-2` times the angular form around that line. -/
theorem integral_gaussIntegrand_vertical {x₀ : ℝ} (h : ℝ) (p ξ : ℝ × ℝ × ℝ)
    (hp : p.1 - x₀ ≠ 0 ∨ p.2.1 ≠ 0) :
    (∫ v in (0:ℝ)..1, gaussIntegrand ξ (0, 0, -h) (p - (x₀, 0, h * (1 - v))))
      - monopole (0, 0, 1) (p - (x₀, 0, 0)) ξ + monopole (0, 0, -1) (p - (x₀, 0, h)) ξ =
      -2 * (((p.1 - x₀) * ξ.2.1 - p.2.1 * ξ.1) / ((p.1 - x₀) ^ 2 + p.2.1 ^ 2)) := by
  obtain ⟨p₁, p₂, Z⟩ := p
  obtain ⟨ξ₁, ξ₂, ξ₃⟩ := ξ
  simp only at hp ⊢
  set X := p₁ - x₀ with hX
  have hρ : 0 < X ^ 2 + p₂ ^ 2 := by rcases hp with h | h <;> positivity
  have hq : ∀ w : ℝ, 0 < X ^ 2 + p₂ ^ 2 + w ^ 2 := fun w => by positivity
  have hF : ∀ v : ℝ, HasDerivAt
      (fun v => (Z - h + h * v) / ((X ^ 2 + p₂ ^ 2) *
        Real.sqrt (X ^ 2 + p₂ ^ 2 + (Z - h + h * v) ^ 2)))
      (h / Real.sqrt (X ^ 2 + p₂ ^ 2 + (Z - h + h * v) ^ 2) ^ 3) v :=
    fun v => hasDerivAt_div_sqrt_add_sq hρ (Z - h) h v
  have hK : ∀ v : ℝ, gaussIntegrand (ξ₁, ξ₂, ξ₃) (0, 0, -h) ((p₁, p₂, Z) - (x₀, 0, h * (1 - v))) =
      -(X * ξ₂ - p₂ * ξ₁) * (h / Real.sqrt (X ^ 2 + p₂ ^ 2 + (Z - h + h * v) ^ 2) ^ 3) := by
    intro v
    have h1 : det3 (ξ₁, ξ₂, ξ₃) (0, 0, -h) ((p₁, p₂, Z) - (x₀, 0, h * (1 - v))) =
        -(X * ξ₂ - p₂ * ξ₁) * h := by
      simp only [det3, Prod.fst_sub, Prod.snd_sub, hX]; ring
    have h2 : dot3 ((p₁, p₂, Z) - (x₀, 0, h * (1 - v))) ((p₁, p₂, Z) - (x₀, 0, h * (1 - v))) =
        X ^ 2 + p₂ ^ 2 + (Z - h + h * v) ^ 2 := by
      simp only [dot3, Prod.fst_sub, Prod.snd_sub, hX]; ring
    rw [gaussIntegrand, h1, h2, mul_div_assoc]
  have hcont : Continuous fun v : ℝ =>
      h / Real.sqrt (X ^ 2 + p₂ ^ 2 + (Z - h + h * v) ^ 2) ^ 3 :=
    continuous_const.div (by fun_prop) fun v => (pow_pos (Real.sqrt_pos.2 (hq _)) 3).ne'
  have hint : (∫ v in (0:ℝ)..1, gaussIntegrand (ξ₁, ξ₂, ξ₃) (0, 0, -h)
      ((p₁, p₂, Z) - (x₀, 0, h * (1 - v)))) =
      -(X * ξ₂ - p₂ * ξ₁) * (Z / ((X ^ 2 + p₂ ^ 2) * Real.sqrt (X ^ 2 + p₂ ^ 2 + Z ^ 2)) -
        (Z - h) / ((X ^ 2 + p₂ ^ 2) * Real.sqrt (X ^ 2 + p₂ ^ 2 + (Z - h) ^ 2))) := by
    simp only [hK, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v)
      (hcont.intervalIntegrable 0 1)]
    simp
  -- the two potentials
  have hM₁ : monopole (0, 0, 1) ((p₁, p₂, Z) - (x₀, 0, 0)) (ξ₁, ξ₂, ξ₃) =
      (X * ξ₂ - p₂ * ξ₁) / (Real.sqrt (X ^ 2 + p₂ ^ 2 + Z ^ 2) *
        (Real.sqrt (X ^ 2 + p₂ ^ 2 + Z ^ 2) + Z)) := by
    have h1 : det3 (0, 0, 1) ((p₁, p₂, Z) - (x₀, 0, 0)) (ξ₁, ξ₂, ξ₃) = X * ξ₂ - p₂ * ξ₁ := by
      simp only [det3, Prod.fst_sub, Prod.snd_sub, hX]; ring
    have h2 : dot3 ((p₁, p₂, Z) - (x₀, 0, 0)) ((p₁, p₂, Z) - (x₀, 0, 0)) =
        X ^ 2 + p₂ ^ 2 + Z ^ 2 := by
      simp only [dot3, Prod.fst_sub, Prod.snd_sub, hX]; ring
    have h3 : dot3 (0, 0, 1) ((p₁, p₂, Z) - (x₀, 0, 0)) = Z := by
      simp only [dot3, Prod.fst_sub, Prod.snd_sub]; ring
    rw [monopole, h1, h2, h3]
  have hM₀ : monopole (0, 0, -1) ((p₁, p₂, Z) - (x₀, 0, h)) (ξ₁, ξ₂, ξ₃) =
      -(X * ξ₂ - p₂ * ξ₁) / (Real.sqrt (X ^ 2 + p₂ ^ 2 + (Z - h) ^ 2) *
        (Real.sqrt (X ^ 2 + p₂ ^ 2 + (Z - h) ^ 2) + (h - Z))) := by
    have h1 : det3 (0, 0, -1) ((p₁, p₂, Z) - (x₀, 0, h)) (ξ₁, ξ₂, ξ₃) = -(X * ξ₂ - p₂ * ξ₁) := by
      simp only [det3, Prod.fst_sub, Prod.snd_sub, hX]; ring
    have h2 : dot3 ((p₁, p₂, Z) - (x₀, 0, h)) ((p₁, p₂, Z) - (x₀, 0, h)) =
        X ^ 2 + p₂ ^ 2 + (Z - h) ^ 2 := by
      simp only [dot3, Prod.fst_sub, Prod.snd_sub, hX]; ring
    have h3 : dot3 (0, 0, -1) ((p₁, p₂, Z) - (x₀, 0, h)) = h - Z := by
      simp only [dot3, Prod.fst_sub, Prod.snd_sub]; ring
    rw [monopole, h1, h2, h3]
  rw [hint, hM₁, hM₀]
  -- the algebraic identity
  have key : ∀ w : ℝ, 0 < Real.sqrt (X ^ 2 + p₂ ^ 2 + w ^ 2) ∧
      0 < Real.sqrt (X ^ 2 + p₂ ^ 2 + w ^ 2) + w ∧
      Real.sqrt (X ^ 2 + p₂ ^ 2 + w ^ 2) ^ 2 = X ^ 2 + p₂ ^ 2 + w ^ 2 := by
    intro w
    have hS := Real.sqrt_pos.2 (hq w)
    have hsq := Real.sq_sqrt (hq w).le
    have habs : |w| < Real.sqrt (X ^ 2 + p₂ ^ 2 + w ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
    exact ⟨hS, by linarith [neg_abs_le w], hsq⟩
  obtain ⟨hS₁, hT₁, hsq₁⟩ := key Z
  obtain ⟨hS₀, hT₀, hsq₀⟩ := key (h - Z)
  have e0 : X ^ 2 + p₂ ^ 2 + (Z - h) ^ 2 = X ^ 2 + p₂ ^ 2 + (h - Z) ^ 2 := by ring
  rw [e0]
  set S₁ := Real.sqrt (X ^ 2 + p₂ ^ 2 + Z ^ 2) with hS₁def
  set S₀ := Real.sqrt (X ^ 2 + p₂ ^ 2 + (h - Z) ^ 2) with hS₀def
  have a₁ : 1 / (S₁ * (S₁ + Z)) = (S₁ - Z) / (S₁ * (X ^ 2 + p₂ ^ 2)) := by
    rw [div_eq_div_iff (mul_pos hS₁ hT₁).ne' (mul_pos hS₁ hρ).ne']
    linear_combination (-S₁) * hsq₁
  have a₀ : 1 / (S₀ * (S₀ + (h - Z))) = (S₀ - (h - Z)) / (S₀ * (X ^ 2 + p₂ ^ 2)) := by
    rw [div_eq_div_iff (mul_pos hS₀ hT₀).ne' (mul_pos hS₀ hρ).ne']
    linear_combination (-S₀) * hsq₀
  have b₁ : (X * ξ₂ - p₂ * ξ₁) / (S₁ * (S₁ + Z)) =
      (X * ξ₂ - p₂ * ξ₁) * ((S₁ - Z) / (S₁ * (X ^ 2 + p₂ ^ 2))) := by
    rw [← a₁]; ring
  have b₀ : -(X * ξ₂ - p₂ * ξ₁) / (S₀ * (S₀ + (h - Z))) =
      -(X * ξ₂ - p₂ * ξ₁) * ((S₀ - (h - Z)) / (S₀ * (X ^ 2 + p₂ ^ 2))) := by
    rw [← a₀]; ring
  rw [b₁, b₀]
  field_simp
  ring

/-- **Linking with a vertical segment is winding.** The linking integral of a closed curve `β`
that stays off the vertical line over `(x₀, 0)` with the segment of that line run downwards from
the height `h` to the height `0`, closed up by the two vertical half-lines, is `-2` times the
integral along `β` of the angular form around the line. -/
theorem arcLinking_vertical {β : ℝ → ℝ × ℝ × ℝ} {x₀ : ℝ} (h T : ℝ) (hβ : ContDiff ℝ 1 β)
    (hoff : ∀ u, (β u).1 - x₀ ≠ 0 ∨ (β u).2.1 ≠ 0) :
    arcLinking (0, 0, -1) (0, 0, 1) T β (fun v => (x₀, 0, h * (1 - v))) =
      -2 * ∫ u in (0:ℝ)..T, (((β u).1 - x₀) * (deriv β u).2.1 - (β u).2.1 * (deriv β u).1) /
        (((β u).1 - x₀) ^ 2 + (β u).2.1 ^ 2) := by
  have hα : ∀ v : ℝ, HasDerivAt (fun v : ℝ => ((x₀, 0, h * (1 - v)) : ℝ × ℝ × ℝ))
      (0, 0, -h) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℝ => h * (1 - v)) (-h) v := by
      simpa using ((hasDerivAt_id v).const_sub 1).const_mul h
    exact (hasDerivAt_const v x₀).prodMk ((hasDerivAt_const v (0 : ℝ)).prodMk h1)
  have hd : ∀ v : ℝ, deriv (fun v : ℝ => ((x₀, 0, h * (1 - v)) : ℝ × ℝ × ℝ)) v = (0, 0, -h) :=
    fun v => (hα v).deriv
  have hc : Continuous β := hβ.continuous
  have hc' : Continuous (deriv β) := hβ.continuous_deriv le_rfl
  have hne : ∀ (u : ℝ) (q : ℝ × ℝ × ℝ), q.1 = x₀ → q.2.1 = 0 → β u - q ≠ 0 := by
    intro u q h1 h2 e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) e
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, h1, h2, sub_zero]
      at e1 e2
    rcases hoff u with h | h
    · exact h e1
    · exact h e2
  have hoff' : ∀ (u : ℝ) (q : ℝ × ℝ × ℝ), q.1 = x₀ → q.2.1 = 0 →
      (β u - q).1 ≠ 0 ∨ (β u - q).2.1 ≠ 0 := by
    intro u q h1 h2
    simpa only [Prod.fst_sub, Prod.snd_sub, h1, h2, sub_zero] using hoff u
  have hA : Continuous fun u => ∫ v in (0:ℝ)..1,
      gaussIntegrand (deriv β u) (0, 0, -h) (β u - (x₀, 0, h * (1 - v))) := by
    have hK : Continuous fun q : ℝ × ℝ =>
        gaussIntegrand (deriv β q.1) (0, 0, -h) (β q.1 - (x₀, 0, h * (1 - q.2))) := by
      have hq : Continuous fun q : ℝ × ℝ =>
          (deriv β q.1, ((0, 0, -h) : ℝ × ℝ × ℝ), β q.1 - (x₀, 0, h * (1 - q.2))) := by
        fun_prop
      exact continuousOn_gaussIntegrand.comp_continuous hq fun q => hne q.1 _ rfl rfl
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (u : ℝ) v => gaussIntegrand (deriv β u) (0, 0, -h)
        (β u - (x₀, 0, h * (1 - v)))) hK 0 1
  have hB : Continuous fun u => monopole (0, 0, 1) (β u - (x₀, 0, 0)) (deriv β u) :=
    continuous_monopole (hc.sub continuous_const) hc' fun u =>
      sqrt_add_dot3_vertical_pos (hoff' u _ rfl rfl) (Or.inl rfl)
  have hC : Continuous fun u => monopole (0, 0, -1) (β u - (x₀, 0, h)) (deriv β u) :=
    continuous_monopole (hc.sub continuous_const) hc' fun u =>
      sqrt_add_dot3_vertical_pos (hoff' u _ rfl rfl) (Or.inr rfl)
  unfold arcLinking
  simp only [hd, sub_self, mul_zero, sub_zero, mul_one]
  have h1 := intervalIntegral.integral_sub (μ := volume) (hA.intervalIntegrable 0 T)
    (hB.intervalIntegrable 0 T)
  have h2 := intervalIntegral.integral_add (μ := volume)
    (f := fun u => (∫ v in (0:ℝ)..1, gaussIntegrand (deriv β u) (0, 0, -h)
      (β u - (x₀, 0, h * (1 - v)))) - monopole (0, 0, 1) (β u - (x₀, 0, 0)) (deriv β u))
    ((hA.sub hB).intervalIntegrable 0 T) (hC.intervalIntegrable 0 T)
  rw [← h1, ← h2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  exact integral_gaussIntegrand_vertical h (β u) (deriv β u) (hoff u)

/-- The linking integral of a closed curve `β` that stays off the vertical line over `(x₀, 0)`
with the segment of that line run upwards from the height `0` to the height `h`, closed up by the
two vertical half-lines, is twice the integral along `β` of the angular form around the line. -/
theorem arcLinking_vertical_up {β : ℝ → ℝ × ℝ × ℝ} {x₀ : ℝ} (h T : ℝ) (hβ : ContDiff ℝ 1 β)
    (hoff : ∀ u, (β u).1 - x₀ ≠ 0 ∨ (β u).2.1 ≠ 0) :
    arcLinking (0, 0, 1) (0, 0, -1) T β (fun v => (x₀, 0, h * v)) =
      2 * ∫ u in (0:ℝ)..T, (((β u).1 - x₀) * (deriv β u).2.1 - (β u).2.1 * (deriv β u).1) /
        (((β u).1 - x₀) ^ 2 + (β u).2.1 ^ 2) := by
  have e : (fun v : ℝ => ((x₀, 0, h * v) : ℝ × ℝ × ℝ)) =
      fun v => (x₀, 0, h * (1 - (1 - v))) := by
    funext v
    simp
  have key := arcLinking_comp_one_sub (0, 0, 1) (0, 0, -1) T β
    (fun w : ℝ => ((x₀, 0, h * (1 - w)) : ℝ × ℝ × ℝ))
  rw [e, key, arcLinking_vertical h T hβ hoff]
  ring


/-! ### Closing up an arc -/

/-- The parameter along the arc of the closed-up curve of an arc: a function of period `1` with
values in `[0, 1]`. -/
noncomputable def closeParam (t : ℝ) : ℝ :=
  Real.smoothTransition (1 / 2 + Real.sin (2 * Real.pi * t))

/-- The fraction of the sideways offset reached by the closed-up curve of an arc: a function of
period `1` with values in `[0, 1]`. -/
noncomputable def closeOffset (t : ℝ) : ℝ :=
  Real.smoothTransition (1 / 2 - Real.cos (2 * Real.pi * t))

/-- The closed-up curve of an arc `γ`, with offset `d` in the direction of the second coordinate:
the closed curve of period `1` that runs along `γ` from `γ 0` to `γ 1`, moves straight from `γ 1`
to `γ 1 + (0, d, 0)`, runs back along the translate of `γ` by `(0, d, 0)`, and moves straight
from `γ 0 + (0, d, 0)` to `γ 0`.  It stops at the four corners, so that it is as smooth as
`γ`. -/
noncomputable def closeUp (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  γ (closeParam t) + (0, d * closeOffset t, 0)

/-- The parameter along the arc stays in `[0, 1]`. -/
theorem closeParam_mem_Icc (t : ℝ) : closeParam t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The fraction of the offset stays in `[0, 1]`. -/
theorem closeOffset_mem_Icc (t : ℝ) : closeOffset t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The parameter along the arc is a smooth function. -/
theorem contDiff_closeParam : ContDiff ℝ ∞ closeParam := by
  unfold closeParam
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The fraction of the offset is a smooth function. -/
theorem contDiff_closeOffset : ContDiff ℝ ∞ closeOffset := by
  unfold closeOffset
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The parameter along the arc has period `1`. -/
theorem closeParam_periodic : Function.Periodic closeParam 1 := by
  intro t
  simp only [closeParam, mul_add, mul_one, Real.sin_add_two_pi]

/-- The fraction of the offset has period `1`. -/
theorem closeOffset_periodic : Function.Periodic closeOffset 1 := by
  intro t
  simp only [closeOffset, mul_add, mul_one, Real.cos_add_two_pi]

/-- At every time the closed-up curve is on the arc, on its translate, or on one of the two
straight pieces through the end points of the arc. -/
theorem closeOffset_or_closeParam (t : ℝ) :
    closeOffset t = 0 ∨ closeOffset t = 1 ∨ closeParam t = 0 ∨ closeParam t = 1 := by
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rcases le_or_gt (1 / 2) (Real.cos (2 * Real.pi * t)) with hc | hc
  · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))
  rcases le_or_gt (Real.cos (2 * Real.pi * t)) (-(1 / 2)) with hc' | hc'
  · exact Or.inr (Or.inl (Real.smoothTransition.one_of_one_le (by linarith)))
  have hs : 1 / 4 < Real.sin (2 * Real.pi * t) ^ 2 := by nlinarith
  rcases le_or_gt (Real.sin (2 * Real.pi * t)) 0 with h0 | h0
  · refine Or.inr (Or.inr (Or.inl (Real.smoothTransition.zero_of_nonpos ?_)))
    nlinarith
  · refine Or.inr (Or.inr (Or.inr (Real.smoothTransition.one_of_one_le ?_)))
    nlinarith

/-- The closed-up curve has period `1`. -/
theorem closeUp_periodic (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) : Function.Periodic (closeUp d γ) 1 := by
  intro t
  simp only [closeUp, closeParam_periodic t, closeOffset_periodic t]

/-- The closed-up curves of a family of arcs that is differentiable of some order in the
parameter of the family and the parameter of the arc are differentiable of the same order in the
parameter of the family and the time. -/
theorem contDiff_closeUp_family {n : ℕ∞} (d : ℝ) {g : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hg : ContDiff ℝ n (fun p : ℝ × ℝ => g p.1 p.2)) :
    ContDiff ℝ n (fun p : ℝ × ℝ => closeUp d (g p.1) p.2) := by
  have hP : ContDiff ℝ n closeParam := contDiff_closeParam.of_le (by exact_mod_cast le_top)
  have hO : ContDiff ℝ n closeOffset := contDiff_closeOffset.of_le (by exact_mod_cast le_top)
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ => g p.1 (closeParam p.2)) :=
    hg.comp (contDiff_fst.prodMk (hP.comp contDiff_snd))
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ => ((0, d * closeOffset p.2, 0) : ℝ × ℝ × ℝ)) :=
    contDiff_const.prodMk ((contDiff_const.mul (hO.comp contDiff_snd)).prodMk contDiff_const)
  exact h1.add h2

/-- The closed-up curve of an arc is as smooth as the arc. -/
theorem contDiff_closeUp {n : ℕ∞} (d : ℝ) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ n γ) :
    ContDiff ℝ n (closeUp d γ) := by
  have hP : ContDiff ℝ n closeParam := contDiff_closeParam.of_le (by exact_mod_cast le_top)
  have hO : ContDiff ℝ n closeOffset := contDiff_closeOffset.of_le (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ n (fun t : ℝ => ((0, d * closeOffset t, 0) : ℝ × ℝ × ℝ)) :=
    contDiff_const.prodMk ((contDiff_const.mul hO).prodMk contDiff_const)
  exact (hγ.comp hP).add h2

/-- Closing up commutes with the maps `(x, y, z) ↦ (f x, y, g z)`. -/
theorem closeUp_rescale (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    closeUp d (fun v => (f (γ v).1, (γ v).2.1, g (γ v).2.2)) t =
      (f (closeUp d γ t).1, (closeUp d γ t).2.1, g (closeUp d γ t).2.2) := by
  simp [closeUp]

/-- The closed-up curve of the reversed arc is the closed-up curve run backwards. -/
theorem closeUp_comp_one_sub (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    closeUp d (fun v => γ (1 - v)) t = closeUp d γ (-t) := by
  have h1 : closeParam (-t) = 1 - closeParam t := by
    rw [closeParam, closeParam, ← Real.smoothTransition_one_sub]
    congr 1
    rw [mul_neg, Real.sin_neg]
    ring
  have h2 : closeOffset (-t) = closeOffset t := by
    rw [closeOffset, closeOffset, mul_neg, Real.cos_neg]
  simp only [closeUp, h1, h2]


/-! ### The angular form in a slit plane -/

/-- The argument of a real multiple of the imaginary unit. -/
theorem arg_ofReal_mul_I (x : ℝ) :
    Complex.arg ((x : ℂ) * Complex.I) = Real.sign x * (Real.pi / 2) := by
  rcases lt_trichotomy x 0 with h | h | h
  · have e : (x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * (-Complex.I) := by push_cast; ring
    rw [e, Complex.arg_real_mul _ (neg_pos.2 h), Complex.arg_neg_I, Real.sign_of_neg h]
    ring
  · subst h
    simp
  · rw [Complex.arg_real_mul _ h, Complex.arg_I, Real.sign_of_pos h]
    ring

/-- **The angular form on the plane slit along the negative `y`-axis.** For a continuously
differentiable plane curve `(x, y)` that stays in the region `0 < y ∨ x ≠ 0` between the times
`a` and `b`, the integral of the angular form `(x y' - y x') / (x² + y²)` is the difference of
the arguments of `y - i x` at the two times. -/
theorem integral_angular_upper {x y x' y' : ℝ → ℝ} {a b : ℝ}
    (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hx' : Continuous x') (hy' : Continuous y') (h : ∀ t ∈ uIcc a b, 0 < y t ∨ x t ≠ 0) :
    ∫ t in a..b, (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2) =
      Complex.arg ((y b : ℂ) - (x b : ℂ) * Complex.I) -
        Complex.arg ((y a : ℂ) - (x a : ℂ) * Complex.I) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hw : ∀ t, HasDerivAt (fun t => (y t : ℂ) - (x t : ℂ) * Complex.I)
      ((y' t : ℂ) - (x' t : ℂ) * Complex.I) t := fun t =>
    (hy t).ofReal_comp.sub ((hx t).ofReal_comp.mul_const Complex.I)
  have hpos : ∀ t ∈ uIcc a b, 0 < x t ^ 2 + y t ^ 2 := by
    intro t ht
    rcases h t ht with h | h <;> positivity
  have hG : ∀ t ∈ uIcc a b, HasDerivAt
      (fun t => Complex.arg ((y t : ℂ) - (x t : ℂ) * Complex.I))
      ((x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2)) t := by
    intro t ht
    have hs : (y t : ℂ) - (x t : ℂ) * Complex.I ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases h t ht with h | h
      · left; simpa using h
      · right; simpa using h
    have hF := (hw t).clog_real hs
    have hI := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hF
    have e : (fun t => Complex.arg ((y t : ℂ) - (x t : ℂ) * Complex.I)) =
        (Complex.imCLM : ℂ → ℝ) ∘ fun t => Complex.log ((y t : ℂ) - (x t : ℂ) * Complex.I) := by
      funext t
      simp [Complex.log_im]
    rw [e]
    refine hI.congr_deriv ?_
    have hp := hpos t ht
    have hp' : y t * y t + x t * x t ≠ 0 := by nlinarith
    simp only [Complex.imCLM_apply, Complex.div_im, Complex.sub_im, Complex.sub_re,
      Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.mul_re, Complex.I_im,
      Complex.I_re, Complex.normSq_apply, mul_zero, mul_one, sub_zero, zero_sub, add_zero,
      neg_mul_neg]
    rw [← sub_div, div_eq_div_iff hp' hp.ne']
    ring
  have hcont : ContinuousOn (fun t => (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2))
      (uIcc a b) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hcont.intervalIntegrable]

/-- **The angular form on the plane slit along the positive `y`-axis.** For a continuously
differentiable plane curve `(x, y)` that stays in the region `y < 0 ∨ x ≠ 0` between the times
`a` and `b`, the integral of the angular form `(x y' - y x') / (x² + y²)` is the difference of
the arguments of `-y + i x` at the two times. -/
theorem integral_angular_lower {x y x' y' : ℝ → ℝ} {a b : ℝ}
    (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hx' : Continuous x') (hy' : Continuous y') (h : ∀ t ∈ uIcc a b, y t < 0 ∨ x t ≠ 0) :
    ∫ t in a..b, (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2) =
      Complex.arg (((-y b : ℝ) : ℂ) - ((-x b : ℝ) : ℂ) * Complex.I) -
        Complex.arg (((-y a : ℝ) : ℂ) - ((-x a : ℝ) : ℂ) * Complex.I) := by
  have key := integral_angular_upper (x := fun t => -x t) (y := fun t => -y t)
    (x' := fun t => -x' t) (y' := fun t => -y' t) (a := a) (b := b) (fun t => (hx t).neg)
    (fun t => (hy t).neg) hx'.neg hy'.neg (fun t ht => by
      rcases h t ht with h | h
      · left; linarith
      · right; exact neg_ne_zero.2 h)
  rw [← key]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [neg_mul_neg, neg_sq]


/-! ### The winding of a closed-up arc around a vertical line -/

/-- Around the time `0` the closed-up curve runs along the arc itself. -/
theorem closeOffset_eq_zero_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 8) : closeOffset t = 0 := by
  have hpi := Real.pi_pos
  have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi * t) := by
    rw [← Real.cos_abs (2 * Real.pi * t)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    nlinarith
  rw [Real.cos_pi_div_four] at h1
  have h2 : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- At the time `1/8` the closed-up curve is at the final point of the arc. -/
theorem closeUp_eighth (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) : closeUp d γ (1 / 8) = γ 1 := by
  have h2 : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hP : closeParam (1 / 8) = 1 := by
    rw [closeParam, show 2 * Real.pi * (1 / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hO : closeOffset (1 / 8) = 0 :=
    closeOffset_eq_zero_of_abs_le (by rw [abs_of_pos (by norm_num)])
  rw [closeUp, hP, hO]
  simp

/-- At the time `-1/8` the closed-up curve is at the initial point of the arc. -/
theorem closeUp_neg_eighth (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) : closeUp d γ (-(1 / 8)) = γ 0 := by
  have h2 : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hP : closeParam (-(1 / 8)) = 0 := by
    rw [closeParam, show 2 * Real.pi * (-(1 / 8)) = -(Real.pi / 4) by ring, Real.sin_neg,
      Real.sin_pi_div_four]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hO : closeOffset (-(1 / 8)) = 0 :=
    closeOffset_eq_zero_of_abs_le (by rw [abs_neg, abs_of_pos (by norm_num)])
  rw [closeUp, hP, hO]
  simp

/-- Between the times `1/8` and `7/8` the closed-up curve is on the translate of the arc or on
one of the two straight pieces. -/
theorem closeOffset_or_closeParam_of_mem {t : ℝ} (ht : t ∈ Icc (1 / 8 : ℝ) (7 / 8)) :
    closeOffset t = 1 ∨ closeParam t = 0 ∨ closeParam t = 1 := by
  have hpi := Real.pi_pos
  have h2 : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : Real.cos (3 * Real.pi / 4) ≤ Real.cos (2 * Real.pi * t - Real.pi) := by
    rw [← Real.cos_abs (2 * Real.pi * t - Real.pi)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four, Real.cos_sub_pi] at h1
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rcases le_or_gt (Real.cos (2 * Real.pi * t)) (-(1 / 2)) with hc | hc
  · exact Or.inl (Real.smoothTransition.one_of_one_le (by linarith))
  have hc2 : Real.cos (2 * Real.pi * t) ^ 2 ≤ 1 / 2 := by
    rcases le_or_gt 0 (Real.cos (2 * Real.pi * t)) with h0 | h0 <;> nlinarith
  have hs : 1 / 4 < Real.sin (2 * Real.pi * t) ^ 2 := by linarith
  rcases le_or_gt (Real.sin (2 * Real.pi * t)) 0 with h0 | h0
  · refine Or.inr (Or.inl (Real.smoothTransition.zero_of_nonpos ?_))
    nlinarith
  · refine Or.inr (Or.inr (Real.smoothTransition.one_of_one_le ?_))
    nlinarith

/-- The first coordinate of the closed-up curve. -/
theorem closeUp_fst (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    (closeUp d γ t).1 = (γ (closeParam t)).1 := by
  simp [closeUp]

/-- The second coordinate of the closed-up curve. -/
theorem closeUp_snd_fst (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    (closeUp d γ t).2.1 = (γ (closeParam t)).2.1 + d * closeOffset t := by
  simp [closeUp]

/-- The third coordinate of the closed-up curve. -/
theorem closeUp_snd_snd (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    (closeUp d γ t).2.2 = (γ (closeParam t)).2.2 := by
  simp [closeUp]

section Winding

variable {γ : ℝ → ℝ × ℝ × ℝ} {d x₀ : ℝ}

/-- **A closed-up arc that passes the vertical line over `(x₀, 0)` on the side of its translate
does not wind around that line.** -/
theorem integral_angular_closeUp_above (hγ : ContDiff ℝ 1 γ)
    (hA : ∀ a ∈ Icc (0:ℝ) 1, 0 < (γ a).2.1 ∨ (γ a).1 ≠ x₀)
    (hB : ∀ a ∈ Icc (0:ℝ) 1, 0 < (γ a).2.1 + d) (h0 : (γ 0).1 ≠ x₀) (h1 : (γ 1).1 ≠ x₀) :
    ∫ u in (0:ℝ)..1, (((closeUp d γ u).1 - x₀) * (deriv (closeUp d γ) u).2.1 -
      (closeUp d γ u).2.1 * (deriv (closeUp d γ) u).1) /
        (((closeUp d γ u).1 - x₀) ^ 2 + (closeUp d γ u).2.1 ^ 2) = 0 := by
  have hβ : ContDiff ℝ 1 (closeUp d γ) := contDiff_closeUp d hγ
  have hx : ∀ t, HasDerivAt (fun t => (closeUp d γ t).1 - x₀) (deriv (closeUp d γ) t).1 t :=
    fun t => (hasDerivAt_c1 (hβ.differentiable one_ne_zero t).hasDerivAt).sub_const x₀
  have hy : ∀ t, HasDerivAt (fun t => (closeUp d γ t).2.1) (deriv (closeUp d γ) t).2.1 t :=
    fun t => hasDerivAt_c2 (hβ.differentiable one_ne_zero t).hasDerivAt
  have hd : Continuous (deriv (closeUp d γ)) := hβ.continuous_deriv le_rfl
  have key := integral_angular_upper (a := 0) (b := 1) hx hy (continuous_fst.comp hd)
    ((continuous_fst.comp continuous_snd).comp hd) (fun t _ => by
      rw [closeUp_fst, closeUp_snd_fst]
      have ha := closeParam_mem_Icc t
      rcases closeOffset_or_closeParam t with h | h | h | h
      · rw [h, mul_zero, add_zero]
        rcases hA _ ha with h' | h'
        · exact Or.inl h'
        · exact Or.inr (sub_ne_zero.2 h')
      · rw [h, mul_one]
        exact Or.inl (hB _ ha)
      · rw [h]
        exact Or.inr (sub_ne_zero.2 h0)
      · rw [h]
        exact Or.inr (sub_ne_zero.2 h1))
  have hper : closeUp d γ 1 = closeUp d γ 0 := by
    simpa using closeUp_periodic d γ 0
  rw [key, hper, sub_self]

/-- **A closed-up arc that passes the vertical line over `(x₀, 0)` on the side opposite to its
translate winds around that line**: once in the positive sense if it runs from the side `x < x₀`
to the side `x > x₀`, once in the negative sense if it runs the other way, and not at all if it
starts and ends on the same side. -/
theorem integral_angular_closeUp_below (hγ : ContDiff ℝ 1 γ)
    (hA : ∀ a ∈ Icc (0:ℝ) 1, (γ a).2.1 < 0 ∨ (γ a).1 ≠ x₀)
    (hB : ∀ a ∈ Icc (0:ℝ) 1, 0 < (γ a).2.1 + d) (h0 : (γ 0).1 ≠ x₀) (h1 : (γ 1).1 ≠ x₀)
    (hy0 : (γ 0).2.1 = 0) (hy1 : (γ 1).2.1 = 0) :
    ∫ u in (0:ℝ)..1, (((closeUp d γ u).1 - x₀) * (deriv (closeUp d γ) u).2.1 -
      (closeUp d γ u).2.1 * (deriv (closeUp d γ) u).1) /
        (((closeUp d γ u).1 - x₀) ^ 2 + (closeUp d γ u).2.1 ^ 2) =
      Real.pi * (Real.sign ((γ 1).1 - x₀) - Real.sign ((γ 0).1 - x₀)) := by
  have hβ : ContDiff ℝ 1 (closeUp d γ) := contDiff_closeUp d hγ
  have hx : ∀ t, HasDerivAt (fun t => (closeUp d γ t).1 - x₀) (deriv (closeUp d γ) t).1 t :=
    fun t => (hasDerivAt_c1 (hβ.differentiable one_ne_zero t).hasDerivAt).sub_const x₀
  have hy : ∀ t, HasDerivAt (fun t => (closeUp d γ t).2.1) (deriv (closeUp d γ) t).2.1 t :=
    fun t => hasDerivAt_c2 (hβ.differentiable one_ne_zero t).hasDerivAt
  have hd : Continuous (deriv (closeUp d γ)) := hβ.continuous_deriv le_rfl
  have hd1 : Continuous fun t => (deriv (closeUp d γ) t).1 := continuous_fst.comp hd
  have hd2 : Continuous fun t => (deriv (closeUp d γ) t).2.1 :=
    (continuous_fst.comp continuous_snd).comp hd
  -- the closed-up curve stays off the line
  have hoff : ∀ t, 0 < ((closeUp d γ t).1 - x₀) ^ 2 + (closeUp d γ t).2.1 ^ 2 := by
    intro t
    rw [closeUp_fst, closeUp_snd_fst]
    have ha := closeParam_mem_Icc t
    rcases closeOffset_or_closeParam t with h | h | h | h
    · rw [h, mul_zero, add_zero]
      rcases hA _ ha with h' | h'
      · have := h'.ne
        positivity
      · have := sub_ne_zero.2 h'
        positivity
    · rw [h, mul_one]
      have := hB _ ha
      positivity
    · rw [h]
      have := sub_ne_zero.2 h0
      positivity
    · rw [h]
      have := sub_ne_zero.2 h1
      positivity
  set f : ℝ → ℝ := fun u => (((closeUp d γ u).1 - x₀) * (deriv (closeUp d γ) u).2.1 -
      (closeUp d γ u).2.1 * (deriv (closeUp d γ) u).1) /
        (((closeUp d γ u).1 - x₀) ^ 2 + (closeUp d γ u).2.1 ^ 2) with hf
  have hfc : Continuous f := by
    have hc := hβ.continuous
    have hc1 : Continuous fun t => (closeUp d γ t).1 := continuous_fst.comp hc
    have hc2 : Continuous fun t => (closeUp d γ t).2.1 :=
      (continuous_fst.comp continuous_snd).comp hc
    exact ((hc1.sub continuous_const).mul hd2 |>.sub (hc2.mul hd1)).div
      (((hc1.sub continuous_const).pow 2).add (hc2.pow 2)) fun t => (hoff t).ne'
  have hfp : Function.Periodic f 1 := by
    intro t
    simp only [hf, closeUp_periodic d γ t, periodic_deriv (closeUp_periodic d γ) t]
  -- move the interval of integration and cut it in two
  have e1 : ∫ u in (0:ℝ)..1, f u = ∫ u in (-(1 / 8) : ℝ)..(7 / 8), f u := by
    have := hfp.intervalIntegral_add_eq 0 (-(1 / 8))
    rw [zero_add] at this
    rw [this]
    norm_num
  have e2 : ∫ u in (-(1 / 8) : ℝ)..(7 / 8), f u =
      (∫ u in (-(1 / 8) : ℝ)..(1 / 8), f u) + ∫ u in (1 / 8 : ℝ)..(7 / 8), f u :=
    (intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)).symm
  -- the part along the arc
  have p1 := integral_angular_lower (a := -(1 / 8)) (b := 1 / 8) hx hy hd1 hd2 (fun t ht => by
    rw [uIcc_of_le (by norm_num)] at ht
    have hO : closeOffset t = 0 := closeOffset_eq_zero_of_abs_le (abs_le.2 ht)
    rw [closeUp_fst, closeUp_snd_fst, hO, mul_zero, add_zero]
    rcases hA _ (closeParam_mem_Icc t) with h' | h'
    · exact Or.inl h'
    · exact Or.inr (sub_ne_zero.2 h'))
  -- the part along the translate and the straight pieces
  have p2 := integral_angular_upper (a := 1 / 8) (b := 7 / 8) hx hy hd1 hd2 (fun t ht => by
    rw [uIcc_of_le (by norm_num)] at ht
    rw [closeUp_fst, closeUp_snd_fst]
    rcases closeOffset_or_closeParam_of_mem ht with h | h | h
    · rw [h, mul_one]
      exact Or.inl (hB _ (closeParam_mem_Icc t))
    · rw [h]
      exact Or.inr (sub_ne_zero.2 h0)
    · rw [h]
      exact Or.inr (sub_ne_zero.2 h1))
  have hper : closeUp d γ (7 / 8) = γ 0 := by
    have := closeUp_periodic d γ (-(1 / 8))
    rw [show (-(1 / 8) : ℝ) + 1 = 7 / 8 by norm_num] at this
    rw [this, closeUp_neg_eighth]
  rw [e1, e2]
  simp only [hf] at p1 p2 ⊢
  rw [p1, p2, closeUp_eighth, closeUp_neg_eighth, hper, hy0, hy1]
  have a1 : ∀ X : ℝ, (((-(0:ℝ) : ℝ) : ℂ) - ((-X : ℝ) : ℂ) * Complex.I) = (X : ℂ) * Complex.I := by
    intro X; push_cast; ring
  have a2 : ∀ X : ℝ, (((0:ℝ) : ℂ) - (X : ℂ) * Complex.I) = ((-X : ℝ) : ℂ) * Complex.I := by
    intro X; push_cast; ring
  rw [a1, a1, a2, a2, arg_ofReal_mul_I, arg_ofReal_mul_I, arg_ofReal_mul_I, arg_ofReal_mul_I,
    Real.sign_neg, Real.sign_neg]
  ring

end Winding

end GaussLinking
