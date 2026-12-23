/-
A curve that turns twice around a circle.
-/
import Canon.Lemmas.Clasper.TorusStrand

/-!
# A curve that turns twice around a circle

The curve of this file, taken on the torus with a height that dips, is the example of a strand
that crosses itself.

* `TorusStrand.turnTwice z`: the curve `t ↦ z * exp (4π i ramp t)` on the unit circle; it rests
  at `z` up to the time `1 / 4` and from the time `3 / 4` on, and turns twice around the circle
  in between, with nonzero velocity; at the time `1 / 2` it is back at `z`.

## Main statements

* `TorusStrand.contMDiff_torusTwice`, `TorusStrand.mfderiv_torusTwice_ne_zero`: the curve
  `t ↦ (turnTwice z t, w)` on the torus is smooth, and its velocity does not vanish between the
  times `1 / 4` and `3 / 4`.
-/

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace TorusStrand

/-- The curve `t ↦ z * exp (4π i ramp t)` on the unit circle: it rests at `z` up to the time
`1 / 4` and from the time `3 / 4` on, and turns twice around the circle in between. -/
def turnTwice (z : Circle) (t : ℝ) : Circle := z * Circle.exp (4 * π * ramp t)

/-- The curve `turnTwice` that starts at `Circle.exp a` is at `Circle.exp (a + 4 * π * ramp t)`
at the time `t`. -/
theorem turnTwice_exp (a t : ℝ) :
    turnTwice (Circle.exp a) t = Circle.exp (a + 4 * π * ramp t) := by
  rw [turnTwice, Circle.exp_add]

/-- The curve `turnTwice z` rests at `z` up to the time `1 / 4`. -/
theorem turnTwice_of_le (z : Circle) {t : ℝ} (h : t ≤ 1 / 4) : turnTwice z t = z := by
  rw [turnTwice, ramp_of_le h, mul_zero, Circle.exp_zero, mul_one]

/-- The curve `turnTwice z` rests at `z` from the time `3 / 4` on. -/
theorem turnTwice_of_ge (z : Circle) {t : ℝ} (h : 3 / 4 ≤ t) : turnTwice z t = z := by
  rw [turnTwice, ramp_of_ge h, mul_one, show 4 * π = 2 * π + 2 * π by ring, Circle.exp_add,
    Circle.exp_two_pi, mul_one, mul_one]

/-- At the time `1 / 2` the curve `turnTwice z` is back at `z`, after one turn. -/
theorem turnTwice_half (z : Circle) : turnTwice z (1 / 2) = z := by
  rw [turnTwice, ramp_half, show 4 * π * (1 / 2) = 2 * π by ring, Circle.exp_two_pi, mul_one]

/-- The curve `turnTwice z` on the circle is smooth. -/
theorem contMDiff_turnTwice (z : Circle) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (turnTwice z) := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  have h : turnTwice (Circle.exp a) = Circle.exp ∘ fun t => a + 4 * π * ramp t :=
    funext fun t => turnTwice_exp a t
  rw [h]
  exact contMDiff_circleExp.comp
    (contDiff_const.add (contDiff_const.mul contDiff_ramp)).contMDiff

/-- Between the times `1 / 4` and `3 / 4` the velocity of the double turn does not vanish. -/
theorem mfderiv_turnTwice_ne_zero (z : Circle) {t : ℝ} (h1 : 1 / 4 < t) (h2 : t < 3 / 4) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (turnTwice z) t ≠ 0 := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  have h : turnTwice (Circle.exp a) = Circle.exp ∘ fun t => a + 4 * π * ramp t :=
    funext fun t => turnTwice_exp a t
  have hθ : HasDerivAt (fun t => a + 4 * π * ramp t) (4 * π * deriv ramp t) t :=
    (((contDiff_ramp.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul
      (4 * π)).const_add a
  have hθ' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => a + 4 * π * ramp t) t
      (ContinuousLinearMap.toSpanSingleton ℝ (4 * π * deriv ramp t)) :=
    hθ.hasFDerivAt.hasMFDerivAt
  have hexp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp ((fun t => a + 4 * π * ramp t) t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (a + 4 * π * ramp t)) :=
    (Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt
  rw [h, (hexp.comp t hθ').mfderiv]
  intro h0
  have h3 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => L 1) h0
  change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (a + 4 * π * ramp t)
    (ContinuousLinearMap.toSpanSingleton ℝ (4 * π * deriv ramp t) (1 : ℝ)) :
      EuclideanSpace ℝ (Fin 1)) = 0 at h3
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Manifold.mfderiv_circleExp_apply] at h3
  have hpos : 0 < 4 * π * deriv ramp t := mul_pos (by positivity) (deriv_ramp_pos h1 h2)
  exact smul_ne_zero hpos.ne' (Manifold.circleExpVelocity_ne_zero _) h3

/-- The curve `t ↦ (turnTwice p.1 t, p.2)` on the torus is smooth. -/
theorem contMDiff_torusTwice (p : Circle × Circle) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun t => (turnTwice p.1 t, p.2) :=
  (contMDiff_turnTwice p.1).prodMk contMDiff_const

/-- Between the times `1 / 4` and `3 / 4` the velocity of the curve `t ↦ (turnTwice z t, w)` on
the torus does not vanish. -/
theorem mfderiv_torusTwice_ne_zero (p : Circle × Circle) {t : ℝ} (h1 : 1 / 4 < t)
    (h2 : t < 3 / 4) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun t => (turnTwice p.1 t, p.2)) t ≠ 0 := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (turnTwice p.1) t :=
    (contMDiff_turnTwice p.1).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun _ : ℝ => p.2) t := mdifferentiableAt_const
  rw [mfderiv_prodMk hf hg]
  intro h0
  apply mfderiv_turnTwice_ne_zero p.1 h1 h2
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg Prod.fst (congrArg (fun L => L v) h0)

end TorusStrand
