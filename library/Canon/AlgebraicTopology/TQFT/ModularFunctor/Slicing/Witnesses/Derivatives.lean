/-
First and second derivatives of two functions on the closed ball.
-/
import Canon.Manifold.Models.ClosedBall
import Canon.Geometry.Manifold.Jet.Transversality

/-!
# Derivatives on the closed ball

In the charts of the closed unit ball the height and the squared distance from the centre become
quotients `(c + z₀) / |z - N|²`, with `N` the centre of the inversion defining the charts. This file
computes the first and second derivatives of these quotients and of functions that are given by them
in the preferred charts.

## Main results

* `ComplementaryLemmas.TetrahedronBall.mfderiv_eq`, `ComplementaryLemmas.TetrahedronBall.hessian_eq`: derivative
  and Hessian of a function on the ball from its expression in the preferred chart.
* `ComplementaryLemmas.TetrahedronBall.hasFDerivAt_frac`,
  `ComplementaryLemmas.TetrahedronBall.fderiv_fderiv_frac`: the derivatives of the quotients.
-/

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace ComplementaryLemmas.TetrahedronBall

section Chart

variable {f : ClosedBall 3 → ℝ} {p : ClosedBall 3} {F : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- In the preferred chart the function `f` is `F`. -/
def IsExpression (f : ClosedBall 3 → ℝ) (p : ClosedBall 3) (F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Prop :=
  ∀ y : EuclideanHalfSpace 3, f ((chartAt (EuclideanHalfSpace 3) p).symm y) = F y.1

/-- The function written in the preferred chart agrees with `F` on the half-space. -/
theorem IsExpression.eqOn (h : IsExpression f p F) :
    EqOn (writtenInExtChartAt (𝓡∂ 3) 𝓘(ℝ) p f) F (range (𝓡∂ 3)) := by
  rintro _ ⟨y, rfl⟩
  change f ((chartAt (EuclideanHalfSpace 3) p).symm ((𝓡∂ 3).symm ((𝓡∂ 3) y))) = _
  rw [(𝓡∂ 3).left_inv]
  exact h y

/-- The derivative of a function on the ball, from its expression in the preferred chart. -/
theorem mfderiv_eq (h : IsExpression f p F) (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ) f p)
    (hF : DifferentiableAt ℝ F (extChartAt (𝓡∂ 3) p p)) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ) f p = fderiv ℝ F (extChartAt (𝓡∂ 3) p p) := by
  have hp : extChartAt (𝓡∂ 3) p p ∈ range (𝓡∂ 3) := mem_range_self _
  rw [hf.mfderiv, fderivWithin_congr h.eqOn (h.eqOn hp)]
  exact hF.fderivWithin ((𝓡∂ 3).uniqueDiffOn _ hp)

/-- The Hessian of a function on the ball, from its expression in the preferred chart. -/
theorem hessian_eq (h : IsExpression f p F) (hF : ∀ z ∈ range (𝓡∂ 3), DifferentiableAt ℝ F z)
    (hF' : DifferentiableAt ℝ (fderiv ℝ F) (extChartAt (𝓡∂ 3) p p)) :
    hessian (𝓡∂ 3) f p = fderiv ℝ (fderiv ℝ F) (extChartAt (𝓡∂ 3) p p) := by
  have hp : extChartAt (𝓡∂ 3) p p ∈ range (𝓡∂ 3) := mem_range_self _
  have h1 : EqOn (fderivWithin ℝ (writtenInExtChartAt (𝓡∂ 3) 𝓘(ℝ) p f) (range (𝓡∂ 3)))
      (fderiv ℝ F) (range (𝓡∂ 3)) := fun z hz => by
    rw [fderivWithin_congr h.eqOn (h.eqOn hz)]
    exact (hF z hz).fderivWithin ((𝓡∂ 3).uniqueDiffOn _ hz)
  rw [hessian, fderivWithin_congr h1 (h1 hp)]
  exact hF'.fderivWithin ((𝓡∂ 3).uniqueDiffOn _ hp)

end Chart

/-! ### The quotients -/

/-- The quotient `(c + z₀) / |z - N|²`. -/
def frac (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ := (c + z 0) * (‖z - ClosedBall.pole 3‖ ^ 2)⁻¹

/-- The derivative of `frac`. -/
def dfrac (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (‖z - ClosedBall.pole 3‖ ^ 2)⁻¹ • EuclideanSpace.proj 0 -
    (2 * (c + z 0) * ((‖z - ClosedBall.pole 3‖ ^ 2) ^ 2)⁻¹) • innerSL ℝ (z - ClosedBall.pole 3)

/-- The values of `dfrac`. -/
theorem dfrac_apply (c : ℝ) (z v : EuclideanSpace ℝ (Fin 3)) : dfrac c z v =
    (‖z - ClosedBall.pole 3‖ ^ 2)⁻¹ * v 0 -
    2 * (c + z 0) * ((‖z - ClosedBall.pole 3‖ ^ 2) ^ 2)⁻¹ * ⟪z - ClosedBall.pole 3, v⟫ := by
  simp only [dfrac, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.proj_apply]

/-- The derivative of the squared distance from the centre of the inversion. -/
theorem hasFDerivAt_norm_sub_sq (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => ‖z - ClosedBall.pole 3‖ ^ 2)
    (2 • innerSL ℝ (z - ClosedBall.pole 3)) z := by
  have := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (ClosedBall.pole 3)).norm_sq
  simpa using this

/-- `dfrac` is the derivative of `frac`. -/
theorem hasFDerivAt_frac (c : ℝ) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ ClosedBall.pole 3) :
    HasFDerivAt (frac c) (dfrac c z) z := by
  have hn : ‖z - ClosedBall.pole 3‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
  have h1 :
      HasFDerivAt (fun z :
      EuclideanSpace ℝ (Fin 3) => c + z 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_add c
  have h2 := (hasDerivAt_inv hn).comp_hasFDerivAt z (hasFDerivAt_norm_sub_sq z)
  refine (h1.mul h2).congr_fderiv ?_
  ext v
  simp [dfrac]
  ring

/-- The quotients are smooth away from the centre of the inversion. -/
theorem contDiffAt_frac (c : ℝ) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ ClosedBall.pole 3) :
    ContDiffAt ℝ ∞ (frac c) z := by
  have hn : ‖z - ClosedBall.pole 3‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
  refine ContDiffAt.mul ?_ (ContDiffAt.inv ?_ hn)
  · exact contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt
  · exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt

/-- The second derivative of the quotients. -/
theorem fderiv_fderiv_frac (c : ℝ) {z : EuclideanSpace ℝ (Fin 3)} (hz :
    z ≠ ClosedBall.pole 3) (v w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ (frac c)) z v w =
      -2 * ((‖z - ClosedBall.pole 3‖ ^ 2) ^ 2)⁻¹ * (⟪z - ClosedBall.pole 3, v⟫ * w 0 +
        v 0 * ⟪z - ClosedBall.pole 3, w⟫ + (c + z 0) * ⟪v, w⟫) +
      8 * (c + z 0) * ((‖z - ClosedBall.pole 3‖ ^ 2) ^ 3)⁻¹ *
        (⟪z - ClosedBall.pole 3, v⟫ * ⟪z - ClosedBall.pole 3, w⟫) := by
  have hn : ‖z - ClosedBall.pole 3‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
  have h1 : fderiv ℝ (frac c) =ᶠ[𝓝 z] dfrac c := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    exact (hasFDerivAt_frac c hy).fderiv
  have h2 : DifferentiableAt ℝ (dfrac c) z :=
    (((contDiffAt_frac c hz).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).congr_of_eventuallyEq h1.symm
  have h3 : fderiv ℝ (dfrac c) z v w = fderiv ℝ (fun y => dfrac c y w) z v := by
    have := (h2.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).fderiv
    rw [this]
    simp
  rw [h1.fderiv_eq, h3]
  have h4 := hasFDerivAt_norm_sub_sq z
  have h5 := (hasDerivAt_inv hn).comp_hasFDerivAt z h4
  have h6 := (hasDerivAt_inv (pow_ne_zero 2 hn)).comp_hasFDerivAt z (h4.pow 2)
  have h7 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => 2 * (c + z 0))
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_add c).const_mul 2
  have h8 :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => ⟪z - ClosedBall.pole 3, w⟫)
      (innerSL ℝ w) z := by
    have h9 := (innerSL ℝ w).hasFDerivAt (x := z - ClosedBall.pole 3) |>.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (ClosedBall.pole 3))
    refine (h9.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · exact real_inner_comm _ _
    · ext; simp
  have h10 := (h5.mul_const (w 0)).sub ((h7.mul h6).mul h8)
  have h11 : (fun y => dfrac c y w) = fun y : EuclideanSpace ℝ (Fin 3) =>
      (‖y - ClosedBall.pole 3‖ ^ 2)⁻¹ * w 0 -
      2 * (c + y 0) * ((‖y - ClosedBall.pole 3‖ ^ 2) ^ 2)⁻¹ * ⟪y - ClosedBall.pole 3, w⟫ :=
    funext fun y => dfrac_apply c y w
  rw [h11]
  have h12 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h10.fderiv
  refine h12.trans ?_
  have h13 : ⟪w, v⟫ = ⟪v, w⟫ := real_inner_comm _ _
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.proj_apply,
    Pi.mul_apply, Function.comp_apply, h13]
  set N := ‖z - ClosedBall.pole 3‖ ^ 2
  field_simp
  ring

end ComplementaryLemmas.TetrahedronBall
