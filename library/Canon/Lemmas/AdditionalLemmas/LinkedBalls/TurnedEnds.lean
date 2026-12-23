/-
Annuli that are turned about their ends.
-/
import Canon.Lemmas.KhovanovStudies.Ball.MovedBall

/-!
# Annuli turned about their ends

The turn of the shell by an angle that vanishes on the two spheres, but not to first order, fixes
the points of both spheres and changes the angle at which the annulus over the unknot leaves them.

## Main definitions and results

* `AdditionalLemmas.LinkedBalls.endTurn τ`: the turns, with
  `AdditionalLemmas.LinkedBalls.isIsotopyFixing_endTurn`.
* `AdditionalLemmas.LinkedBalls.exists_notMem_image_endTurn`: they turn the annulus about its ends.
-/

open FoamCat FoamCat.BareShell FoamCat.UnitBall Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace AdditionalLemmas.LinkedBalls

/-- An angle in the square of the radius that vanishes on both spheres, but not to first order. -/
def endAngle (u : ℝ) : ℝ := (u - 1 / 4) * (1 - u)

/-- It is smooth. -/
theorem contDiff_endAngle : ContDiff ℝ ∞ endAngle :=
  (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)

/-- The turn by multiples of this angle. -/
def endTurn (τ : ℝ) : Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt :=
  angleTurnDiffeo (fun u => -(τ * endAngle u)) (contDiff_const.mul contDiff_endAngle).neg

/-- It fixes the points of both spheres. -/
theorem endTurn_eq_self (τ : ℝ) {x : Pt} (hx : ‖val x‖ = 1 / 2 ∨ ‖val x‖ = 1) :
    endTurn τ x = x :=
  angleTurn_eq_self (by rcases hx with h | h <;> rw [h] <;> norm_num [endAngle])

/-- So the turns are an isotopy that fixes the points of both spheres. -/
theorem isIsotopyFixing_endTurn :
    IsIsotopyFixing ((𝓡∂ 4).boundary Pt ∪ half '' (𝓡∂ 4).boundary Pt) endTurn := by
  refine ⟨contMDiff_angleTurn_param contDiff_endAngle, fun (x : Pt) => angleTurn_eq_self (by simp),
    fun τ x hx => endTurn_eq_self τ ?_⟩
  rw [image_half_boundary] at hx
  exact hx.symm.imp id (isBoundaryPoint_iff x).1

/-- The last coordinate of the differential of a turn, at a point where its angle vanishes. -/
theorem dVal_mfderiv_angleTurn {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {x : Pt} {κ : ℝ}
    (h0 : a (‖val x‖ ^ 2) = 0) (hκ : HasDerivAt a κ (‖val x‖ ^ 2)) (u : TangentSpace (𝓡∂ 4) x) :
    dVal (angleTurn a x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) (angleTurn a) x u) 3 =
      κ * (2 * ⟪val x, dVal x u⟫) * val x 0 + dVal x u 3 := by
  have hF := ((contDiff_angleTurnSpace ha).differentiable (by simp) (val x)).hasFDerivAt
  rw [dVal_mfderiv_of_eq (contMDiff_angleTurn ha) (coe_angleTurn a) hF]
  let p : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj
  have hθ := hκ.comp_hasFDerivAt (val x) (hasStrictFDerivAt_norm_sq (val x)).hasFDerivAt
  have h := ((p 3).hasFDerivAt.comp (val x) hF).unique
    ((hθ.sin.mul (p 0).hasFDerivAt).add (hθ.cos.mul (p 3).hasFDerivAt))
  have h' := DFunLike.congr_fun h (dVal x u)
  simp [p, h0] at h'
  rw [h']
  ring

/-- The annulus over the unknot lies in a hyperplane. -/
theorem dVal_three_eq_zero {t a b : ℝ} {w : EuclideanSpace ℝ (Fin 4)}
    (hw : w = a • sphereCurve Knot.unknot 0 t + b • deriv (sphereCurve Knot.unknot 0) t) :
    w 3 = 0 := by
  have hd := ((contDiff_sphereCurve Knot.unknot 0).differentiable (by simp) t).hasDerivAt
  have h := ((EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
    |>.comp_hasDerivAt t hd).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (KhovanovStudies.Ball.sphereCurve_unknot_apply s).2))
  simp [hw, (KhovanovStudies.Ball.sphereCurve_unknot_apply t).2,
    show deriv (sphereCurve Knot.unknot 0) t 3 = 0 from h]

/-- **Turned ends.**  At both ends of the annulus over the unknot the turn carries no positive basis
to that by the radial vector and the velocity. -/
theorem exists_notMem_image_endTurn {ρ : ℝ} (hρ : ρ = 1 / 2 ∨ ρ = 1) :
    ∃ p ∈ annuliFrames Knot.unknot, ‖val p.1.proj‖ = ρ ∧
      p ∉ Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (endTurn 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (endTurn 1)) ''
        annuliFrames Knot.unknot := by
  let c := sphereCurve Knot.unknot 0 0
  let c' := deriv (sphereCurve Knot.unknot 0) 0
  have hρ' : ρ ∈ Icc (1 / 2 : ℝ) 1 := by rcases hρ with rfl | rfl <;> norm_num
  have hn : ‖ρ • c‖ = ρ := by
    rw [norm_smul, norm_sphereCurve, mul_one, Real.norm_of_nonneg (by linarith [hρ'.1])]
  let x : Pt := retract (ρ • c)
  have hx : val x = ρ • c := coe_retract (hn.trans_le hρ'.2)
  obtain ⟨u, hu⟩ := (bijective_mfderiv_val x).2 c
  obtain ⟨v, hv⟩ := (bijective_mfderiv_val x).2 c'
  have h : ((⟨x, u⟩, ⟨x, v⟩) : TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt) ∈
      annuliFrames Knot.unknot :=
    mem_annuliFrames Knot.unknot (a₀ := 1) (a₁ := 0) (b₀ := 0) (b₁ := 1) hρ' hx
      (Eq.trans hu (by rw [one_smul, zero_smul, add_zero]))
      (Eq.trans hv (by rw [one_smul, zero_smul, zero_add])) (by norm_num)
  refine ⟨_, h, (congrArg norm hx).trans hn, ?_⟩
  rintro ⟨q, hq, e⟩
  let ℓ : TangentBundle (𝓡∂ 4) Pt → ℝ := fun w => dVal w.1 w.2 3
  have hℓ : ∀ p ∈ annuliFrames Knot.unknot, ℓ p.1 = 0 ∧ ℓ p.2 = 0 := by
    rw [annuliFrames_eq]
    rintro _ ⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, -, -, hu, hv, -, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨dVal_three_eq_zero hu, dVal_three_eq_zero hv⟩
  have hq' := hℓ q hq
  rw [annuliFrames_eq] at hq
  obtain ⟨i, t, σ, y, u', v', a₀, a₁, b₀, b₁, hσ, hy, hu', hv', hd, rfl⟩ := hq
  have hx' : ‖val x‖ = 1 / 2 ∨ ‖val x‖ = 1 := by rwa [hx, hn]
  have hyx : endTurn 1 y = x := congrArg (fun p => p.1.proj) e
  obtain rfl : y = x := (endTurn 1).injective (hyx.trans (endTurn_eq_self 1 hx').symm)
  have h0 : ρ ≠ 0 ∧ σ ≠ 0 := ⟨by linarith [hρ'.1], by linarith [hσ.1]⟩
  have hx0 : val x 0 = ρ := by
    rw [hx]
    simp [c, (KhovanovStudies.Ball.sphereCurve_unknot_apply 0).1]
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ, HasDerivAt (fun u => -(1 * endAngle u)) κ (‖val x‖ ^ 2) ∧ κ ≠ 0 := by
    refine ⟨_, ((((hasDerivAt_id (‖val x‖ ^ 2)).sub_const (1 / 4)).mul
      ((hasDerivAt_id (‖val x‖ ^ 2)).const_sub 1)).const_mul 1).neg, ?_⟩
    rcases hx' with h | h <;> rw [h] <;> norm_num
  -- a vector of the annulus that stays in its hyperplane is tangent to the sphere
  have key : ∀ (w : TangentSpace (𝓡∂ 4) x) (a b : ℝ),
      dVal x w = a • sphereCurve Knot.unknot i t + b • deriv (sphereCurve Knot.unknot i) t →
      ℓ ⟨x, w⟩ = 0 → ℓ (tangentMap (𝓡∂ 4) (𝓡∂ 4) (endTurn 1) ⟨x, w⟩) = 0 → a = 0 := by
    intro w a b hw h1 h2
    have h3 := dVal_mfderiv_angleTurn (contDiff_const.mul contDiff_endAngle).neg
      (by rcases hx' with h | h <;> rw [h] <;> norm_num [endAngle]) hκ w
    have h4 : ⟪val x, dVal x w⟫ = σ * a := by
      rw [hy, hw, inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
        inner_sphereCurve_deriv, real_inner_self_eq_norm_sq, norm_sphereCurve]
      simp
    rw [show dVal x w 3 = 0 from h1, h4, add_zero, hx0] at h3
    simpa [hκ0, h0.1, h0.2] using h3.symm.trans h2
  have ha := key u' a₀ a₁ hu' hq'.1 ((congrArg (fun p => ℓ p.1) e).trans (hℓ _ h).1)
  have hb := key v' b₀ b₁ hv' hq'.2 ((congrArg (fun p => ℓ p.2) e).trans (hℓ _ h).2)
  simp [ha, hb] at hd

end AdditionalLemmas.LinkedBalls

end
