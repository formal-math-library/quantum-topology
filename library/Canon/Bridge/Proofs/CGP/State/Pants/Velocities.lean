/-
The differentials of the moves of the pants at the marked points.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.Moves

/-!
# The normal vector under the moves of the pants

Along the first axis and along the vertical axis the moves of the pants keep the plane `y = 0`,
and they turn the vector `(0, 1, 0)` from the normal of the plane into the plane, always towards
the same side of the axis.

## Main results

* `CGP.PantsMoves.turnFamily_side`, `CGP.PantsMoves.turnFamily_top`: the values on the axes.
* `CGP.PantsMoves.hasDerivAt_turnFamily_side`, `CGP.PantsMoves.hasDerivAt_turnFamily_top`: the
  images of the vector `(0, 1, 0)` there.
-/

noncomputable section

open Real
open CGP.SphereAdaptor (spaceTurn turnAboutVertical turnAboutFirst normalScale verticalBoost)
open Canon.RoundPants (axisMirror)

namespace CGP.PantsMoves

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem turnAboutVertical_smul (θ k : ℝ) (v : E3) :
    turnAboutVertical θ (k • v) = k • turnAboutVertical θ v := by
  ext i
  fin_cases i <;> simp [turnAboutVertical] <;> ring

private theorem turnAboutFirst_smul (θ k : ℝ) (v : E3) :
    turnAboutFirst θ (k • v) = k • turnAboutFirst θ v := by
  ext i
  fin_cases i <;> simp [turnAboutFirst] <;> ring

private theorem normalScale_smul {k : ℝ} (hk : 0 < k) (a : ℝ) (v : E3) :
    normalScale a (k • v) = normalScale a v := by
  simp only [normalScale, PiLp.smul_apply, smul_eq_mul]
  rw [show (k * v 0) ^ 2 + a ^ 2 * ((k * v 1) ^ 2 + (k * v 2) ^ 2) =
      k ^ 2 * (v 0 ^ 2 + a ^ 2 * (v 1 ^ 2 + v 2 ^ 2)) by ring, sqrt_mul (sq_nonneg k),
    sqrt_sq hk.le]
  ext i
  fin_cases i <;> simp <;> field_simp

private theorem turnAboutVertical_rotateVertical (A B : ℝ) (v : E3) :
    turnAboutVertical A (Canon.rotateVertical B v) = turnAboutVertical (A + B) v := by
  ext i
  fin_cases i <;>
    simp [turnAboutVertical, Canon.rotateVertical, sin_add, cos_add] <;> ring

private theorem spaceTurn_rotated {k : ℝ} (hk : 0 < k) (t : ℝ) (v : E3) :
    spaceTurn t (Canon.rotateVertical (-(smoothTransition t * π)) (k • v)) =
      verticalBoost (3 * smoothTransition t / 5) (normalScale (1 + smoothTransition t)
        (turnAboutFirst (smoothTransition t * π / 2 *
            (k * turnAboutVertical (smoothTransition t * π / 2 * (k * v 2) ^ 2) v 0) ^ 2)
          (turnAboutVertical (smoothTransition t * π / 2 * (k * v 2) ^ 2) v))) := by
  simp only [spaceTurn]
  rw [Canon.rotateVertical_apply_two, turnAboutVertical_rotateVertical, turnAboutVertical_smul,
    PiLp.smul_apply, smul_eq_mul,
    show ∀ σ u : ℝ, σ * π * (1 + u ^ 2 / 2) + -(σ * π) = σ * π / 2 * u ^ 2 from fun σ u ↦ by ring,
    turnAboutFirst_smul, normalScale_smul hk, PiLp.smul_apply, smul_eq_mul]

private theorem verticalBoost_scaled {M : ℝ} (hM : M ≠ 0) (τ x y z : ℝ) :
    axisMirror (verticalBoost τ (M⁻¹ • !₂[x, y, z])) =
      (M + τ * z)⁻¹ • !₂[-x * √(1 - τ ^ 2), √(1 - τ ^ 2) * y, z + τ * M] := by
  have hd : (1 + τ * (M⁻¹ * z))⁻¹ = M * (M + τ * z)⁻¹ := by
    rw [show 1 + τ * (M⁻¹ * z) = (M + τ * z) * M⁻¹ by
      rw [add_mul, mul_inv_cancel₀ hM]; ring, mul_inv, inv_inv]
    ring
  generalize hb : √(1 - τ ^ 2) = b
  ext i
  fin_cases i <;> simp [verticalBoost, axisMirror, hd, hb] <;> field_simp

/-- The family through the scaled point, with the two rotations about the vertical axis joined. -/
theorem turnFamily_eq (t : ℝ) {p : E3} (hp : verticalScale (stretchFactor t) p ≠ 0) :
    turnFamily t p =
      let q := verticalScale (stretchFactor t) p
      let w := turnAboutVertical (smoothTransition t * π / 2 * (‖q‖⁻¹ * q 2) ^ 2) (axisMirror q)
      ‖p‖ • axisMirror (verticalBoost (3 * smoothTransition t / 5)
        (normalScale (1 + smoothTransition t)
          (turnAboutFirst (smoothTransition t * π / 2 * (‖q‖⁻¹ * w 0) ^ 2) w))) := by
  simp only []
  rw [turnFamily_apply, Canon.RoundPants.axisMirror_smul,
    spaceTurn_rotated (inv_pos.2 (norm_pos_iff.2 hp)),
    show ∀ v : E3, axisMirror v 2 = v 2 from fun v ↦ by simp [axisMirror]]

private theorem hasDerivAt_euclidean {c : ℝ → E3} {w : E3} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun u => c u i) (w i) t) : HasDerivAt c w t := by
  simpa [Function.comp_def] using ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt).comp_hasDerivAt
    t (hasDerivAt_pi.2 h)

variable (t : ℝ)

/-- Near the points `(±1, 0, 0)`, across the plane. -/
theorem turnFamily_side {x : ℝ} (hx : x ^ 2 = 1) (ε : ℝ) :
    turnFamily t !₂[x, ε, 0] =
      let a := 1 + smoothTransition t
      let τ := 3 * smoothTransition t / 5
      let θ := smoothTransition t * π / 2 / (1 + ε ^ 2)
      (√(1 + ε ^ 2) / (√(1 + a ^ 2 * ε ^ 2) + τ * (a * (ε * sin θ)))) •
        !₂[x * √(1 - τ ^ 2), √(1 - τ ^ 2) * (a * (ε * cos θ)),
          a * (ε * sin θ) + τ * √(1 + a ^ 2 * ε ^ 2)] := by
  simp only []
  set σ := smoothTransition t
  have hq : verticalScale (stretchFactor t) !₂[x, ε, 0] = !₂[x, ε, 0] := by
    ext i
    fin_cases i <;> simp [verticalScale]
  have hn : ‖(!₂[x, ε, 0] : E3)‖ = √(1 + ε ^ 2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, hx]
  have h0 : (!₂[x, ε, 0] : E3) ≠ 0 := fun h ↦ by
    have := congrArg (fun v : E3 ↦ v 0) h
    simp at this
    simp [this] at hx
  rw [turnFamily_eq t (hq.symm ▸ h0)]
  simp only [hq, hn]
  have hw : turnAboutVertical (σ * π / 2 * ((√(1 + ε ^ 2))⁻¹ * (!₂[x, ε, 0] : E3) 2) ^ 2)
      (axisMirror !₂[x, ε, 0]) = !₂[-x, ε, 0] := by
    ext i
    fin_cases i <;> simp [turnAboutVertical, axisMirror]
  rw [hw, show σ * π / 2 * ((√(1 + ε ^ 2))⁻¹ * (!₂[-x, ε, 0] : E3) 0) ^ 2 =
    σ * π / 2 / (1 + ε ^ 2) by
      simp [mul_pow, inv_pow, sq_sqrt (show (0 : ℝ) ≤ 1 + ε ^ 2 by positivity), hx,
        div_eq_mul_inv]]
  set θ := σ * π / 2 / (1 + ε ^ 2)
  set M := √(1 + (1 + σ) ^ 2 * ε ^ 2) with hM
  have hM0 : 0 < M := sqrt_pos.2 (by positivity)
  have hN : normalScale (1 + σ) (turnAboutFirst θ !₂[-x, ε, 0]) =
      M⁻¹ • !₂[-x, (1 + σ) * (ε * cos θ), (1 + σ) * (ε * sin θ)] := by
    simp only [normalScale, turnAboutFirst]
    rw [hM]
    congr 2
    · simp
      congr 1
      linear_combination hx + (1 + σ) ^ 2 * ε ^ 2 * sin_sq_add_cos_sq θ
    · ext i
      fin_cases i <;> simp <;> exact Or.inl (by ring)
  rw [hN, verticalBoost_scaled hM0.ne', smul_smul, neg_neg, ← div_eq_mul_inv]

/-- The vector `(0, 1, 0)` at the points `(±1, 0, 0)` under the moves. -/
theorem hasDerivAt_turnFamily_side {x : ℝ} (hx : x ^ 2 = 1) :
    let a := 1 + smoothTransition t
    let τ := 3 * smoothTransition t / 5
    let θ := smoothTransition t * π / 2
    HasDerivAt (fun ε : ℝ ↦ turnFamily t !₂[x, ε, 0])
      !₂[-(x * √(1 - τ ^ 2) * (τ * (a * sin θ))), √(1 - τ ^ 2) * (a * cos θ),
        a * sin θ * (1 - τ ^ 2)] 0 := by
  intro a τ θ
  rw [funext (turnFamily_side t hx)]
  simp only []
  set b := √(1 - τ ^ 2)
  have hθ : HasDerivAt (fun ε : ℝ ↦ smoothTransition t * π / 2 / (1 + ε ^ 2)) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) θ).fun_div (((hasDerivAt_id' (0 : ℝ)).pow 2).const_add 1)
      (by simp)).congr_deriv (by simp)
  have hN : HasDerivAt (fun ε : ℝ ↦ √(1 + ε ^ 2)) 0 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).pow 2).const_add 1).sqrt (by simp)).congr_deriv (by simp)
  have hM : HasDerivAt (fun ε : ℝ ↦ √(1 + a ^ 2 * ε ^ 2)) 0 0 :=
    (((((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (a ^ 2)).const_add 1).sqrt
      (by simp)).congr_deriv (by simp)
  have hs : HasDerivAt (fun ε : ℝ ↦ a * (ε * sin (smoothTransition t * π / 2 / (1 + ε ^ 2))))
      (a * sin θ) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).fun_mul hθ.sin).const_mul a).congr_deriv (by simp [θ])
  have hc : HasDerivAt (fun ε : ℝ ↦ a * (ε * cos (smoothTransition t * π / 2 / (1 + ε ^ 2))))
      (a * cos θ) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).fun_mul hθ.cos).const_mul a).congr_deriv (by simp [θ])
  have hq := hN.fun_div (hM.fun_add (hs.const_mul τ)) (by simp)
  refine hasDerivAt_euclidean fun i ↦ ?_
  fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul] <;> simp
  · exact (hq.mul_const (x * b)).congr_deriv (by simp; ring)
  · exact (hq.fun_mul (hc.const_mul b)).congr_deriv (by simp)
  · exact (hq.fun_mul (hs.fun_add (hM.const_mul τ))).congr_deriv (by simp; ring)

/-- Near the point `(0, 0, 1)`, across the plane. -/
theorem turnFamily_top (ε : ℝ) :
    turnFamily t !₂[0, ε, 1] =
      let a := 1 + smoothTransition t
      let τ := 3 * smoothTransition t / 5
      let κ := stretchFactor t
      let φ := smoothTransition t * π / 2 * κ ^ 2 / (ε ^ 2 + κ ^ 2)
      let θ := smoothTransition t * π / 2 * (ε * sin φ) ^ 2 / (ε ^ 2 + κ ^ 2)
      let L := √((ε * sin φ) ^ 2 + a ^ 2 * ((ε * cos φ) ^ 2 + κ ^ 2))
      (√(1 + ε ^ 2) / (L + τ * (a * (ε * cos φ * sin θ + κ * cos θ)))) •
        !₂[ε * sin φ * √(1 - τ ^ 2), √(1 - τ ^ 2) * (a * (ε * cos φ * cos θ - κ * sin θ)),
          a * (ε * cos φ * sin θ + κ * cos θ) + τ * L] := by
  simp only []
  set σ := smoothTransition t with hσd
  set κ := stretchFactor t with hκd
  have hκ : 0 < κ := stretchFactor_pos t
  have hq : verticalScale κ !₂[0, ε, 1] = !₂[0, ε, κ] := by
    ext i
    fin_cases i <;> simp [verticalScale]
  have h0 : verticalScale κ !₂[0, ε, 1] ≠ 0 := fun h ↦ by
    have := congrArg (fun v : E3 ↦ v 2) (hq ▸ h)
    simp at this
    exact hκ.ne' this
  rw [turnFamily_eq t h0]
  simp only []
  rw [hq, show ‖(!₂[0, ε, 1] : E3)‖ = √(1 + ε ^ 2) by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, add_comm]]
  have hn : ‖(!₂[0, ε, κ] : E3)‖ = √(ε ^ 2 + κ ^ 2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hsq : ∀ u : ℝ, σ * π / 2 * ((√(ε ^ 2 + κ ^ 2))⁻¹ * u) ^ 2 =
      σ * π / 2 * u ^ 2 / (ε ^ 2 + κ ^ 2) := fun u ↦ by
    rw [mul_pow, inv_pow, sq_sqrt (by positivity)]
    ring
  rw [hn, hsq, hsq, show (!₂[0, ε, κ] : E3) 2 = κ by simp]
  set φ := σ * π / 2 * κ ^ 2 / (ε ^ 2 + κ ^ 2)
  rw [show turnAboutVertical φ (axisMirror !₂[0, ε, κ]) = !₂[-(ε * sin φ), ε * cos φ, κ] by
    ext i
    fin_cases i <;> simp [turnAboutVertical, axisMirror] <;> ring,
    show (!₂[-(ε * sin φ), ε * cos φ, κ] : E3) 0 = -(ε * sin φ) by simp, neg_sq]
  set θ := σ * π / 2 * (ε * sin φ) ^ 2 / (ε ^ 2 + κ ^ 2)
  set L := √((ε * sin φ) ^ 2 + (1 + σ) ^ 2 * ((ε * cos φ) ^ 2 + κ ^ 2)) with hL
  have ha : 0 < 1 + σ := by linarith [smoothTransition.nonneg t]
  have hL0 : 0 < L := sqrt_pos.2 (by positivity)
  have hN : normalScale (1 + σ) (turnAboutFirst θ !₂[-(ε * sin φ), ε * cos φ, κ]) =
      L⁻¹ • !₂[-(ε * sin φ), (1 + σ) * (ε * cos φ * cos θ - κ * sin θ),
        (1 + σ) * (ε * cos φ * sin θ + κ * cos θ)] := by
    simp only [normalScale, turnAboutFirst]
    rw [hL]
    congr 2
    · simp
      congr 1
      linear_combination (1 + σ) ^ 2 * ((ε * cos φ) ^ 2 + κ ^ 2) * sin_sq_add_cos_sq θ
    · ext i
      fin_cases i <;> simp <;> exact Or.inl (by ring)
  rw [hN, verticalBoost_scaled hL0.ne', smul_smul, neg_neg, ← div_eq_mul_inv]

/-- The vector `(0, 1, 0)` at the point `(0, 0, 1)` under the moves. -/
theorem hasDerivAt_turnFamily_top :
    let a := 1 + smoothTransition t
    let τ := 3 * smoothTransition t / 5
    let φ := smoothTransition t * π / 2
    HasDerivAt (fun ε : ℝ ↦ turnFamily t !₂[0, ε, 1])
      ((√(1 - τ ^ 2) / (a * stretchFactor t * (1 + τ))) • !₂[sin φ, a * cos φ, 0]) 0 := by
  intro a τ φ
  rw [funext (turnFamily_top t)]
  simp only []
  have hκ : 0 < stretchFactor t := stretchFactor_pos t
  set κ := stretchFactor t
  set b := √(1 - τ ^ 2)
  have ha : 0 < a := by simp only [a]; linarith [smoothTransition.nonneg t]
  have hτ : 0 ≤ τ := by simp only [τ]; linarith [smoothTransition.nonneg t]
  have hi := hasDerivAt_id' (0 : ℝ)
  have hden : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 + κ ^ 2) 0 0 :=
    ((hi.pow 2).add_const _).congr_deriv (by simp)
  set φε : ℝ → ℝ := fun ε ↦ smoothTransition t * π / 2 * κ ^ 2 / (ε ^ 2 + κ ^ 2)
  have hφ0 : φε 0 = φ := by simp [φε, φ, hκ.ne']
  have hφ : HasDerivAt φε 0 0 :=
    ((hasDerivAt_const (0 : ℝ) (smoothTransition t * π / 2 * κ ^ 2)).fun_div hden
      (by simp [hκ.ne'])).congr_deriv (by simp)
  have hsφ : HasDerivAt (fun ε ↦ ε * sin (φε ε)) (sin φ) 0 :=
    (hi.fun_mul hφ.sin).congr_deriv (by simp [hφ0])
  have hcφ : HasDerivAt (fun ε ↦ ε * cos (φε ε)) (cos φ) 0 :=
    (hi.fun_mul hφ.cos).congr_deriv (by simp [hφ0])
  set θε : ℝ → ℝ := fun ε ↦
    smoothTransition t * π / 2 * (ε * sin (φε ε)) ^ 2 / (ε ^ 2 + κ ^ 2)
  have hθ0 : θε 0 = 0 := by simp [θε]
  have hθ : HasDerivAt θε 0 0 :=
    (((hsφ.pow 2).const_mul (smoothTransition t * π / 2)).fun_div hden
      (by simp [hκ.ne'])).congr_deriv (by simp)
  have hy : HasDerivAt (fun ε ↦ a * (ε * cos (φε ε) * cos (θε ε) - κ * sin (θε ε)))
      (a * cos φ) 0 :=
    (((hcφ.fun_mul hθ.cos).fun_sub (hθ.sin.const_mul κ)).const_mul a).congr_deriv
      (by simp [hθ0])
  have hz : HasDerivAt (fun ε ↦ a * (ε * cos (φε ε) * sin (θε ε) + κ * cos (θε ε))) 0 0 :=
    (((hcφ.fun_mul hθ.sin).fun_add (hθ.cos.const_mul κ)).const_mul a).congr_deriv
      (by simp [hθ0])
  have hN : HasDerivAt (fun ε : ℝ ↦ √(1 + ε ^ 2)) 0 0 :=
    (((hi.pow 2).const_add 1).sqrt (by simp)).congr_deriv (by simp)
  have hLval : √(a ^ 2 * κ ^ 2) = a * κ := by
    rw [← mul_pow, sqrt_sq (by positivity)]
  have hL : HasDerivAt (fun ε ↦ √((ε * sin (φε ε)) ^ 2 +
      a ^ 2 * ((ε * cos (φε ε)) ^ 2 + κ ^ 2))) 0 0 :=
    (((hsφ.pow 2).fun_add (((hcφ.pow 2).add_const _).const_mul (a ^ 2))).sqrt
      (by simp [ha.ne', hκ.ne'])).congr_deriv (by simp)
  have hD0 : 0 < a * κ + τ * (a * κ) := by positivity
  have hq := hN.fun_div (hL.fun_add (hz.const_mul τ)) (by simp [hθ0, hLval]; exact hD0.ne')
  refine hasDerivAt_euclidean fun i ↦ ?_
  fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul] <;> simp
  · exact (hq.fun_mul (hsφ.mul_const b)).congr_deriv (by simp [hθ0, hLval]; field_simp)
  · exact (hq.fun_mul (hy.const_mul b)).congr_deriv (by simp [hθ0, hLval]; field_simp)
  · exact (hq.fun_mul (hz.fun_add (hL.const_mul τ))).congr_deriv (by simp)

end CGP.PantsMoves

end
