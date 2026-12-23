/-
The map between the rows of the two spheres, extended to the pants.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.ShellMove
import Canon.Bridge.Proofs.CGP.State.SphereAdaptor.Turn
import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Moves

/-!
# The moves of the pants before their reflection

The marked points of a sphere of the first construction, seen in the mirror `y ↦ -y`, go to those of
the reflected grading sphere by quarter turns about the two axes through them, two stretches and a
boost, without a half turn; the first stretch is vertical and corrects the vector at the top. These maps form a family through the identity, read off the family
`CGP.SphereAdaptor.spaceTurn` by undoing its half turn and conjugating by the mirror `x ↦ -x`. A
positive diffeomorphism of space that is the identity off three thin shells restricts to the end
of the family on the three spheres of the round pants, scaled to them.

## Main definitions

* `CGP.PantsMoves.secondMirror`: the mirror `y ↦ -y`.
* `CGP.PantsMoves.turnFamily`, `CGP.PantsMoves.turnFamilyInv`: the family and its inverse.
* `CGP.PantsMoves.sphereBump`: a profile of a shell.

## Main results

* `CGP.PantsMoves.secondMirror_turnFamily_one`: the map in terms of the turn of the adaptors.
* `CGP.PantsMoves.exists_pantsTurn`: the moves in the three shells of the pants.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace CGP.PantsMoves

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Canon.RoundPants (axisMirror axisMirror_axisMirror axisMirror_smul norm_axisMirror)
open CGP.SphereAdaptor (spaceTurn spaceTurnInv norm_spaceTurn norm_spaceTurnInv
  spaceTurnInv_spaceTurn spaceTurn_spaceTurnInv contDiffAt_spaceTurn contDiffAt_spaceTurnInv)

private theorem norm_rotateVertical (θ : ℝ) (p : E3) : ‖Canon.rotateVertical θ p‖ = ‖p‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [Canon.rotateVertical_apply_two, Canon.rotateVertical_radius]

/-- The direction of a vector. -/
private def unit (p : E3) : E3 := ‖p‖⁻¹ • p

private theorem norm_unit {p : E3} (hp : p ≠ 0) : ‖unit p‖ = 1 := by
  rw [unit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]

private theorem unit_smul {a : ℝ} (ha : 0 < a) (p : E3) : unit (a • p) = unit p := by
  rw [unit, unit, norm_smul, Real.norm_of_nonneg ha.le, smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]

private theorem unit_smul_of_norm_eq {q : E3} {a : ℝ} (ha : 0 < a) (hq : ‖q‖ = 1) :
    unit (a • q) = q := by
  rw [unit, norm_smul, hq, mul_one, Real.norm_of_nonneg ha.le, smul_smul,
    inv_mul_cancel₀ ha.ne', one_smul]

/-- The scaling of the vertical coordinate. -/
def verticalScale (a : ℝ) (p : E3) : E3 := !₂[p 0, p 1, a * p 2]

private theorem verticalScale_smul (a s : ℝ) (p : E3) :
    verticalScale a (s • p) = s • verticalScale a p := by
  ext i
  fin_cases i <;> simp [verticalScale]
  ring

private theorem verticalScale_cancel {a b : ℝ} (h : a * b = 1) (p : E3) :
    verticalScale a (verticalScale b p) = p := by
  ext i
  fin_cases i <;> simp [verticalScale]
  rw [← mul_assoc, h, one_mul]

private theorem verticalScale_ne_zero {a : ℝ} (ha : a ≠ 0) {p : E3} (hp : p ≠ 0) :
    verticalScale a p ≠ 0 := fun h ↦ hp (by
  have := congrArg (verticalScale a⁻¹) h
  rw [verticalScale_cancel (inv_mul_cancel₀ ha)] at this
  exact this.trans (by ext i; fin_cases i <;> simp [verticalScale]))

/-- The factor of the vertical stretch at a time, `1` at first and `1/8` in the end. -/
def stretchFactor (t : ℝ) : ℝ := 1 - 7 / 8 * smoothTransition t

theorem stretchFactor_pos (t : ℝ) : 0 < stretchFactor t := by
  have := smoothTransition.le_one t
  rw [stretchFactor]
  linarith

/-- The mirror `y ↦ -y` of space. -/
def secondMirror (p : E3) : E3 := !₂[p 0, -p 1, p 2]

/-- The formula of the family that ends at the move of the spheres. -/
private def turnFamilyFormula (t : ℝ) (p : E3) : E3 :=
  ‖p‖ • axisMirror
    (spaceTurn t (Canon.rotateVertical (-(smoothTransition t * π))
      (axisMirror (unit (verticalScale (stretchFactor t) p)))))

/-- The formula of the inverse of the family. -/
private def turnFamilyInvFormula (t : ℝ) (p : E3) : E3 :=
  ‖p‖ • unit (verticalScale (stretchFactor t)⁻¹ (axisMirror
    (Canon.rotateVertical (smoothTransition t * π) (spaceTurnInv t (axisMirror (unit p))))))

private theorem exists_eq_turnFamilyFormula : ∃ F : ℝ → E3 → E3, F = turnFamilyFormula := ⟨_, rfl⟩

private theorem exists_eq_turnFamilyInvFormula : ∃ F : ℝ → E3 → E3, F = turnFamilyInvFormula :=
  ⟨_, rfl⟩

/-- The family that ends at the move of the spheres: along each sphere about the origin the family
of `CGP.SphereAdaptor.spaceTurn` with its half turn undone, seen in the mirror `x ↦ -x`, after
the radial image of a vertical scaling. It does not unfold, so that elaboration never opens it:
`turnFamily_apply` writes it out. -/
def turnFamily : ℝ → E3 → E3 := exists_eq_turnFamilyFormula.choose

/-- The inverse of the family. -/
def turnFamilyInv : ℝ → E3 → E3 := exists_eq_turnFamilyInvFormula.choose

private theorem turnFamily_def : turnFamily = turnFamilyFormula :=
  exists_eq_turnFamilyFormula.choose_spec

private theorem turnFamilyInv_def : turnFamilyInv = turnFamilyInvFormula :=
  exists_eq_turnFamilyInvFormula.choose_spec

private theorem norm_mirrored {p : E3} (hp : p ≠ 0) : ‖axisMirror (unit p)‖ = 1 := by
  rw [norm_axisMirror, norm_unit hp]

private theorem scaled_ne_zero (t : ℝ) {p : E3} (hp : p ≠ 0) :
    verticalScale (stretchFactor t) p ≠ 0 :=
  verticalScale_ne_zero (stretchFactor_pos t).ne' hp

private theorem norm_turned (t : ℝ) {p : E3} (hp : p ≠ 0) :
    ‖Canon.rotateVertical (-(smoothTransition t * π))
      (axisMirror (unit (verticalScale (stretchFactor t) p)))‖ = 1 := by
  rw [norm_rotateVertical, norm_mirrored (scaled_ne_zero t hp)]

private theorem norm_turnedBack (t : ℝ) {p : E3} (hp : p ≠ 0) :
    ‖axisMirror (Canon.rotateVertical (smoothTransition t * π)
      (spaceTurnInv t (axisMirror (unit p))))‖ = 1 := by
  rw [norm_axisMirror, norm_rotateVertical, norm_spaceTurnInv t (norm_mirrored hp)]

private theorem scaledBack_ne_zero (t : ℝ) {p : E3} (hp : p ≠ 0) :
    verticalScale (stretchFactor t)⁻¹ (axisMirror (Canon.rotateVertical (smoothTransition t * π)
      (spaceTurnInv t (axisMirror (unit p))))) ≠ 0 :=
  verticalScale_ne_zero (inv_ne_zero (stretchFactor_pos t).ne')
    (norm_ne_zero_iff.1 (by rw [norm_turnedBack t hp]; exact one_ne_zero))

/-- The radial image of the scaling of the vertical coordinate by `1/8`, on the unit sphere. -/
def topStretch (u : E3) : E3 := ‖verticalScale (1 / 8) u‖⁻¹ • verticalScale (1 / 8) u

/-- Seen in the mirror `y ↦ -y` the end of the family is the turn of the adaptors on the mirrored
and stretched sphere, followed by the half turn. -/
theorem secondMirror_turnFamily_one {u : E3} (hu : ‖u‖ = 1) :
    secondMirror (turnFamily 1 u) =
      Canon.rotateVertical π (spaceTurn 1 (secondMirror (topStretch u))) := by
  have h : ∀ v : E3, Canon.rotateVertical (-π) (axisMirror v) = secondMirror v := fun v ↦ by
    ext i
    fin_cases i <;> simp [Canon.rotateVertical, axisMirror, secondMirror]
  rw [turnFamily_def, turnFamilyFormula, hu, one_smul, stretchFactor, smoothTransition.one, mul_one,
    show (1 : ℝ) - 7 / 8 = 1 / 8 by norm_num, one_mul, h]
  change secondMirror (axisMirror (spaceTurn 1 (secondMirror (topStretch u)))) = _
  ext i
  fin_cases i <;> simp [Canon.rotateVertical, axisMirror, secondMirror]

private theorem spaceTurn_zero {v : E3} (hv : ‖v‖ = 1) : spaceTurn 0 v = v := by
  have h := SphereAdaptor.norm_eq_one_iff.1 hv
  ext i
  fin_cases i <;> simp [spaceTurn, SphereAdaptor.turnAboutVertical, SphereAdaptor.turnAboutFirst,
    SphereAdaptor.normalScale, SphereAdaptor.verticalBoost, smoothTransition.zero, ← add_assoc, h]

/-- The family written out. -/
theorem turnFamily_apply (t : ℝ) (p : E3) :
    turnFamily t p = ‖p‖ • axisMirror (spaceTurn t (Canon.rotateVertical (-(smoothTransition t * π))
      (axisMirror (‖verticalScale (stretchFactor t) p‖⁻¹ •
        verticalScale (stretchFactor t) p)))) := by
  rw [turnFamily_def, turnFamilyFormula, unit]

theorem turnFamily_zero (p : E3) : turnFamily 0 p = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [turnFamily_def, turnFamilyFormula]
  have h : verticalScale (stretchFactor 0) p = p := by
    ext i
    fin_cases i <;> simp [verticalScale, stretchFactor, smoothTransition.zero]
  rw [turnFamily_def, turnFamilyFormula, h, smoothTransition.zero, zero_mul, neg_zero, Canon.rotateVertical_zero,
    spaceTurn_zero (norm_mirrored hp), axisMirror_axisMirror, unit, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hp), one_smul]

theorem norm_turnFamily (t : ℝ) (p : E3) : ‖turnFamily t p‖ = ‖p‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [turnFamily_def, turnFamilyFormula]
  rw [turnFamily_def, turnFamilyFormula, norm_smul, norm_norm, norm_axisMirror,
    norm_spaceTurn t (norm_turned t hp), mul_one]

theorem norm_turnFamilyInv (t : ℝ) (p : E3) : ‖turnFamilyInv t p‖ = ‖p‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [turnFamilyInv_def, turnFamilyInvFormula]
  rw [turnFamilyInv_def, turnFamilyInvFormula, norm_smul, norm_norm, norm_unit (scaledBack_ne_zero t hp), mul_one]

theorem turnFamilyInv_turnFamily (t : ℝ) (p : E3) : turnFamilyInv t (turnFamily t p) = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [turnFamily_def, turnFamilyFormula, turnFamilyInv_def, turnFamilyInvFormula]
  have hn := norm_pos_iff.2 hp
  rw [turnFamilyInv_def, turnFamilyInvFormula, norm_turnFamily, turnFamily_def, turnFamilyFormula,
    unit_smul_of_norm_eq hn (by rw [norm_axisMirror, norm_spaceTurn t (norm_turned t hp)]),
    axisMirror_axisMirror, spaceTurnInv_spaceTurn t (norm_turned t hp),
    Canon.rotateVertical_rotateVertical, add_neg_cancel, Canon.rotateVertical_zero,
    axisMirror_axisMirror, unit.eq_1 (verticalScale _ p), verticalScale_smul,
    verticalScale_cancel (inv_mul_cancel₀ (stretchFactor_pos t).ne'),
    unit_smul (inv_pos.2 (norm_pos_iff.2 (scaled_ne_zero t hp))), unit, smul_smul,
    mul_inv_cancel₀ hn.ne', one_smul]

theorem turnFamily_turnFamilyInv (t : ℝ) (p : E3) : turnFamily t (turnFamilyInv t p) = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [turnFamily_def, turnFamilyFormula, turnFamilyInv_def, turnFamilyInvFormula]
  have hn := norm_pos_iff.2 hp
  have hi := norm_spaceTurnInv t (norm_mirrored hp)
  set w := axisMirror (Canon.rotateVertical (smoothTransition t * π)
    (spaceTurnInv t (axisMirror (unit p)))) with hw
  have hw1 : ‖w‖ = 1 := norm_turnedBack t hp
  rw [turnFamily_def, turnFamilyFormula, norm_turnFamilyInv, turnFamilyInv_def, turnFamilyInvFormula, ← hw, verticalScale_smul,
    unit_smul hn, unit.eq_1 (verticalScale _⁻¹ w), verticalScale_smul,
    verticalScale_cancel (mul_inv_cancel₀ (stretchFactor_pos t).ne'),
    unit_smul (inv_pos.2 (norm_pos_iff.2 (scaledBack_ne_zero t hp))), unit.eq_1 w, hw1, inv_one,
    one_smul, hw, axisMirror_axisMirror, Canon.rotateVertical_rotateVertical, neg_add_cancel,
    Canon.rotateVertical_zero, spaceTurn_spaceTurnInv t (norm_mirrored hp),
    axisMirror_axisMirror, unit, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

theorem turnFamilyInv_zero (p : E3) : turnFamilyInv 0 p = p := by
  have h := turnFamilyInv_turnFamily 0 p
  rwa [turnFamily_zero] at h

private theorem contDiffAt_unit {g : ℝ × E3 → E3} {z : ℝ × E3} (hg : ContDiffAt ℝ ∞ g z)
    (h : g z ≠ 0) : ContDiffAt ℝ ∞ (fun y ↦ unit (g y)) z :=
  ((hg.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul hg

private theorem contDiffAt_scale {f : ℝ × E3 → ℝ} {g : ℝ × E3 → E3} {z : ℝ × E3}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun y ↦ verticalScale (f y) (g y)) z := by
  have hc := contDiffAt_euclidean.1 hg
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  fin_cases i
  exacts [hc 0, hc 1, hf.mul (hc 2)]

private theorem contDiffAt_stretchFactor (t : ℝ) (p : E3) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E3 ↦ stretchFactor z.1) (t, p) :=
  contDiffAt_const.sub (contDiffAt_const.mul
    (smoothTransition.contDiff.contDiffAt.comp (t, p) contDiffAt_fst))

private theorem contDiffAt_mirror {g : ℝ × E3 → E3} {z : ℝ × E3} (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun y ↦ axisMirror (g y)) z := by
  have hc := contDiffAt_euclidean.1 hg
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  fin_cases i
  exacts [(hc 0).neg, hc 1, hc 2]

private theorem contDiffAt_rotate {f : ℝ × E3 → ℝ} {g : ℝ × E3 → E3} {z : ℝ × E3}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun y ↦ Canon.rotateVertical (f y) (g y)) z := by
  have hc := contDiffAt_euclidean.1 hg
  have hcos := contDiff_cos.contDiffAt.comp z hf
  have hsin := contDiff_sin.contDiffAt.comp z hf
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  fin_cases i
  exacts [(hcos.mul (hc 0)).sub (hsin.mul (hc 1)), (hsin.mul (hc 0)).add (hcos.mul (hc 1)), hc 2]

private theorem contDiffAt_angle (t : ℝ) (p : E3) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E3 ↦ smoothTransition z.1 * π) (t, p) :=
  (smoothTransition.contDiff.contDiffAt.comp (t, p) contDiffAt_fst).mul contDiffAt_const

theorem contDiffAt_turnFamily (t : ℝ) (p : E3) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E3 ↦ turnFamily z.1 z.2) (t, p) := by
  rw [turnFamily_def]
  exact (contDiffAt_snd.norm ℝ hp).smul (contDiffAt_mirror (ContDiffAt.comp
    (f := fun z : ℝ × E3 ↦
      (z.1, Canon.rotateVertical (-(smoothTransition z.1 * π))
        (axisMirror (unit (verticalScale (stretchFactor z.1) z.2))))) (t, p)
    (contDiffAt_spaceTurn (norm_turned t hp))
    (contDiffAt_fst.prodMk (contDiffAt_rotate (contDiffAt_angle t p).neg
      (contDiffAt_mirror (contDiffAt_unit (contDiffAt_scale (contDiffAt_stretchFactor t p)
        contDiffAt_snd) (scaled_ne_zero t hp)))))))

theorem contDiffAt_turnFamilyInv (t : ℝ) (p : E3) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E3 ↦ turnFamilyInv z.1 z.2) (t, p) := by
  rw [turnFamilyInv_def]
  exact (contDiffAt_snd.norm ℝ hp).smul (contDiffAt_unit (contDiffAt_scale
    ((contDiffAt_stretchFactor t p).inv (stretchFactor_pos t).ne')
    (contDiffAt_mirror (contDiffAt_rotate (contDiffAt_angle t p)
      (ContDiffAt.comp (f := fun z : ℝ × E3 ↦ (z.1, axisMirror (unit z.2))) (t, p)
        (contDiffAt_spaceTurnInv (norm_mirrored hp))
        (contDiffAt_fst.prodMk (contDiffAt_mirror (contDiffAt_unit contDiffAt_snd hp)))))))
    (scaledBack_ne_zero t hp))

theorem turnFamily_smul {s : ℝ} (hs : 0 < s) (t : ℝ) (p : E3) :
    turnFamily t (s • p) = s • turnFamily t p := by
  rw [turnFamily_def, turnFamilyFormula, turnFamilyFormula, verticalScale_smul, unit_smul hs,
    norm_smul, Real.norm_of_nonneg hs.le, mul_smul]

/-! ### Shells -/

/-- One on the squares of the radii within `w / 2` of `ρ`, zero on those `w` or more away. -/
def sphereBump (ρ w u : ℝ) : ℝ :=
  smoothTransition ((u - (ρ - w) ^ 2) / ((ρ - w / 2) ^ 2 - (ρ - w) ^ 2)) *
    smoothTransition (((ρ + w) ^ 2 - u) / ((ρ + w) ^ 2 - (ρ + w / 2) ^ 2))

variable {ρ w : ℝ}

theorem contDiff_sphereBump : ContDiff ℝ ∞ (sphereBump ρ w) :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))

theorem sphereBump_sq_of_abs_sub_le (hw : 0 < w) (hρ : w < ρ) {s : ℝ} (hs : |s - ρ| ≤ w / 2) :
    sphereBump ρ w (s ^ 2) = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  rw [sphereBump, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, one_mul]
  · exact (one_le_div (by nlinarith)).2 (by nlinarith)
  · exact (one_le_div (by nlinarith)).2 (by nlinarith)

theorem sphereBump_of_le (hw : 0 < w) (hρ : w < ρ) {u : ℝ} (hu : u ≤ (ρ - w) ^ 2) :
    sphereBump ρ w u = 0 := by
  rw [sphereBump, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)), zero_mul]

theorem sphereBump_of_ge (hw : 0 < w) (hρ : w < ρ) {u : ℝ} (hu : (ρ + w) ^ 2 ≤ u) :
    sphereBump ρ w u = 0 := by
  rw [sphereBump, smoothTransition.zero_of_nonpos
    (x := ((ρ + w) ^ 2 - u) / ((ρ + w) ^ 2 - (ρ + w / 2) ^ 2))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)), mul_zero]

/-- The shell move about `c` as a diffeomorphism. -/
theorem exists_shellDiffeomorph (c : E3) (hw : 0 < w) (hρ : w < ρ) :
    ∃ Φ : E3 ≃ₘ[ℝ] E3,
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3) Φ ∧
      (∀ p, Φ p = Canon.shellMove c turnFamily (sphereBump ρ w) p) ∧
      ∀ p, ‖p - c‖ ≤ ρ - w ∨ ρ + w ≤ ‖p - c‖ → Φ p = p := by
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), sphereBump ρ w u = 0 :=
    (eventually_le_nhds (pow_pos (sub_pos.2 hρ) 2)).mono fun u ↦ sphereBump_of_le hw hρ
  obtain ⟨Φ, hΦ, -, ho⟩ := Canon.exists_diffeomorph_shellMove (c := c) turnFamily_zero
    turnFamilyInv_zero norm_turnFamily norm_turnFamilyInv turnFamilyInv_turnFamily
    turnFamily_turnFamilyInv contDiffAt_turnFamily contDiffAt_turnFamilyInv contDiff_sphereBump
    hnear fun u ↦ sphereBump_of_ge hw hρ
  refine ⟨Φ, ho, fun p ↦ congrFun hΦ p, fun p hp ↦ ?_⟩
  rw [hΦ, Canon.shellMove_of_eq_zero turnFamily_zero]
  rcases hp with hp | hp
  · exact sphereBump_of_le hw hρ (pow_le_pow_left₀ (norm_nonneg _) hp 2)
  · exact sphereBump_of_ge hw hρ (pow_le_pow_left₀ (by linarith) hp 2)

/-- The turns of the three spheres of the round pants at once, in shells of width `3/10`: near
each of the spheres the map is the move of the shell about it, and off the shells nothing
moves. -/
theorem exists_pantsTurn :
    ∃ Φ : E3 ≃ₘ[ℝ] E3,
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3) Φ ∧
      (∀ c : E3, c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0] → ∀ p : E3, ‖p - c‖ ≤ 3 / 2 →
        Φ p = Canon.shellMove c turnFamily (sphereBump 1 (3 / 10)) p) ∧
      (∀ p : E3, 7 / 2 ≤ ‖p‖ →
        Φ p = Canon.shellMove 0 turnFamily (sphereBump 4 (3 / 10)) p) ∧
      ∀ p : E3, (‖p - !₂[-2, 0, 0]‖ ≤ 7 / 10 ∨ 13 / 10 ≤ ‖p - !₂[-2, 0, 0]‖) →
        (‖p - !₂[2, 0, 0]‖ ≤ 7 / 10 ∨ 13 / 10 ≤ ‖p - !₂[2, 0, 0]‖) →
        (‖p‖ ≤ 37 / 10 ∨ 43 / 10 ≤ ‖p‖) → Φ p = p := by
  set cl : E3 := !₂[-2, 0, 0]
  set cr : E3 := !₂[2, 0, 0]
  have hl : ‖cl‖ = 2 := by simp [cl, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hr : ‖cr‖ = 2 := by simp [cr, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hd : ‖cl - cr‖ = 4 := by
    simp [cl, cr, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num
    rw [show (16 : ℝ) = 4 * 4 by norm_num, Real.sqrt_mul_self (by norm_num)]
  obtain ⟨L, oL, sL, fL⟩ := exists_shellDiffeomorph cl (show (0 : ℝ) < 3 / 10 by norm_num)
    (show (3 / 10 : ℝ) < 1 by norm_num)
  obtain ⟨R, oR, sR, fR⟩ := exists_shellDiffeomorph cr (show (0 : ℝ) < 3 / 10 by norm_num)
    (show (3 / 10 : ℝ) < 1 by norm_num)
  obtain ⟨O, oO, sO, fO⟩ := exists_shellDiffeomorph (0 : E3) (show (0 : ℝ) < 3 / 10 by norm_num)
    (show (3 / 10 : ℝ) < 4 by norm_num)
  have inner : ∀ {c p : E3}, ‖c‖ = 2 → ‖p - c‖ ≤ 3 / 2 → ‖p - 0‖ ≤ 4 - 3 / 10 :=
    fun {c p} hc hp ↦ by
      rw [sub_zero]
      linarith [norm_le_insert' p c]
  have apart : ∀ {c c' p : E3}, ‖c - c'‖ = 4 → ‖p - c‖ ≤ 3 / 2 → 1 + 3 / 10 ≤ ‖p - c'‖ :=
    fun {c c' p} hcc h ↦ by
      have := norm_sub_le_norm_sub_add_norm_sub c p c'
      rw [norm_sub_rev c p] at this
      linarith
  have far : ∀ {c p : E3}, ‖c‖ = 2 → 7 / 2 ≤ ‖p‖ → 1 + 3 / 10 ≤ ‖p - c‖ := fun {c p} hc h ↦ by
    linarith [norm_sub_norm_le p c]
  refine ⟨(L.trans R).trans O, oO.comp (oR.comp oL (R.mdifferentiable (by simp))
    (L.mdifferentiable (by simp))) (O.mdifferentiable (by simp))
    ((L.trans R).mdifferentiable (by simp)), ?_, fun p hp ↦ ?_, fun p h₁ h₂ h₃ ↦ ?_⟩
  · rintro c (rfl | rfl) p hp
    · have hn : ‖L p - cl‖ ≤ 3 / 2 := by
        rwa [sL, Canon.norm_shellMove_sub norm_turnFamily]
      show O (R (L p)) = _
      rw [fR _ (Or.inr (apart hd hn)), fO _ (Or.inl (inner hl hn)), sL]
    · have hn : ‖R p - cr‖ ≤ 3 / 2 := by
        rwa [sR, Canon.norm_shellMove_sub norm_turnFamily]
      show O (R (L p)) = _
      rw [fL _ (Or.inr (apart (norm_sub_rev cr cl ▸ hd) hp)), fO _ (Or.inl (inner hr hn)), sR]
  · show O (R (L p)) = _
    rw [fL _ (Or.inr (far hl hp)), fR _ (Or.inr (far hr hp)), sO]
  · show O (R (L p)) = p
    rw [fL p (h₁.imp (fun h ↦ by linarith) fun h ↦ by linarith),
      fR p (h₂.imp (fun h ↦ by linarith) fun h ↦ by linarith),
      fO p (h₃.imp (fun h ↦ by rw [sub_zero]; linarith) fun h ↦ by rw [sub_zero]; linarith)]

end CGP.PantsMoves

end
