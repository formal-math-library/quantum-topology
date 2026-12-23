import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.SurfaceCoframe
import Canon.Lemmas.CobordismLow.FramingRotation

/-!
# Turns of a framing along paths of tangent vectors

The coefficients of a tangent vector in a framing are read as a complex number. Along a path of
nonzero tangent vectors this number turns, and the turns depend only on the framing along the
path, are kept by translations, and change by the turns of an angle by which a framing is rotated.

## Main definitions

* `CobordismLow.FramedSurface.IsVectorPath`: paths of nonzero tangent vectors.
* `CobordismLow.FramedSurface.pathTurning`: the turns of a framing along such a path.

## Main results

* `CobordismLow.FramedSurface.pathTurning_of_rotation`
-/

open Set Complex Bundle
open scoped ContDiff Real Manifold

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable {S T : FramedSurface} {q w : SurfaceSpace} {γ v : ℝ → SurfaceSpace} {a b : ℝ}

/-- The framing and its coordinates give back a tangent vector. -/
theorem comb_frameCoord (hq : q ∈ S.carrier)
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier q)) :
    (frameCoord (S.frame q) w).re • S.frame q 0 + (frameCoord (S.frame q) w).im • S.frame q 1 =
      w := by
  obtain ⟨x, y, rfl⟩ := S.exists_eq_combination (S.isTangentFrame q hq) hw
  rw [frameCoord_combination (S.isTangentFrame q hq).2.1]

/-- The coordinates vanish at no nonzero tangent vector. -/
theorem frameCoord_ne_zero (hq : q ∈ S.carrier)
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier q)) (h0 : w ≠ 0) :
    frameCoord (S.frame q) w ≠ 0 := fun h ↦ h0 <| by
  simpa [h] using (comb_frameCoord hq hw).symm

/-- A continuous path of nonzero vectors tangent to a framed surface. -/
structure IsVectorPath (S : FramedSurface) (γ v : ℝ → SurfaceSpace) : Prop where
  /-- The points move continuously. -/
  continuous_point : Continuous γ
  /-- The vectors move continuously. -/
  continuous_vector : Continuous v
  /-- The points lie on the surface. -/
  mem : ∀ t, γ t ∈ S.carrier
  /-- The vectors are tangent. -/
  tangent : ∀ t, v t ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier (γ t))
  /-- No vector is zero. -/
  ne_zero : ∀ t, v t ≠ 0

/-- The turns of the framing along a path of tangent vectors. -/
def pathTurning (S : FramedSurface) (γ v : ℝ → SurfaceSpace) (a b : ℝ) : ℝ :=
  winding (fun t ↦ frameCoord (S.frame (γ t)) (v t)) a b

/-- Along a path of tangent vectors the coordinates are continuous. -/
theorem IsVectorPath.continuous_frameCoord (h : S.IsVectorPath γ v) :
    Continuous fun t ↦ frameCoord (S.frame (γ t)) (v t) :=
  continuousOn_frameCoord.comp_continuous
    ((S.contDiffOn_frame.continuousOn.comp_continuous h.continuous_point h.mem).prodMk
      h.continuous_vector) fun t ↦ (S.isTangentFrame _ (h.mem t)).2.1

/-- Along a path of tangent vectors the coordinates have no zero. -/
theorem IsVectorPath.frameCoord_ne_zero (h : S.IsVectorPath γ v) (t : ℝ) :
    frameCoord (S.frame (γ t)) (v t) ≠ 0 :=
  FramedSurface.frameCoord_ne_zero (h.mem t) (h.tangent t) (h.ne_zero t)

/-- The coordinates in a rotated framing are rotated back. -/
theorem frameCoord_of_rotation {θ : ℝ} (hS : q ∈ S.carrier) (hT : q ∈ T.carrier)
    (h : T.frame q = recombine (rotation2 θ) (S.frame q))
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ T.carrier q)) :
    frameCoord (S.frame q) w = Complex.exp (θ * I) * frameCoord (T.frame q) w := by
  have hsum := comb_frameCoord hT hw
  set z := frameCoord (T.frame q) w
  rw [h] at hsum
  conv_lhs => rw [← hsum]
  rw [← Complex.eta (Complex.exp (θ * I) * z),
    ← frameCoord_combination (S.isTangentFrame q hS).2.1 (Complex.exp (θ * I) * z).re]
  congr 1
  simp [recombine, rotation2, Fin.sum_univ_two, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    smul_add, smul_smul]
  module

/-- Rotating a framing by an angle along a path takes the turns of the angle from its turns. -/
theorem pathTurning_of_rotation (hS : S.IsVectorPath γ v) (hT : T.IsVectorPath γ v) {θ : ℝ → ℝ}
    (hθ : Continuous θ)
    (h : ∀ t, T.frame (γ t) = recombine (rotation2 (θ t)) (S.frame (γ t))) :
    T.pathTurning γ v a b = S.pathTurning γ v a b - (θ b - θ a) / (2 * π) := by
  have he : (fun t ↦ frameCoord (S.frame (γ t)) (v t)) =
      fun t ↦ Complex.exp ((θ t : ℝ) * I) * frameCoord (T.frame (γ t)) (v t) :=
    funext fun t ↦ frameCoord_of_rotation (hS.mem t) (hT.mem t) (h t) (hT.tangent t)
  have hc : Continuous fun t : ℝ ↦ Complex.exp ((θ t : ℝ) * I) := by fun_prop
  have hpolar : winding (fun t : ℝ ↦ Complex.exp ((θ t : ℝ) * I)) a b =
      (θ b - θ a) / (2 * π) :=
    winding_polar (r := fun _ ↦ 1) (θ := θ) continuous_const (fun _ ↦ one_pos) hθ fun t ↦ by simp
  unfold pathTurning
  rw [he, winding_mul hc (fun t ↦ Complex.exp_ne_zero _) hT.continuous_frameCoord
      hT.frameCoord_ne_zero,
    hpolar]
  ring

end FramedSurface

end CobordismLow
