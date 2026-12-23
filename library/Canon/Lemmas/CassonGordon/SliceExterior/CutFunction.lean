/-
Functions that cut out a slice disc, and the exterior of the disc they define.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.ConicalTube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Functions cutting out a conical plane, and the exterior of the disc

For a conical tube of a slice disc a cut function is a smooth function on `ℝ⁴` that is the fibre
coordinate near the plane, is not small elsewhere and is constant on the rays off a smaller ball.
The exterior of the disc is then the superlevel set of one smooth function, the depth below the
sphere times a cut-off of the modulus of the cut function, and the cyclic branched cover of the
ball and of the exterior are the sets of roots of the cut function over them.

## Main definitions and results

* `Knot.ConicalTube.CutFunction E`: a cut function.
* `Knot.ConicalTube.depth`: the depth, which in the tube depends only on the first coordinate.
* `Knot.ConicalTube.CutFunction.level`: the function whose values at least `1 / 2` make the
  exterior.
* `Knot.ConicalTube.CutFunction.rootBall`, `rootExterior`, `rootExteriorBoundary`: the covers.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.ConicalTube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (E : ConicalTube K)

/-- The depth of a radius below the sphere: `0` from the sphere on and `1` inside the shell. -/
def depthProfile (s : ℝ) : ℝ :=
  Real.smoothTransition ((1 - s ^ 2) / (1 - (1 - E.δ / 2) ^ 2))

/-- The depth of a point of `ℝ⁴`. -/
def depth (y : EuclideanSpace ℝ (Fin 4)) : ℝ := E.depthProfile ‖y‖

theorem depthDen_pos : 0 < 1 - (1 - E.δ / 2) ^ 2 := by
  nlinarith [E.δ_pos, E.δ_lt_one]

theorem depthProfile_of_le {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 1 - E.δ / 2) :
    E.depthProfile s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div E.depthDen_pos).2 (by nlinarith))

theorem depthProfile_of_one_le {s : ℝ} (h : 1 ≤ s) : E.depthProfile s = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith) E.depthDen_pos.le)

theorem contDiff_depth : ContDiff ℝ ∞ E.depth :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- Off the smaller disc the tube keeps the modulus of the first coordinate. -/
theorem norm_apply {z w : ℂ} (hz : 1 - E.δ ≤ ‖z‖) (hw : ‖w‖ < 1) : ‖E.toFun (z, w)‖ = ‖z‖ := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith [E.δ_lt_one])
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (Circle.exp θ : ℂ) = ‖z‖⁻¹ • z :=
    ⟨_, congrArg Subtype.val (Circle.exp_arg ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)])⟩)⟩
  rw [E.radial z w hz hw, ← hθ, E.rim θ w hw, norm_smul, norm_norm, norm_eq_of_mem_sphere,
    mul_one]

/-- In the tube the depth depends only on the first coordinate. -/
theorem depth_apply {z w : ℂ} (hw : ‖w‖ < 1) :
    E.depth (E.toFun (z, w)) = E.depthProfile ‖z‖ := by
  rcases le_or_gt (1 - E.δ) ‖z‖ with h | h
  · rw [depth, E.norm_apply h hw]
  · rw [depth, E.depthProfile_of_le (norm_nonneg _)
      ((E.norm_le z w h.le hw).trans (by linarith [E.δ_pos])),
      E.depthProfile_of_le (norm_nonneg _) (by linarith [E.δ_pos])]

/-- A smooth function cutting out the plane of a conical tube: the fibre coordinate near the
plane, not small elsewhere, and constant on the rays off a smaller ball. -/
structure CutFunction where
  /-- The function. -/
  toFun : EuclideanSpace ℝ (Fin 4) → ℂ
  contDiff : ContDiff ℝ ∞ toFun
  apply_tube : ∀ z w, ‖w‖ < 1 / 2 → toFun (E.toFun (z, w)) = w
  mem_tube : ∀ y, ‖toFun y‖ < 1 / 4 → ∃ z w, ‖w‖ < 1 / 4 ∧ E.toFun (z, w) = y
  radial : ∀ y, 1 - E.δ / 2 ≤ ‖y‖ → toFun (‖y‖⁻¹ • y) = toFun y

namespace CutFunction

variable {E} (G : CutFunction E)

/-- The function whose values at least one half make the exterior of the disc. -/
def level (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  E.depth y * Real.smoothTransition (64 * ‖G.toFun y‖ ^ 2)

theorem contDiff_level : ContDiff ℝ ∞ G.level :=
  E.contDiff_depth.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp G.contDiff)))

theorem level_apply_tube {z w : ℂ} (hw : ‖w‖ < 1 / 2) :
    G.level (E.toFun (z, w)) =
      E.depthProfile ‖z‖ * Real.smoothTransition (64 * ‖w‖ ^ 2) := by
  rw [level, G.apply_tube z w hw, E.depth_apply (by linarith)]

/-- The exterior of the disc. -/
def exterior : Set (EuclideanSpace ℝ (Fin 4)) := {y | 1 / 2 ≤ G.level y}

theorem norm_lt_one_of_mem_exterior {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ G.exterior) :
    ‖y‖ < 1 := by
  by_contra h
  have : G.level y = 0 := by
    rw [level, depth, E.depthProfile_of_one_le (not_lt.1 h), zero_mul]
  have hy' : (1 : ℝ) / 2 ≤ G.level y := hy
  linarith

theorem apply_ne_zero_of_mem_exterior {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ G.exterior) :
    G.toFun y ≠ 0 := fun h => by
  have hy' : (1 : ℝ) / 2 ≤ G.level y := hy
  rw [level, h, norm_zero] at hy'
  norm_num [Real.smoothTransition.zero_of_nonpos] at hy'

theorem isCompact_exterior : IsCompact G.exterior :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).of_isClosed_subset
    (isClosed_le continuous_const G.contDiff_level.continuous)
    fun _ hy => mem_closedBall_zero_iff.2 (G.norm_lt_one_of_mem_exterior hy).le

variable (n : ℕ)

/-- The roots over the closed ball: the cyclic branched cover of the ball. -/
def rootBall : Set (EuclideanSpace ℝ (Fin 4) × ℂ) :=
  {q | ‖q.1‖ ≤ 1 ∧ q.2 ^ n = G.toFun q.1}

/-- The roots over the ball off the disc. -/
def rootPunctured : Set (EuclideanSpace ℝ (Fin 4) × ℂ) := {q ∈ G.rootBall n | q.2 ≠ 0}

/-- The roots over the exterior. -/
def rootExterior : Set (EuclideanSpace ℝ (Fin 4) × ℂ) :=
  {q | q.1 ∈ G.exterior ∧ q.2 ^ n = G.toFun q.1}

/-- The roots over the boundary of the exterior. -/
def rootExteriorBoundary : Set (EuclideanSpace ℝ (Fin 4) × ℂ) :=
  {q | G.level q.1 = 1 / 2 ∧ q.2 ^ n = G.toFun q.1}

theorem rootExteriorBoundary_subset : G.rootExteriorBoundary n ⊆ G.rootExterior n :=
  fun _ h => ⟨h.1.ge, h.2⟩

theorem rootExterior_subset_punctured (hn : n ≠ 0) : G.rootExterior n ⊆ G.rootPunctured n :=
  fun q h => ⟨⟨(G.norm_lt_one_of_mem_exterior h.1).le, h.2⟩, fun h0 =>
    G.apply_ne_zero_of_mem_exterior h.1 (by rw [← h.2, h0, zero_pow hn])⟩

end CutFunction

end Knot.ConicalTube
