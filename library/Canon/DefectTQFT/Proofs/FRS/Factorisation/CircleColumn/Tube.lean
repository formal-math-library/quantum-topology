/-
The columns over the poles in the coordinates of the new tube.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Map
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFrames

/-!
# The columns over the poles inside the new tube

Near the pole of a cap the fold is affine in the coordinates of the new tube: the relative level
goes to the angle along the core and the disc of the cap, scaled down, to the disc about it.

## Main results

* `DefectTQFT.FRS.CircleColumn.foldGlue_capDisc`: in the disc of a cap.
* `DefectTQFT.FRS.CircleColumn.foldGlue_capFrame`: in the window of the small figures.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

open CircleFold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X} {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {eY : W'.carrier → Y.sheet.carrier × ℝ} {b : Bool} {u : ℝ} {z : W'.carrier}

/-- **Over the middle of a cap the fold is affine in the new tube.** -/
theorem foldGlue_capDisc (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
    (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ 3 / 4) (hu : u ∈ Icc (-1 : ℝ) 1)
    (hz : eY z = (Y.capDisc b v, u * √(D'.height (Y.capDisc b v)))) :
    foldGlue Y D D' eX S eY z =
      S.newTube (axisTurn b u, ((v 0 : ℂ) + (v 1 : ℝ) * Complex.I) / 16) := by
  have hb := mem_ball_of_sq_add_sq_lt_one (lt_of_le_of_lt hv (by norm_num : (3 / 4 : ℝ) < 1))
  have hp : capPoint b v ∈ sphereCap r b :=
    ⟨(capPoint_mem hb).1.1, lt_of_lt_of_le (neg_neg_of_pos hf.width.1) (capPoint_mem hb).1.2⟩
  have hhalf : 1 / 2 ≤ side b * (capPoint b v).2.2 := by
    show 1 / 2 ≤ side b * (side b * √(1 - (v 0 ^ 2 + v 1 ^ 2)))
    rw [← mul_assoc, side_mul_self, one_mul]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hlev : levelOf Y D' (eY z) = u := by
    rw [hz]
    exact mul_div_cancel_right₀ _
      (Real.sqrt_pos.2 (D'.height_pos (Y.cap_positive b _ hp).1)).ne'
  rw [foldGlue_of_cap hp (congrArg Prod.fst hz), hlev,
    columnMap_eq_newTube he hτ hf hp.1 hhalf hu]
  rfl

/-- **In the window of the small figures**: the vertical of the window runs along the first axis
of the disc, towards the side of the cap opposite to its own. -/
theorem foldGlue_capFrame (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
    (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p) {l : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : l ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ 3 / 4) (hu : u ∈ Icc (-1 : ℝ) 1)
    (hz : eY z = (Y.capFrame l b x, u * √(D'.height (Y.capFrame l b x)))) :
    foldGlue Y D D' eX S eY z = S.newTube (axisTurn b u,
      ((-side b * (l * x 1) : ℝ) + (l * x 0 : ℝ) * Complex.I) / 16) := by
  rw [foldGlue_capDisc hf he hτ (v := l • !₂[-side b * x 1, x 0]) ?_ hu hz]
  · congr 3
    · simp
      ring
  · refine le_of_eq_of_le ?_ hx
    simp
    linear_combination (l ^ 2 * x 1 ^ 2) * side_mul_self b

end DefectTQFT.FRS.CircleColumn

end
