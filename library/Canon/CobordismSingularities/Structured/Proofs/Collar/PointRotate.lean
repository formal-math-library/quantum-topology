import Canon.CobordismSingularities.Proofs.Excision.Config
import Canon.CobordismSingularities.Structured.Proofs.Collar.PointMatrix

/-!
# Rotating the frames of configurations near the deepest stratum

In length `k + 1` an orthogonal matrix `g` of size `d = n - (k + 1)` changes the frame of a value
by `diag(g, 1)`: by `g` on its first `d` vectors, keeping the others.  On the wall these are all
the vectors of the stratum; on the stratum next to it the vector `d` is the radial one near the
wall.  A shape is stable when rotating takes cones over a set to cones over the rotated set.

## Main definitions

* `CobordismSingularities.Collar.pointRotate g v`: a value of configurations rotated.
* `CobordismSingularities.Collar.rotateSlice g S`: points with values, all rotated.
* `CobordismSingularities.Collar.IsRotationStable X`: rotation commutes with the cones of `X`.

## Main results

* `CobordismSingularities.Collar.pointRotate_one`, `pointRotate_mul`, `continuous_pointRotate`:
  it is a continuous action that keeps the labels.
-/

open Canon Canon.Bordism
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k l : ℕ} {X : SingularityShape n (k + 1)}

/-- A value with the first `n - (k + 1)` vectors of its frame rotated. -/
def pointRotate (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (v : ConfigValue X) :
    ConfigValue X :=
  (v.1, frameSMul (blockMatrix (Nat.sub_le n (k + 1)) g) v.2)

/-- The vectors of a rotated value. -/
theorem pointRotate_snd_apply (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (v : ConfigValue X) (q : Fin n) :
    (pointRotate g v).2 q = if hq : (q : ℕ) < n - (k + 1) then
      frameSMul g (fun i ↦ v.2 (i.castLE (Nat.sub_le n (k + 1)))) ⟨q, hq⟩ else v.2 q :=
  frameSMul_blockMatrix _ g v.2 q

/-- Rotation keeps the codimension. -/
theorem codim_pointRotate (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (v : ConfigValue X) :
    codim (pointRotate g v) = codim v :=
  rfl

/-- The unit matrix changes no value. -/
theorem pointRotate_one (v : ConfigValue X) : pointRotate 1 v = v :=
  Prod.ext rfl (by simp only [pointRotate, map_one, frameSMul_one])

/-- A product of matrices rotates twice. -/
theorem pointRotate_mul (g g' : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (v : ConfigValue X) :
    pointRotate (g * g') v = pointRotate g (pointRotate g' v) :=
  Prod.ext rfl (by simp only [pointRotate, map_mul, frameSMul_mul])

/-- **Rotation is continuous** in the matrix and the value. -/
theorem continuous_pointRotate :
    Continuous fun q : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ × ConfigValue X ↦
      pointRotate q.1 q.2 := by
  have hval : Continuous fun q : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ × ConfigValue X ↦
      (blockMatrix (Nat.sub_le n (k + 1)) q.1 : Matrix (Fin n) (Fin n) ℝ) :=
    continuous_subtype_val.comp ((map_continuous (blockMatrix _)).comp continuous_fst)
  refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun j ↦ ?_)
  exact continuous_finsetSum _ fun i _ ↦ (hval.matrix_elem _ _).smul
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd))

/-- Rotation keeps the folded coordinates of a point. -/
theorem foldedCoord_pointRotate (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (v : ConfigValue X) (y : ℕ → ℝ) : foldedCoord y (pointRotate g v) = foldedCoord y v :=
  rfl

/-- A set of points with values, all values rotated. -/
def rotateSlice (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (S : Set (Point n l × ConfigValue X)) : Set (Point n l × ConfigValue X) :=
  (fun z ↦ (z.1, pointRotate g z.2)) '' S

variable (X) in
/-- Rotation commutes with the cones on the links of `X`. -/
def IsRotationStable : Prop :=
  ∀ ⦃l : ℕ⦄ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (i : Fin (k + 1))
    (S : Set (Point n l × ConfigValue X)),
    coneSet i (rotateSlice g S) = rotateSlice g (coneSet i S)

end CobordismSingularities.Collar
