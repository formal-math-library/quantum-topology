import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Collar
import Canon.CobordismSingularities.Structured.Proofs.Collar.PointRotate

/-!
# The cones of the point datum commute with rotations

Over a point of the wall the cone of the point datum is the ray with the frame of the wall and
then the radial vector, so rotating the first `n - (k + 1)` vectors commutes with coning.

## Main results

* `CobordismSingularities.Collar.isRotationStable_pointShape`: the point datum is stable.
-/

open Set Canon Canon.Bordism
open CobordismSingularities.Excision (ConfigValue coneSet)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k l : ℕ}

/-- Rotating a frame of the wall commutes with adding the radial vector. -/
theorem coneFrame_pointRotate {X : SingularityShape n (k + 1)}
    (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (v : ConfigValue X) :
    coneFrame k (pointRotate g v).2 =
      frameSMul (blockMatrix (Nat.sub_le n (k + 1)) g) (coneFrame k v.2) := by
  funext q
  rw [frameSMul_blockMatrix]
  by_cases hq : (q : ℕ) < n - (k + 1)
  · rw [dif_pos hq, coneFrame, if_pos hq, pointRotate_snd_apply, dif_pos hq]
    refine congrArg (fun f ↦ frameSMul g f ⟨q, hq⟩) (funext fun i ↦ ?_)
    exact
      (if_pos (show ((i.castLE (Nat.sub_le n (k + 1)) : Fin n) : ℕ) < n - (k + 1) from i.2)).symm
  · rw [dif_neg hq]
    simp only [coneFrame, if_neg hq]

/-- Rotations compose on sets of points with values. -/
theorem rotateSlice_rotateSlice {X : SingularityShape n (k + 1)}
    (g g' : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (S : Set (Point n l × ConfigValue X)) :
    rotateSlice g (rotateSlice g' S) = rotateSlice (g * g') S := by
  simp only [rotateSlice, image_image, pointRotate_mul]

/-- The unit matrix fixes every set of points with values. -/
theorem rotateSlice_one {X : SingularityShape n (k + 1)} (S : Set (Point n l × ConfigValue X)) :
    rotateSlice 1 S = S := by
  simp only [rotateSlice, pointRotate_one, Prod.mk.eta, image_id']

/-- **The point datum is stable under rotations.** -/
theorem isRotationStable_pointShape (hk : k < n) : IsRotationStable (pointShape n k) := by
  have key : ∀ (l : ℕ) (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (i : Fin (k + 1))
      (S : Set (Point n l × ConfigValue (pointShape n k))),
      rotateSlice g (coneSet i S) ⊆ coneSet i (rotateSlice g S) := by
    rintro l g i S _ ⟨z, hz, rfl⟩
    obtain rfl : i = Fin.last k := by
      obtain ⟨-, -, y, -, j, zE, hE, -⟩ := hz
      have hkj : k ≤ (j : ℕ) := hE.1
      exact Fin.ext (le_antisymm (Nat.lt_succ_iff.1 i.isLt) (hkj.trans (Nat.lt_succ_iff.1 j.isLt)))
    obtain ⟨hc, zS, hS, hcS, a, ha, hpt, hf⟩ := (mem_coneSet_pointShape_iff hk).1 hz
    refine (mem_coneSet_pointShape_iff hk).2 ⟨hc, (zS.1, pointRotate g zS.2), ⟨zS, hS, rfl⟩, hcS,
      a, ha, hpt, ?_⟩
    show (pointRotate g z.2).2 = coneFrame k (pointRotate g zS.2).2
    rw [coneFrame_pointRotate]
    exact congrArg (frameSMul _) hf
  intro l g i S
  refine subset_antisymm ?_ (key l g i S)
  have h := key l g⁻¹ i (rotateSlice g S)
  rw [rotateSlice_rotateSlice, inv_mul_cancel, rotateSlice_one] at h
  refine fun z hz ↦ ?_
  have hz' : z ∈ rotateSlice g (rotateSlice g⁻¹ (coneSet i (rotateSlice g S))) := by
    rwa [rotateSlice_rotateSlice, mul_inv_cancel, rotateSlice_one]
  exact image_mono h hz'

end CobordismSingularities.Collar
