import Canon.CobordismGeneral.Generation.Proofs.Models.Parameters
import Canon.CobordismGeneral.Values.Proofs.Classes.FramingComponents
import Canon.CobordismGeneral.Values.Proofs.FrameChange.Patches

/-!
# Models at a reflected framing

Changing the sign of a coordinate in every vector of a framing is a homeomorphism of the
parameters of a step, which takes the coordinate framing to the reflected one. The rows, the
form and the labels of a framing are equivariant, so a standard model at a reflected framing is
the reflection of the model at the framing.

## Main definitions

* `CobordismGeneral.Values.flipFraming r`: the reflection of the parameters.

## Main results

* `CobordismGeneral.Values.frameProjection_flip`, `orthLast_flipFraming`
* `CobordismGeneral.Values.reflect_framingModel`: models at reflected framings.
-/

open CategoryTheory Set Canon.Bordism CobordismLow
open CobordismGeneral.Generation
open scoped Matrix

noncomputable section

namespace CobordismGeneral.Values

variable {n k : ℕ} (r : Fin n)

/-- The sign of one coordinate changed in every vector of a framing. -/
def flipFraming : C(FramingSpace k n, FramingSpace k n) where
  toFun B := ⟨fun i ↦ flipCoord r (B.1 i),
    B.2.map' (flipCoord r).toLinearEquiv.toLinearMap (flipCoord r).toLinearEquiv.ker⟩
  continuous_toFun := (continuous_pi fun i ↦ (flipCoord r).continuous.comp
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

/-- A vector of the reflected framing. -/
@[simp]
theorem flipFraming_apply (B : FramingSpace k n) (i : Fin k) :
    (flipFraming r B).1 i = flipCoord r (B.1 i) :=
  rfl

/-- A coordinate vector is kept or reversed. -/
theorem flipCoord_single (l : Fin n) :
    flipCoord r (Pi.single l 1) = timeSign r l • (Pi.single l 1 : Coord n) := by
  funext i
  rcases eq_or_ne i l with rfl | h
  · simp
  · simp [h]

/-- **The reflected representative is the reflection of the coordinate one.** -/
theorem flipFraming_coordinateFraming :
    flipFraming r (TopCat.toSSetObj₀Equiv (coordinateFraming (le_refl n))) =
      TopCat.toSSetObj₀Equiv (reflectedFraming r) := by
  simp only [coordinateFraming, reflectedFraming, Equiv.apply_symm_apply]
  refine Subtype.ext (funext fun i ↦ ?_)
  change flipCoord r (coordinateTuple (le_refl n) i) =
    Function.update (coordinateTuple (le_refl n)) r
    (-coordinateTuple (le_refl n) r) i
  rcases eq_or_ne i r with rfl | h
  · simp [coordinateTuple, flipCoord_single, timeSign]
  · simp [coordinateTuple, flipCoord_single, timeSign, h]

variable (B : Fin k → Coord n)

/-- The rows of the changed vectors are the rows at the changed point. -/
theorem framingRows_flip (u : Coord n) :
    framingRows (fun i ↦ flipCoord r (B i)) u = framingRows B (flipCoord r u) :=
  funext fun i ↦ by rw [framingRows_apply, framingRows_apply, flipCoord_dotProduct]

/-- The changed vectors have the same products. -/
theorem gramMatrix_flip : gramMatrix (fun i ↦ flipCoord r (B i)) = gramMatrix B :=
  Matrix.ext fun i l ↦ by
    change flipCoord r (B i) ⬝ᵥ flipCoord r (B l) = B i ⬝ᵥ B l
    rw [flipCoord_dotProduct, flipCoord_flipCoord]

/-- The projection is equivariant. -/
theorem frameProjection_flip (u : Coord n) :
    frameProjection (fun i ↦ flipCoord r (B i)) u =
      flipCoord r (frameProjection B (flipCoord r u)) := by
  simp only [frameProjection_eq_sum, gramMatrix_flip, framingRows_flip, map_sum, map_smul]

/-- Orthogonalising the last vector commutes with the reflection. -/
theorem orthLast_flipFraming {j : ℕ} (B : FramingSpace (j + 1) n) :
    orthLast (flipFraming r B) = flipFraming r (orthLast B) := by
  refine Subtype.ext (funext fun i ↦ ?_)
  cases i using Fin.lastCases with
  | last =>
    rw [orthLast_last, flipFraming_apply, flipFraming_apply, orthLast_last, map_sub,
      show initVectors (flipFraming r B) = fun l ↦ flipCoord r (initVectors B l) from rfl,
      frameProjection_flip, flipCoord_flipCoord]
  | cast l => simp

section Models

variable {d : ℕ} (r : Fin (d + 1)) (B : Fin k → Coord (d + 1))

/-- The rows of the lower times are equivariant. -/
theorem timedRow_flip (u : Coord (d + 1)) :
    timedRow (fun i ↦ flipCoord r (B i)) u = timedRow B (flipCoord r u) :=
  funext fun j ↦ by
    simp only [timedRow_apply]
    split_ifs
    · exact flipCoord_dotProduct r _ u
    · rfl

/-- The standard form is equivariant. -/
theorem modelBilin_flip (c : ℕ) (u v : Coord (d + 1)) :
    modelBilin c (fun i ↦ flipCoord r (B i)) u v =
      modelBilin c B (flipCoord r u) (flipCoord r v) := by
  simp only [modelBilin_apply, frameProjection_flip, flipCoord_dotProduct]
  congr 1
  rw [← flipCoord_dotProduct, map_sub, flipCoord_flipCoord]

variable {P Q : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace Q] [T2Space Q]
  {m : ℕ} {kk : Fin (d + 1) → ℕ} {a : SimplexCategory} {D : MovingGrid P kk} {D' : MovingGrid Q kk}
  {μ : (Fin d → ℝ) × P → ℝ} {μ' : (Fin d → ℝ) × Q → ℝ} {c : ℕ} {o : Option (Fin m)}
  (F : C(P, FramingSpace k (d + 1))) (F' : C(Q, FramingSpace k (d + 1)))
  (hA : (profilePatches (timedRows F) μ (modelForm F c) D (standardFrame d P) o).IsPlaced D)
  (hB : (profilePatches (timedRows F') μ' (modelForm F' c) D' (standardFrame d Q) o).IsPlaced D')

include hA hB in
/-- **The model at a reflected framing is the reflected model.** -/
theorem reflect_framingModel (g : C(Canon.TopologicalSimplex a.len, P))
    (g' : C(Canon.TopologicalSimplex a.len, Q)) (hF : ∀ s, F' (g' s) = flipFraming r (F (g s)))
    (hI : D.grid g = D'.grid g') (hD : ∀ s, D.span (g s) = D'.span (g' s))
    (hμ : ∀ s y, μ' (y, g' s) = μ (y, g s)) :
    reflectLabelled ((r : ℕ) + 1) r
        (Sites.labelled hA (tag := fun _ ↦ framingLabel F)
          (fun _ ↦ (framingLabel F).continuous.continuousOn) g) =
      Sites.labelled hB (tag := fun _ ↦ framingLabel F')
        (fun _ ↦ (framingLabel F').continuous.continuousOn) g' := by
  have ht : ∀ u s, profileTimes (timedRows F') μ' (modelForm F' c) (u, g' s) =
      profileTimes (timedRows F) μ (modelForm F c) (flipCoord r u, g s) := fun u s ↦
    profileTimes_flipCoord r
      (fun v ↦ by rw [timedRows_apply, timedRows_apply, hF]; exact timedRow_flip r _ v)
      (fun v ↦ by rw [modelForm_apply, modelForm_apply, hF]; exact modelBilin_flip r _ c v v)
      (hμ s) u
  refine reflect_labelled _ r hA hB _ _ g g' (Equiv.refl _) (fun _ ↦ rfl) hI ?_ ?_ ?_ ?_
  · intro i u s
    change profileTimes (timedRows F') μ' (modelForm F' c) (u, g' s) ∈ D'.span (g' s) ↔
      profileTimes (timedRows F) μ (modelForm F c) (flipCoord r u, g s) ∈ D.span (g s)
    rw [ht, hD]
  · intro i u s _
    change inclLinear (d + 1) (d + 1 + 1) (Patches.markPoint 0 u, _) =
      reflectSpace (d + 1) ((r : ℕ) + 1)
        (inclLinear (d + 1) (d + 1 + 1) (Patches.markPoint 0 (flipCoord r u), _))
    rw [reflectSpace_markPoint, flipCoord_flipCoord, ht]
  · intro i u s l _
    change (Pi.single l 1 : Coord (d + 1)) = timeSign r l • flipCoord r (Pi.single l 1)
    rw [flipCoord_single, smul_smul, timeSign_mul_self, one_smul]
  · intro i u s _
    funext l
    change (if h : (l : ℕ) < k then (F' (g' s)).1 ⟨l, h⟩ else 0) =
      flipCoord r (if h : (l : ℕ) < k then (F (g s)).1 ⟨l, h⟩ else 0)
    split_ifs with h
    · rw [hF]; rfl
    · exact (map_zero _).symm

end Models

end CobordismGeneral.Values
