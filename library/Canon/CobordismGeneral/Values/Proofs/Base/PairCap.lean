import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubeCorner
import Canon.CobordismGeneral.Generation.Proofs.Models.Pair
import Canon.CobordismGeneral.Values.Proofs.Base.CornerShapes
import Canon.CobordismGeneral.Values.Proofs.Base.FoldProfile
import Canon.CobordismGeneral.Values.Proofs.Classes.FramingComponents
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapTriangle

/-!
# The cap of the first step in dimension two

At the coordinate framing the configuration of the first step in two directions is, without its
labels, that of the births of indices zero and one at the straight direction.  So theories are
pairs with its corner as the cap.

## Main results

* `CobordismGeneral.Values.cubeAll_firstCap`: the two caps agree without labels.
* `CobordismGeneral.Values.isPairsForm_pairCorner_zero`: **the base of the pairs form.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Matrix HigherCat Canon.Bordism
  CobordismLow
open CobordismLow.Local (part part_mono Sub pairCorner insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (regularSub directionSimplices)
open CobordismGeneral.Generation

noncomputable section

namespace CobordismGeneral.Values

/-- The straight direction, as a parameter. -/
def planeVertex : directionSimplices _⦋0⦌ := ContinuousMap.const _ CobordismLow.Slices.straight

/-- The vector of the models at the coordinate framing. -/
theorem pairFraming_coordinateTuple :
    (orthLast ⟨coordinateTuple one_le_two, coordinateTuple_mem one_le_two⟩ :
        FramingSpace 1 2).1 = fun _ ↦ Pi.single 0 1 := by
  funext i
  obtain rfl : i = Fin.last 0 := Fin.fin_one_eq_zero i
  rw [orthLast_last, frameProjection_eq_zero_of_rows (funext fun j ↦ j.elim0), sub_zero]
  rfl

/-- The times of the model at the coordinate framing are those of the fold. -/
theorem profileTimes_coordinate {P : Type} [TopologicalSpace P] (B : C(P, FramingSpace 1 2))
    (μ : ℝ × P → ℝ) (u : Fin 2 → ℝ) (p : P) (hB : (B p).1 = fun _ ↦ Pi.single 0 1) :
    profileTimes (timedRows B) (foldProfile 0 μ) (modelForm B 0) (u, p) =
      ![u 0, μ (u 0, p) + u 1 ^ 2] := by
  have hind : LinearIndependent ℝ (fun _ : Fin 1 ↦ (Pi.single 0 1 : Fin 2 → ℝ)) := hB ▸ (B p).2
  have hrow : timedRows B p u = fun _ ↦ u 0 := funext fun j ↦ by
    rw [timedRows_apply, timedRow_apply_row (B p).1 u (i := 0) (by simp), hB, single_dotProduct,
      one_mul]
  have hproj : frameProjection (fun _ : Fin 1 ↦ (Pi.single 0 1 : Fin 2 → ℝ)) u =
      u 0 • (Pi.single 0 1 : Fin 2 → ℝ) := by
    conv_lhs => rw [show u = u 0 • (Pi.single 0 1 : Fin 2 → ℝ) +
      (u - u 0 • (Pi.single 0 1 : Fin 2 → ℝ)) by rw [add_sub_cancel]]
    rw [map_add, map_smul, frameProjection_framing hind 0, frameProjection_eq_zero_of_rows
      (u := u - u 0 • (Pi.single 0 1 : Fin 2 → ℝ)) (funext fun j ↦ ?_), add_zero]
    change (Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ (u - u 0 • (Pi.single 0 1 : Fin 2 → ℝ)) = 0
    simp [single_dotProduct]
  funext r
  fin_cases r
  · change profileTimes _ _ _ (u, p) (0 : Fin 1).castSucc = u 0
    rw [profileTimes_castSucc, hrow]
  · change profileTimes _ _ _ (u, p) (Fin.last 1) = μ (u 0, p) + u 1 ^ 2
    rw [profileTimes_last, modelForm_apply, modelBilin_apply, hB, hproj, hrow]
    simp [foldProfile, dotProduct, Fin.sum_univ_two, sq]

/-- The cap of the first step without labels, in two directions. -/
def firstCap : (part (cubeCorner 0)).toDiagram ⟶ fieldBord (frameType 2 2) :=
  Sub.homOfLE (part_mono (cubeCorner_le_region 0)) ≫
    insertParam _ (coordinateFraming (one_le_two : 0 + 1 ≤ 0 + 2)) ≫
      pairFamilies 0 0 one_le_two ≫ CobordismGeneral.forgetLabels 2

/-- **The cap of the first step is the cap of dimension two.** -/
theorem cubeAll_firstCap :
    cubeAll pairCorner 0 ≫ firstCap = planeCap planeVertex := by
  ext c l y
  refine mapValue_fst_family_eq
    ((isBirthModel_pairFamilies 0 0 ⟨y.1, cubeCorner_le_region 0 y.2⟩).isProfileModel_standardFrame
      (pairFraming 0 0) Nat.one_pos one_le_two)
    (CobordismLow.Sites.rotatedFrames.isFoldModel_pair y.1
      ((Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le)) y.2))
    (framingLabel (pairFraming 0 0)).continuous.continuousOn
    CobordismLow.Sites.rotatedFrames.labelAt.continuous.continuousOn _ _ rfl (fun u s ↦ ?_)
    (fun u s ↦ ?_) _ _
  · refine Eq.trans ?_ (profileTimes_coordinate (pairFraming 0 0) _ u _
      ((congrArg Subtype.val (congrArg orthLast ?_)).trans pairFraming_coordinateTuple)).symm
    · change (![u 0, _ + 1 * u 1 ^ 2] : Fin 2 → ℝ) = _
      rw [one_mul]
    · rfl
  · change ![![(1 : ℝ), -0], ![0, 1]] = fun j : Fin 2 ↦ (Pi.single j 1 : Fin 2 → ℝ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Theories in two directions are pairs with the corner of the first step as the cap.** -/
theorem isPairsForm_pairCorner_zero (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    {v : (part (cubeCornerBoundary 0)).toDiagram ⟶
      (regularSub (fieldStructure (frameType 2 2))).toDiagram}
    (w : v ≫ (regularSub (fieldStructure (frameType 2 2))).ι =
      Sub.homOfLE (part_mono (cubeCornerBoundary_le 0)) ≫ firstCap) :
    IsPairsForm (Z := Local.model C) w
      (presentedCaps (B := (part (cubeCorner 0)).toDiagram) hC (cubeAll pairCorner 0)) :=
  isPairsForm_cubeCorner_zero hC hD planeVertex w cubeAll_firstCap

end CobordismGeneral.Values
