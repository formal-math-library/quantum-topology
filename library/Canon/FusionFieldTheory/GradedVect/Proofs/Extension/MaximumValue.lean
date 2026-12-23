/-
The sides of the boundary of an oriented theory as values on caps.
-/
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.UpperImage
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.ShearedStart
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignTilt
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.PairCellMaximum
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Contractible
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.FrameAction
import Canon.FusionFieldTheory.Proofs.Extension.ParaboloidExtremum
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal

/-!
# The sides of an oriented boundary are caps

The signs of the sheared hemispheres are joined, on the square, to caps forgetting their frame to
a sign: the lower one to the sheared cap with the negative sign, the upper one to the reversed
sheared cap with the positive sign. At the first stage these caps are squares with one minimum
and one maximum, and all such squares lie in one component.

## Main definitions

* `FusionFieldTheory.Extension.lowerCap`, `upperCap`: the sheared cap on the square, reversed.
* `FusionFieldTheory.Extension.lowerExtremum`, `upperExtremum`: their first stages as extrema.
* `FusionFieldTheory.Extension.birthMaximum`: the maximum of the second births.

## Main results

* `FusionFieldTheory.Extension.π₀_mk_signMap_shearedLower`: the lower side.
* `FusionFieldTheory.Extension.π₀_mk_signMap_shearedUpper`: the upper side.
* `FusionFieldTheory.Extension.π₀_mk_signMap_shearedUpper_birthMaximum`: the upper side is the
  maximum of the second births.
* `FusionFieldTheory.Extension.π₀_mk_signMap_shearedLower_minimum`: the lower side is every
  square with one minimum.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Canon.Bordism
open CobordismLow.Local (part face)
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Slices (slicedType)
open CobordismGeneral.Generation (cubeCorner exists_isPushout_cubeCorner)
open CobordismGeneral.Values

noncomputable section

namespace FusionFieldTheory.Extension

/-- The square lies in the corner. -/
theorem squareHom_mem : face (squareHom 0) ∈ cubeCorner 0 := by
  obtain ⟨-, k, -, hk, -⟩ := exists_isPushout_cubeCorner 0
  have hv : (((k.app (cubeCell 1)).app (op ⦋0⦌) (𝟙 _)).1 : _) = squareHom 0 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hk _) (op ⦋0⦌)) _).trans
      (Category.comp_id (squareHom 0) :)
  exact hv ▸ ((k.app _).app (op ⦋0⦌) (𝟙 _)).2

/-- **The sheared cap on the square.** -/
def lowerCap : ((fieldBord (frameType 2 2)).obj (cubeCell 1)) _⦋0⦌ :=
  ((shearedCap 0).app (cubeCell 1)).app (op ⦋0⦌) ⟨squareHom 0, squareHom_mem⟩

/-- **The sheared cap on the square, its last time reflected.** -/
def upperCap : ((fieldBord (frameType 2 2)).obj (cubeCell 1)) _⦋0⦌ :=
  ((frameReversal (r := 2) (Fin.last 1)).inv.app (cubeCell 1)).app (op ⦋0⦌) lowerCap

/-- The sheared start of the lower hemisphere is joined to the tilt of the cap. -/
theorem π₀_mk_shearedLower :
    SSet.π₀.mk (shearedLower 0) =
      SSet.π₀.mk (((halfTilt (n := 1) (neg_ne_zero.2 one_ne_zero)).app (cubeCell 1)).app (op ⦋0⦌)
        lowerCap) := by
  refine ((congrArg SSet.π₀.mk ((start_squareHom squareHom_mem).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_shearedLowerPath (j := 0) (cubeCell 1))
      (op ⦋0⦌)) _).symm)).trans
    (π₀_mk_app_ι₀_eq_ι₁ ((shearedLowerPath 0).app (cubeCell 1)) _)).trans ?_
  exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ι₁_shearedLowerPath (j := 0) (neg_ne_zero.2 one_ne_zero) (cubeCell 1)) (op ⦋0⦌)) _)

/-- **The sign of the lower hemisphere is the cap with the negative sign**, up to a path. -/
theorem π₀_mk_signMap_shearedLower :
    SSet.π₀.mk (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedLower 0).1) =
      SSet.π₀.mk (((frameAt (QuotientGroup.mk (signMatrix ⟨-1, by norm_num⟩) : Signs 2)).app
        (cubeCell 1)).app (op ⦋0⦌) lowerCap) := by
  have h := congrArg (SSet.mapπ₀ (((halfSub 1 (-1)).ι ≫ signMap 1).app (cubeCell 1)))
    π₀_mk_shearedLower
  replace h := (SSet.mapπ₀_mk _ _).symm.trans (h.trans (SSet.mapπ₀_mk _ _))
  let a : {x : ℝ // x * x = 1} := ⟨-1, by norm_num⟩
  refine h.trans ?_
  refine ((congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ι₀_signTiltPath_tilt a (cubeCell 1)) (op ⦋0⦌)) lowerCap).symm).trans
    (π₀_mk_app_ι₀_eq_ι₁ ((signTiltPath a 1).app (cubeCell 1)) lowerCap)).trans ?_
  exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ι₁_signTiltPath a 1 (cubeCell 1)) (op ⦋0⦌)) lowerCap)

/-- **The sign of the upper hemisphere is the reversed cap with the positive sign**, up to a
path. -/
theorem π₀_mk_signMap_shearedUpper :
    SSet.π₀.mk (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedUpper 0).1) =
      SSet.π₀.mk (((frameAt (QuotientGroup.mk 1 : Signs 2)).app (cubeCell 1)).app (op ⦋0⦌)
        upperCap) := by
  have h := congrArg (SSet.mapπ₀ ((upperImage 1).app (cubeCell 1))) π₀_mk_shearedLower
  replace h := (SSet.mapπ₀_mk _ _).symm.trans (h.trans (SSet.mapπ₀_mk _ _))
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (whiskerLeft_halfTilt_upperImage (n := 1) (neg_ne_zero.2 one_ne_zero)) (cubeCell 1))
      (op ⦋0⦌)) lowerCap
  replace h := congrArg (SSet.mapπ₀ (((halfSub 1 1).ι ≫ signMap 1).app (cubeCell 1)))
    (((congrArg SSet.π₀.mk (upperImage_shearedLower (j := 0))).symm.trans h).trans
      (congrArg SSet.π₀.mk e))
  replace h := (SSet.mapπ₀_mk _ _).symm.trans (h.trans (SSet.mapπ₀_mk _ _))
  let a : {x : ℝ // x * x = 1} := ⟨1, one_mul 1⟩
  refine h.trans ?_
  refine ((congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ι₀_signTiltPath_upperTilt (cubeCell 1)) (op ⦋0⦌)) upperCap).symm).trans
    (π₀_mk_app_ι₀_eq_ι₁ ((signTiltPath a (-1)).app (cubeCell 1)) upperCap)).trans ?_
  refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ι₁_signTiltPath a (-1) (cubeCell 1)) (op ⦋0⦌)) upperCap)).trans ?_
  rw [mk_signMatrix_one]

/-- The left ends of the intervals of the cap of the plane. -/
theorem capLo_plane (j : ℕ) :
    capLo (n := 1) 0 j = 3 * (j : ℝ) - 2 ∧ capLo (n := 1) 1 j = 5 / 2 * (j : ℝ) - 3 :=
  ⟨rfl, rfl⟩

/-- The slots of the square. -/
abbrev cubeSlots : ∀ i : Fin 2, Fin (((cubeCell (n := 1)).2.unop i).len + 1) →o Fin 2 :=
  fun _ ↦ OrderHom.id

/-- The sheared moving cap at its first stage, on the square. -/
def lowerStage : ((fieldBord (frameType 2 2)).obj (cubeCell 1)) _⦋0⦌ :=
  shearBox (capMember (n := 1) (a := ⦋0⦌) (ContinuousMap.const _ 0)) (isCapLike_capMember _)

/-- Its reflection in the last time. -/
def upperStage : ((fieldBord (frameType 2 2)).obj (cubeCell 1)) _⦋0⦌ :=
  ((frameReversal (r := 2) (Fin.last 1)).inv.app (cubeCell 1)).app (op ⦋0⦌) lowerStage

/-- **The sheared cap is joined to its first stage.** -/
theorem π₀_mk_lowerCap : SSet.π₀.mk lowerCap = SSet.π₀.mk lowerStage := by
  refine Eq.trans ?_ ((π₀_mk_app_ι₀_eq_ι₁ ((shearedCapPath 0).app (cubeCell 1))
    ⟨squareHom 0, squareHom_mem⟩).symm.trans (congrArg SSet.π₀.mk ?_))
  · rfl
  · exact (shearedFamily_congr rfl (congrArg capMember intervalReading_read.1) squareHom_mem
      squareHom_mem (isCapLike_capMember _) (isCapLike_capMember _)).trans
        (shearedFamily_square squareHom_mem _ _)

/-- The reflected sheared cap is joined to the reflection of its first stage. -/
theorem π₀_mk_upperCap : SSet.π₀.mk upperCap = SSet.π₀.mk upperStage :=
  (SSet.mapπ₀_mk _ _).symm.trans ((congrArg
    (SSet.mapπ₀ ((frameReversal (r := 2) (Fin.last 1)).inv.app (cubeCell 1)))
      π₀_mk_lowerCap).trans (SSet.mapπ₀_mk _ _))

/-- **The reflected sheared cap is a square with one maximum**, its labels zero. -/
def upperExtremum :
    (CobordismLow.Sites.extremumPart (-1) Set.univ (cubeCell 1) (0 : Fin 1) cubeSlots : SSet.{0})
      _⦋0⦌ :=
  ⟨(CobordismLow.DimensionTwo.Framed.zeroLabels.app (cubeCell 1)).app (op ⦋0⦌) upperStage,
    isExtremumAt_of_paraboloid (Or.inr rfl) _
      mem_total_reverseFamily_shearBox_capMember_zero fun s i ↦ by
        refine OrderHom.ext _ _ (funext fun j ↦ ?_)
        change CobordismLow.Sites.slot (reverseGrid (Fin.last 1) ((capGrid 1).grid _) i) _ s j = j
        change Fin 2 at j
        fin_cases j <;> fin_cases i <;>
          simp [CobordismLow.Sites.slot_eq_zero_iff, CobordismLow.Sites.slot_eq_one_iff,
            reverseGrid, reverseIntervals, capGrid, capLo_plane] <;> norm_num⟩

/-- The first stage with its frames turned to the negative sign. -/
def lowerTurned : ((fieldBord (frameType 2 2)).obj (cubeCell 1)) _⦋0⦌ :=
  TwoDim.changeFrames (ContinuousMap.const _ (signMatrix ⟨-1, by norm_num⟩)⁻¹)
    (lowerStage : StructuredFamily (fieldStructure (frameType 2 2)) _ _ _)

/-- **The turned sheared cap is a square with one minimum**, its labels zero. -/
def lowerExtremum :
    (CobordismLow.Sites.extremumPart 1 Set.univ (cubeCell 1) (0 : Fin 1) cubeSlots : SSet.{0})
      _⦋0⦌ :=
  ⟨(CobordismLow.DimensionTwo.Framed.zeroLabels.app (cubeCell 1)).app (op ⦋0⦌) lowerTurned,
    isExtremumAt_of_paraboloid (Or.inl rfl) _
      mem_total_shearBox_capMember_zero fun s i ↦ by
        refine OrderHom.ext _ _ (funext fun j ↦ ?_)
        change CobordismLow.Sites.slot ((capGrid 1).grid _ i) _ s j = j
        change Fin 2 at j
        fin_cases j <;> fin_cases i <;>
          simp [CobordismLow.Sites.slot_eq_zero_iff, CobordismLow.Sites.slot_eq_one_iff,
            capGrid, capLo_plane] <;> norm_num⟩

/-- **The sign of the upper hemisphere is a maximum with the positive sign**, up to a path. -/
theorem π₀_mk_signMap_shearedUpper_extremum :
    SSet.π₀.mk (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedUpper 0).1) =
      SSet.π₀.mk (((CobordismLow.DimensionTwo.Framed.forgetLabels ≫
        frameAt (QuotientGroup.mk 1 : Signs 2)).app (cubeCell 1)).app (op ⦋0⦌)
          upperExtremum.1) := by
  refine π₀_mk_signMap_shearedUpper.trans ?_
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg
    (SSet.mapπ₀ ((frameAt (QuotientGroup.mk 1 : Signs 2)).app (cubeCell 1)))
      π₀_mk_upperCap).trans (SSet.mapπ₀_mk _ _))

/-- A frame read at a sign is the frame turned by the sign, read at the positive sign. -/
theorem frameAt_mk_app (g : Matrix.orthogonalGroup (Fin 2) ℝ) {d : CobordismLow.Local.Index 2}
    {L : SimplexCategoryᵒᵖ} (σ : ((fieldBord (frameType 2 2)).obj d).obj L) :
    ((frameAt (QuotientGroup.mk g : Signs 2)).app d).app L σ =
      ((frameAt (QuotientGroup.mk 1 : Signs 2)).app d).app L
        (TwoDim.changeFrames (ContinuousMap.const _ g⁻¹)
          (σ : StructuredFamily (fieldStructure (frameType 2 2)) _ _ _)) := by
  obtain ⟨h₁, h₂⟩ := value_frameAt (QuotientGroup.mk g : Signs 2) σ
  obtain ⟨k₁, k₂⟩ := value_frameAt (QuotientGroup.mk 1 : Signs 2)
    (d := d) (L := L) (TwoDim.changeFrames (ContinuousMap.const _ g⁻¹)
      (σ : StructuredFamily (fieldStructure (frameType 2 2)) _ _ _))
  refine StructuredFamily.eq_of_value_eq (h₁.trans k₁.symm) fun p hp hp' ↦ ?_
  refine (h₂ p hp (h₁ ▸ hp)).trans (Eq.trans ?_ (k₂ p hp' (k₁ ▸ hp')).symm)
  exact Quotient.sound ⟨g⁻¹, congrArg QuotientGroup.mk (inv_mul_cancel g), rfl⟩

/-- **The sign of the lower hemisphere is a minimum with the positive sign**, up to a path. -/
theorem π₀_mk_signMap_shearedLower_extremum :
    SSet.π₀.mk (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedLower 0).1) =
      SSet.π₀.mk (((CobordismLow.DimensionTwo.Framed.forgetLabels ≫
        frameAt (QuotientGroup.mk 1 : Signs 2)).app (cubeCell 1)).app (op ⦋0⦌)
          lowerExtremum.1) := by
  refine π₀_mk_signMap_shearedLower.trans (((SSet.mapπ₀_mk _ _).symm.trans ((congrArg
    (SSet.mapπ₀ ((frameAt (QuotientGroup.mk (signMatrix ⟨-1, by norm_num⟩) : Signs 2)).app
      (cubeCell 1))) π₀_mk_lowerCap).trans (SSet.mapπ₀_mk _ _))).trans ?_)
  exact congrArg SSet.π₀.mk (frameAt_mk_app _ lowerStage)

/-- The signs of the maximum: both positive. -/
def positiveSigns : CobordismLow.Sites.signSimplices _⦋0⦌ :=
  (ContinuousMap.const _ (true, true) : C(HigherBord.ExtSimplex 0, Bool × Bool))

/-- **The maximum of the second births**, at the positive signs. -/
def birthMaximum :
    (CobordismLow.Sites.extremumPart (-1) Set.univ (cubeCell 1) (0 : Fin 1) cubeSlots : SSet.{0})
      _⦋0⦌ :=
  ⟨CobordismLow.Sites.signFrames.upperLeftFamily
      (CobordismLow.Sites.stdReading (Bool × Bool)) positiveSigns,
    let h := CobordismLow.Sites.isExtremumAt_upperLeft_signFrames positiveSigns
    ⟨h.isExtremum, fun _ _ _ _ ↦ Set.mem_univ _, h.mem_part, h.slot_eq⟩⟩

/-- All squares with one extremum of a sign, read at the positive sign, lie in one component. -/
theorem π₀_mk_extremum_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (x y : (CobordismLow.Sites.extremumPart ε Set.univ (cubeCell 1) (0 : Fin 1) cubeSlots :
      SSet.{0}) _⦋0⦌) :
    SSet.π₀.mk (((CobordismLow.DimensionTwo.Framed.forgetLabels ≫
        frameAt (QuotientGroup.mk 1 : Signs 2)).app (cubeCell 1)).app (op ⦋0⦌) x.1) =
      SSet.π₀.mk (((CobordismLow.DimensionTwo.Framed.forgetLabels ≫
        frameAt (QuotientGroup.mk 1 : Signs 2)).app (cubeCell 1)).app (op ⦋0⦌) y.1) := by
  have h := CobordismLow.Sites.isContractible_extremumPart (d := cubeCell 1) (β := (0 : Fin 1))
    (θ := cubeSlots) hε (fun _ ↦ ⟨rfl, rfl⟩) convex_univ (Set.mem_univ (0 : ℝ × ℝ))
  have e := congrArg (SSet.mapπ₀ ((CobordismLow.Sites.extremumPart ε Set.univ (cubeCell 1)
    (0 : Fin 1) cubeSlots).ι ≫ (CobordismLow.DimensionTwo.Framed.forgetLabels ≫
      frameAt (QuotientGroup.mk 1 : Signs 2)).app (cubeCell 1)))
    ((Canon.IsWeakEquivalence.bijective_mapπ₀ h).1
      (Subsingleton.elim (SSet.mapπ₀ _ (SSet.π₀.mk x)) (SSet.mapπ₀ _ (SSet.π₀.mk y))))
  exact (SSet.mapπ₀_mk _ _).symm.trans (e.trans (SSet.mapπ₀_mk _ _))

/-- **The sign of the upper hemisphere is the maximum of the second births**, up to a path. -/
theorem π₀_mk_signMap_shearedUpper_birthMaximum :
    SSet.π₀.mk (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedUpper 0).1) =
      SSet.π₀.mk (((CobordismLow.DimensionTwo.Framed.forgetLabels ≫
        frameAt (QuotientGroup.mk 1 : Signs 2)).app (cubeCell 1)).app (op ⦋0⦌)
          birthMaximum.1) :=
  π₀_mk_signMap_shearedUpper_extremum.trans (π₀_mk_extremum_eq (Or.inr rfl) _ _)

/-- **The sign of the lower hemisphere is every square with one minimum**, up to a path. -/
theorem π₀_mk_signMap_shearedLower_minimum
    (x : (CobordismLow.Sites.extremumPart 1 Set.univ (cubeCell 1) (0 : Fin 1) cubeSlots :
      SSet.{0}) _⦋0⦌) :
    SSet.π₀.mk (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedLower 0).1) =
      SSet.π₀.mk (((CobordismLow.DimensionTwo.Framed.forgetLabels ≫
        frameAt (QuotientGroup.mk 1 : Signs 2)).app (cubeCell 1)).app (op ⦋0⦌) x.1) :=
  π₀_mk_signMap_shearedLower_extremum.trans (π₀_mk_extremum_eq (Or.inl rfl) _ _)

end FusionFieldTheory.Extension
