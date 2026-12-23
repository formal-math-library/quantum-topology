/-
The second point of the middle of a coloured circle is the reversed framed point.
-/
import Canon.CobordismLow.Structured.Proofs.One.Reversal
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.MiddlePointFrame

/-!
# The downward point

Changing the signs of the frames is an automorphism of the framed curves, with or without colours.
The point of the middle of a cut circle which stands still has its frame pointing down: with the
colours forgotten it is in the component of the reversed point, as the moving one is in that of
the point itself.

## Main definitions and results

* `FusionFieldTheory.CircleValue.curveReversal`: **the reversal of framed curves.**
* `FusionFieldTheory.CircleValue.colouredReversal`: the same keeping colours.
* `FusionFieldTheory.CircleValue.π₀_mk_forgetColour_middlePoint_snd`: **the downward point is the
  reversed point.**
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism
open CobordismLow CobordismLow.Slices
open CobordismLow.DimensionOne (openBord openPoint openReverseBy pointArrow toListBord
  isWeakEquivalence_toListBord_app crossingFamily_point_of_isPositive isPositive
  hasNoCompactPiece_point framesFieldIso)
open CobordismLow.DimensionOne.Lists (singlePoint posName familyVertex listsDiagram
  map_familyVertex)
open CobordismLow.Opens (fieldBord fieldBordMap)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (forgetColour)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- Changing the signs of the vectors keeps frames. -/
theorem isAdmissible_neg {W : Submodule ℝ (Ambient 1)} {v : Fin 1 → Ambient 1}
    (h : (frameType 1 1).IsAdmissible W v) : (frameType 1 1).IsAdmissible W (-v) :=
  ⟨h.1.neg, fun i ↦ W.neg_mem (h.2 i)⟩

/-- Changing the signs of the vectors of a frame is continuous. -/
theorem continuous_negFrame : Continuous fun v : Fin 1 → Ambient 1 ↦ -v :=
  (continuous_const_smul (-1 : ℝ)).congr (neg_one_smul ℝ)

/-- The map changing the signs of the vectors of framed curves. -/
def negFrame : curves ⟶ curves :=
  fieldBordMap ⟨fun v : Fin 1 → Ambient 1 ↦ -v, continuous_negFrame⟩ fun _ _ h ↦ isAdmissible_neg h

/-- Changing the signs twice changes nothing. -/
theorem negFrame_negFrame : negFrame ≫ negFrame = 𝟙 curves := by
  ext d L σ
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ neg_neg (G := Fin 1 → Ambient 1) _

/-- **The reversal of framed curves.** -/
def curveReversal : curves ≅ curves :=
  ⟨negFrame, negFrame, negFrame_negFrame, negFrame_negFrame⟩

variable (Y : Type) [TopologicalSpace Y]

/-- The map changing the signs of the vectors of coloured curves and keeping their colours. -/
def negColouredFrame :
    fieldBord (colouredFrameType Y) ⟶ fieldBord (colouredFrameType Y) :=
  fieldBordMap
    ⟨fun v : (Fin 1 → Ambient 1) × Y ↦ (-v.1, v.2),
      (continuous_negFrame.comp continuous_fst).prodMk continuous_snd⟩
    fun _ _ h ↦ ⟨isAdmissible_neg h.1, trivial⟩

/-- Changing the signs twice changes nothing, colours or not. -/
theorem negColouredFrame_negColouredFrame : negColouredFrame Y ≫ negColouredFrame Y = 𝟙 _ := by
  ext d L σ
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦
    Prod.ext (neg_neg (G := Fin 1 → Ambient 1) _) rfl

/-- **The reversal of coloured curves.** -/
def colouredReversal : fieldBord (colouredFrameType Y) ≅ fieldBord (colouredFrameType Y) :=
  ⟨negColouredFrame Y, negColouredFrame Y, negColouredFrame_negColouredFrame Y,
    negColouredFrame_negColouredFrame Y⟩

/-- Forgetting colours commutes with the reversals. -/
theorem colouredReversal_hom_forgetColour :
    (colouredReversal Y).hom ≫ forgetColour Y = forgetColour Y ≫ curveReversal.hom := by
  ext d L σ
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- The entry of the reversing matrix. -/
theorem neg_one_apply :
    ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := by
  change (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = -1
  simp

/-- The reversed segment points downwards. -/
theorem toListBord_openReverseBy_openPoint :
    (toListBord.app (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌)
        (((openReverseBy (-1)).app _).app (op ⦋0⦌) openPoint) =
      familyVertex (singlePoint false posName) :=
  ComposableArrows.ext₀ (crossingFamily_point_of_isPositive (a := ⦋0⦌) (hasNoCompactPiece_point 0)
    _ (fun q ↦ by
      change decide (0 < (∑ l : Fin 1,
        ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 l •
          ((Framing.standard 1 _).vec q l)).2 0) = false
      simp [Framing.standard, neg_one_apply]) _)

/-- The second end of the upper elbow, as an open curve, is in the component of the reversed
point. -/
theorem π₀_mk_openEnds_second :
    SSet.π₀.mk ((openBord.map (pointArrow 1)).app (op ⦋0⦌)
        (((forgetOpen ℝ).app _).app (op ⦋0⦌) openEndsVertex)) =
      SSet.π₀.mk (((openReverseBy (-1)).app _).app (op ⦋0⦌) openPoint) := by
  refine ((Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_toListBord_app _)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, toListBord_openReverseBy_openPoint]
  refine Eq.trans (congrArg SSet.π₀.mk ?_)
    (π₀_mk_familyVertex_singlePoint false (sideName false) posName)
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (toListBord.naturality (pointArrow 1)) (op ⦋0⦌)) _).trans ?_
  refine (congrArg ((listsDiagram.map _).app (op ⦋0⦌))
    (toListBord_forgetOpen openEndsVertex fun φ hφ s ↦
      crossingFamily_lineEnds φ (fun p ↦ congrFun (hφ p) 0) s)).trans ?_
  exact (map_familyVertex (pointArrow 1) _).trans
    (congrArg familyVertex DimensionOne.Lists.capPoints_second)

/-- **The downward point is the reversed point**: with colours forgotten the second point of the
middle is in the component of the reversal of the framed point. -/
theorem π₀_mk_forgetColour_middlePoint_snd :
    SSet.π₀.mk (((forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 1)) =
      SSet.π₀.mk ((curveReversal.hom.app _).app (op ⦋0⦌) (framesPoint 1)) := by
  refine (HigherCat.Bridge.π₀_mk_app_eq ((forgetColour PUnit.{1}).app _)
    ((congrArg SSet.π₀.mk (middlePoint_eq_plainColour 1)).trans
      (HigherCat.Bridge.π₀_mk_app_eq
        ((plainColour PUnit.unit.{1}).app (DimensionOne.Index.mk 1 0))
        π₀_mk_openEnds_second))).trans (congrArg SSet.π₀.mk ?_)
  refine StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ funext fun i ↦ ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change ∑ l : Fin 1, ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 l • _ =
    -_
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_one_apply,
    neg_one_smul]
  rfl

end FusionFieldTheory.CircleValue
