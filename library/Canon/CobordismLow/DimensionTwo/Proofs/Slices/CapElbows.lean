import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ListDuality
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowDuality
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairingScalars

/-!
# The bendings of the elbows of coloured curves

With colours along a line, a map out of coloured curves values the lower elbow as the cup of
lists between invertible 1-morphisms.  So its value bends the endomorphisms of the first middle
point by an equivalence; likewise the upper elbow, valued as the cap, bends them out by one.

## Main results

* `CobordismLow.Slices.isEquivalence_bend_lowerCell`: the bending along the lower elbow.
* `CobordismLow.Slices.isEquivalence_bendOut_upperCell`: the bending before the upper elbow.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionOne (Lists.Name Lists.Family Lists.listsDiagram Lists.capFamily
  Lists.capPoints)
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismLow.Slices

variable {Y : Type} [TopologicalSpace Y] {Z : Local.Diagram 2}

/-- The side of the positive point comes first. -/
theorem sideName_true_ne_false : sideName true ≠ sideName false :=
  sideName_injective.ne (by decide)

/-- Five names at the given places of the axis. -/
def axisNames (v : Fin 5 → ℝ) (i : Fin 5) : Lists.Name := Pi.single 0 (v i)

/-- Five places give five names. -/
theorem axisNames_injective {v : Fin 5 → ℝ} (hv : Function.Injective v) :
    Function.Injective (axisNames v) := fun _ _ h ↦ hv (by simpa [axisNames] using congrFun h 0)

/-- The sides come first, for the cup. -/
theorem cupPlaces_injective : Function.Injective (![1, -1, 2, 3, 4] : Fin 5 → ℝ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h)

/-- The sides come after a name, for the cap. -/
theorem capPlaces_injective : Function.Injective (![2, 1, -1, 3, 4] : Fin 5 → ℝ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h)

/-- A cup ends in the fold of the two points. -/
theorem cupFamily_face_zero {a b : Lists.Name} (hab : a ≠ b) :
    (cupFamily hab.symm).pull some (DimensionOne.Lists.faceLevels 0 0) =
      (Lists.capPoints hab).pull (DimensionOne.Lists.labelMap gammaFold) OrderHom.id := by
  open scoped Classical in
  refine DimensionOne.Lists.Family.ext (funext (Fin.forall_fin_one.2 ?_))
  rw [cupFamily, Lists.capPoints, DimensionOne.Lists.Family.lists_pull_ofVec,
    DimensionOne.Lists.Family.lists_pull_ofVec]
  show ([[DimensionOne.Lists.downAt 0 b], [DimensionOne.Lists.upAt 0 a]] : List _).toFinset =
    [[DimensionOne.Lists.upAt 0 a], [DimensionOne.Lists.downAt 0 b]].toFinset
  exact Finset.ext fun l ↦ by simp [or_comm]

/-- A cup starts in the family without components. -/
theorem cupFamily_face_one {a b : Lists.Name} (hab : a ≠ b) :
    (cupFamily hab.symm).pull some (DimensionOne.Lists.faceLevels 0 1) =
      DimensionOne.Lists.Family.empty 1 0 :=
  DimensionOne.Lists.Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl)

variable (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

/-- The two middle points with the colours along a line, as an object over two labels. -/
abbrev middleObj (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z) (f : C(ℝ, Y)) :
    LabelBicat hZ twoLabel :=
  ⟨curveCell u (((recolour f).app _).app (op ⦋0⦌) openLowerEnds.1)⟩

/-- The value of the lower elbow with the colours along a line. -/
abbrev lowerCell (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z) (f : C(ℝ, Y)) :
    Bridge.levelPoint (NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj oneLabel)) 1 :=
  curveCell u (((recolour f).app _).app (op ⦋0⦌) openLowerVertex.1)

/-- **The lower elbow bends.**  With colours along a line its value is the cup between invertible
1-morphisms, so it bends the endomorphisms of the first middle point by an equivalence. -/
theorem isEquivalence_bend_lowerCell (hF : Canon.IsInjectivelyFibrant Z)
    (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z) (f : C(ℝ, Y))
    {o : LabelBicat hZ oneLabel} (hs : startOf (lowerCell u f) = o.mark)
    (ht : endOf (lowerCell u f) = ((labelMap hZ gammaFold).obj (middleObj hZ u f)).mark) :
    (Bicategory.bend (x := Pseudofunctor.EndBicat.pt _) (tensorWith hZ (middleObj hZ u f))
      (valueArr (isSegalSpace_cells_row hZ oneLabel) (isSegalSpace_cells_column hZ oneLabel)
        (lowerCell u f) hs ht)).IsEquivalence := by
  have hn := axisNames_injective cupPlaces_injective
  obtain ⟨z, H, h₀, h₁⟩ := exists_listTheory hF u f
  let P : LabelBicat hZ twoLabel := familyObj hZ z (Lists.capPoints sideName_true_ne_false)
  let E : LabelBicat hZ oneLabel := familyObj hZ z (DimensionOne.Lists.Family.empty 1 0)
  let cup : Lists.Family 1 1 := cupFamily sideName_true_ne_false.symm
  have hA : familyObj hZ z (cup.pull some (DimensionOne.Lists.faceLevels 0 1)) = E :=
    congrArg (familyObj hZ z) (cupFamily_face_one sideName_true_ne_false)
  have hB : familyObj hZ z (cup.pull some (DimensionOne.Lists.faceLevels 0 0)) =
      (labelMap hZ gammaFold).obj P :=
    (congrArg (familyObj hZ z) (cupFamily_face_zero sideName_true_ne_false)).trans
      (labelMap_familyObj hZ z _ _).symm
  have hconj := exists_conj_edgeArr_of_target (hC := hZ) gammaFold
    (curvePath H openLowerEnds) (w := middleObj hZ u f) (w' := P)
    (δ_one_curvePath_open openLowerEnds h₀)
    (δ_zero_curvePath_open openLowerEnds h₁ toListBord_openLowerEnds)
    (curvePath H openLowerVertex) (e := lowerCell u f) (e' := familyValue z cup)
    (δ_one_curvePath_open openLowerVertex h₀)
    (δ_zero_curvePath_open openLowerVertex h₁ (toListBord_openLowerVertex cup (by simp [cup,
      cupFamily])))
    ((map_level_curvePath H _ _).trans ((congrArg (curvePath H)
      (Subtype.ext map_lowerElbow_target)).trans (mapPoint_curvePath H gammaFold _).symm))
    hs ht (o' := E) ((levelMap_familyValue z _ cup).trans (congrArg MarkedBicat.mark hA))
    ((levelMap_familyValue z _ cup).trans (congrArg MarkedBicat.mark hB))
  obtain ⟨j, p, hj, hp, ⟨i⟩⟩ := hconj
  have hP : (pairAXWithY (positivePoint hn hZ z)).pair = P :=
    ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
      (familyObj_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))).symm
  have hE : imgA (positivePoint hn hZ z) = E :=
    (labelMap_familyObj hZ z _ _).trans (congrArg (familyObj hZ z) (by
      rw [DimensionOne.Lists.Family.pull_pull]
      exact DimensionOne.Lists.Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl)))
  exact isEquivalence_bend_cup hn hZ z hP hE p hp j hj _ (hA := hA) (hB := hB) i

/-- The two middle points with the colours along the upper line. -/
abbrev middleUpper (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z) (f : C(ℝ, Y)) :
    LabelBicat hZ twoLabel :=
  ⟨curveCell u (((recolour f).app _).app (op ⦋0⦌) openEndsVertex.1)⟩

/-- The value of the upper elbow with the colours along a line. -/
abbrev upperCell (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z) (f : C(ℝ, Y)) :
    Bridge.levelPoint (NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj oneLabel)) 1 :=
  curveCell u (((recolour f).app _).app (op ⦋0⦌) openArrowVertex.1)

/-- **The upper elbow bends out.**  With colours along a line its value is the cap between
invertible 1-morphisms, so it bends out the endomorphisms of the first middle point by an
equivalence. -/
theorem isEquivalence_bendOut_upperCell (hF : Canon.IsInjectivelyFibrant Z)
    (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z) (f : C(ℝ, Y))
    {o : LabelBicat hZ oneLabel}
    (hs : startOf (upperCell u f) = ((labelMap hZ gammaFold).obj (middleUpper hZ u f)).mark)
    (ht : endOf (upperCell u f) = o.mark) :
    (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hZ (middleUpper hZ u f))
      (valueArr (isSegalSpace_cells_row hZ oneLabel) (isSegalSpace_cells_column hZ oneLabel)
        (upperCell u f) hs ht)).IsEquivalence := by
  have hn := axisNames_injective capPlaces_injective
  obtain ⟨z, H, h₀, h₁⟩ := exists_listTheory hF u f
  let P : LabelBicat hZ twoLabel := familyObj hZ z (Lists.capPoints sideName_true_ne_false)
  let E : LabelBicat hZ oneLabel := familyObj hZ z (DimensionOne.Lists.Family.empty 1 0)
  let cap : Lists.Family 1 1 := Lists.capFamily sideName_true_ne_false
  have hA : familyObj hZ z (cap.pull some (DimensionOne.Lists.faceLevels 0 1)) =
      (labelMap hZ gammaFold).obj P :=
    (congrArg (familyObj hZ z) (DimensionOne.Lists.capFamily_face_one)).trans
      (labelMap_familyObj hZ z _ _).symm
  have hB : familyObj hZ z (cap.pull some (DimensionOne.Lists.faceLevels 0 0)) = E :=
    congrArg (familyObj hZ z) DimensionOne.Lists.capFamily_face_zero
  have hconj := exists_conj_edgeArr_of_source (hC := hZ) gammaFold
    (curvePath H openEndsVertex) (w := middleUpper hZ u f) (w' := P)
    (δ_one_curvePath_open openEndsVertex h₀)
    (δ_zero_curvePath_open openEndsVertex h₁ toListBord_openEndsVertex)
    (curvePath H openArrowVertex) (e := upperCell u f) (e' := familyValue z cap)
    (δ_one_curvePath_open openArrowVertex h₀)
    (δ_zero_curvePath_open openArrowVertex h₁ toListBord_openArrowVertex)
    ((map_level_curvePath H _ _).trans ((congrArg (curvePath H)
      (Subtype.ext map_lineElbow_source)).trans (mapPoint_curvePath H gammaFold _).symm))
    hs ht (o' := E) ((levelMap_familyValue z _ cap).trans (congrArg MarkedBicat.mark hA))
    ((levelMap_familyValue z _ cap).trans (congrArg MarkedBicat.mark hB))
  obtain ⟨p, j, ⟨p', ⟨p₁⟩, ⟨p₂⟩⟩, ⟨j', ⟨j₁⟩, ⟨j₂⟩⟩, ⟨i⟩⟩ := hconj
  have hP : (pairBYWithX' (negativePoint hn hZ z)).pair = P :=
    ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
      (familyObj_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))).symm
  have hE : imgB (negativePoint hn hZ z) = E :=
    (labelMap_familyObj hZ z _ _).trans (congrArg (familyObj hZ z) (by
      rw [DimensionOne.Lists.Family.pull_pull]
      exact DimensionOne.Lists.Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl)))
  let T := labelMap hZ gammaFold
  let a : T.obj P ⟶ E := familyArr hZ z cap hA hB
  let c : T.obj (middleUpper hZ u f) ⟶ o :=
    valueArr (isSegalSpace_cells_row hZ oneLabel) (isSegalSpace_cells_column hZ oneLabel)
      (upperCell u f) hs ht
  have i' : c ≅ T.map p ≫ a ≫ j := i
  have r : a ≅ T.map p' ≫ c ≫ j' :=
    (λ_ a).symm ≪≫
      Bicategory.whiskerRightIso ((T.mapId P).symm ≪≫ T.map₂Iso p₂.symm ≪≫ T.mapComp p' p) a ≪≫
      α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso (T.map p')
        ((ρ_ _).symm ≪≫ Bicategory.whiskerLeftIso _ j₁ ≪≫ α_ _ _ _ ≪≫
          Bicategory.whiskerLeftIso (T.map p) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
            Bicategory.whiskerRightIso i'.symm j')
  exact isEquivalence_bendOut_cap hn hZ z hP hE p' ⟨p, ⟨p₂.symm⟩, ⟨p₁.symm⟩⟩ j'
    ⟨j, ⟨j₂.symm⟩, ⟨j₁.symm⟩⟩ _ r

end CobordismLow.Slices
