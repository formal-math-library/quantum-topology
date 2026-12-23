/-
The elbows of the rows of an exchange are evaluations with the values of caps.
-/
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ElbowCurves
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ElbowSnakes
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedLabels

/-!
# The values of the elbows of an exchange

Boundaries with head at a point and tail a theory of framed curves restrict to the curves without
compact piece, which are lists.  So when the elbow of a row over two labels is the fold alone of
an exchange, oriented, and the last two objects of a boundary over three labels are its two ends,
the value of the elbow is the evaluation of an exact pairing under the units.

## Main results

* `FusionFieldTheory.Extension.labelCut_swap_elbowEnds`: the ends with their labels exchanged.
* `FusionFieldTheory.Extension.exists_exactPairing_elbowRow`: **the exact pairing of an elbow.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
open HigherBord Canon.Bordism
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (saddleSub)
open CobordismLow.DimensionOne (openBord openBordι framesFieldIso toListBord)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites.Exchange (labelIndex middleMember atStart map_label_middleMember)
open CobordismLow.Slices (forgetLast elbowRow elbowEnds)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight lineIndex)
open FusionFieldTheory.CircleValue (headRestrict tailRestrict pointFrom headCell)
open FusionFieldTheory.UnderUnits (unitTensor tensorIso)
open SimplexCategory (const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

/-- The identity of labels fixes curves. -/
theorem labelCut_id {F : Local.Diagram 1} {m : ℕ} {q : SimplexCategory}
    (κ : (F.obj (lineIndex m q)) _⦋0⦌) :
    labelCut (𝟙 _ : @Quiver.Hom SegalGamma _ m m) κ = κ :=
  congrArg (fun t : F.obj (lineIndex m q) ⟶ F.obj (lineIndex m q) ↦ t.app (op ⦋0⦌) κ)
    (F.map_id _)

/-- Cuts along maps of labels of image curves are images. -/
theorem labelCut_imageCurve {F F' : Local.Diagram 1} (t : F ⟶ F') {m m' : ℕ}
    (g : @Quiver.Hom SegalGamma _ m m') {q : SimplexCategory}
    (κ : (F.obj (lineIndex m q)) _⦋0⦌) :
    labelCut g (imageCurve t κ) = imageCurve t (labelCut g κ) :=
  (congrArg (fun s : F.obj (lineIndex m q) ⟶ F'.obj (lineIndex m' q) ↦ s.app (op ⦋0⦌) κ)
    (t.naturality (labelLine g q))).symm

/-- Two composites which agree agree on vertices. -/
theorem app_comp_eq {A B B' C : SSet.{0}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C}
    (e : f ≫ g = f' ≫ g') (x : A _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = g'.app (op ⦋0⦌) (f'.app (op ⦋0⦌) x) :=
  congrArg (fun t : A ⟶ C ↦ t.app (op ⦋0⦌) x) e

variable {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j i : Fin 2)

/-- The curve of the ends of an elbow with their labels exchanged. -/
theorem labelCut_swap_elbowEnds {g g' : Fin 3 → Option (Fin 2)}
    (hg : g = ![some 0, some 1, none] ∧ g' = ![some 1, some 0, none] ∨
      g = ![some 1, some 0, none] ∧ g' = ![some 0, some 1, none]) :
    labelCut TensorObj.swapLabel ((rowCurves 2 0).app (op ⦋0⦌)
        ((saddleOriented.app _).app (op ⦋0⦌) (elbowEnds hv j i g))) =
      (rowCurves 2 0).app (op ⦋0⦌)
        ((saddleOriented.app _).app (op ⦋0⦌) (elbowEnds hv j i g')) := by
  let x := elbowEnds hv j i g
  let y := (saddleOriented.app _).app (op ⦋0⦌) x
  have h := app_comp_eq (rowCurves_label (m := 2) (m' := 2) TensorObj.swapLabel 0) y
  have h' := app_comp_eq (saddleOriented.naturality
    (labelIndex TensorObj.swapLabel (cellIndex 0 0))) x
  refine h.symm.trans (congrArg ((rowCurves 2 0).app (op ⦋0⦌)) (h'.symm.trans
    (congrArg ((saddleOriented.app _).app (op ⦋0⦌)) ?_)))
  refine map_label_middleMember TensorObj.swapLabel fun b ↦ ?_
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases b <;> decide

variable {M : Local.Diagram 2} (hMf : Canon.IsInjectivelyFibrant M)
  (z₀ : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ M}
  {W : joinIndex ⋙ fieldBord (frameType 1 1) ⟶ onLevels shiftLevels ⋙ M}
  (hh : W ≫ headRestrict M = pointFrom _ ≫ z₀)
  (ht : W ≫ tailRestrict M = Functor.whiskerRight joinRight (fieldBord (frameType 1 1)) ≫ φ)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {U : ∀ m : SegalGamma, LabelBicat hM m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hM g).obj (U m) = U m')
  {u : ∀ m : ℕ, levelPoint (pinned (labelCells M m)) 0}
  (hu : ∀ m : ℕ, imageAt (pinnedι _) (u m) = headValue
    (z₀.app (Local.Index.mk m (DimensionTwo.DualPart.cellIndex 0 0)) ≫ M.map (headCell m 0 0)) 0)
  (hue : ∀ m : ℕ, markOf (pinnedMark _) (u m) = (U m).mark)
  (huN : ∀ {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m'), labelPin g (u m) = u m')

include hMf hh ht hu hue huN in
/-- **The value of the elbow of a row of an exchange is the evaluation of an exact pairing**:
the elbow of a row over two labels is the fold alone, oriented, and the last two objects of a
boundary over three labels are its ends. -/
theorem exists_exactPairing_elbowRow {g : Fin 3 → Option (Fin 2)}
    (hg : g = ![some 0, some 1, none] ∨ g = ![some 1, some 0, none])
    {a b c Q T o : LabelBicat hM oneLabel} {zt : TripleObj hM a b c} {wy : TensorObj hM b c Q}
    {or' : TensorObj hM a Q T} {eu : TensorObj hM o (U oneLabel) o}
    (hright : (labelMap hM lastPair).obj zt.triple = wy.pair)
    {n : or'.pair ⟶ eu.pair} {κ : ((fieldBord (frameType 1 1)).obj (lineIndex 2 ⦋1⦌)) _⦋0⦌}
    (hn : mapPoint (pinnedι _) n.edge = (curveCells φ 2 1 0).app (op ⦋0⦌) κ)
    {x₃ : levelPoint (pinned (labelCells M 3)) 0}
    (hstart : startOf n.edge = labelPin foldLast x₃)
    {κ₃ : ((fieldBord (frameType 1 1)).obj (lineIndex 3 ⦋0⦌)) _⦋0⦌}
    (hx : imageAt (pinnedι _) x₃ = (curveCells φ 3 0 0).app (op ⦋0⦌) κ₃)
    (hxa : markOf (pinnedMark _) x₃ = zt.triple.mark)
    {F₃ : U threeLabel ⟶ zt.triple} (hF₃ : IsBoundary W (u 3) κ₃ x₃ F₃.edge)
    (hκ : labelCut sndLabel κ =
      (rowCurves 1 1).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) (elbowRow hv j i)))
    (hκ₃ : labelCut lastPair κ₃ =
      (rowCurves 2 0).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) (elbowEnds hv j i g)))
    {fy : U oneLabel ⟶ b} {fz : U oneLabel ⟶ c}
    (k : (TensorObj.pairFun (unitTensor hU) wy).obj
      ((labelHom hM lastPair (hU lastPair) hright).obj F₃) ≅ (fy, fz))
    {f₁ : U oneLabel ⟶ U oneLabel}
    {B : (labelHom hM gammaFold (unitTensor hU).fold_eq wy.fold_eq).obj
      ((labelHom hM lastPair (hU lastPair) hright).obj F₃) ≫
        ((TensorObj.pairFun or' eu).obj n).2 ⟶ f₁}
    (hB : IsRowValue W (labelPin sndLabel (u 2)) (labelCut sndLabel κ) B) (ν : f₁ ≅ 𝟙 _)
    (εc : (sideBend (unitTensor hU) wy ((TensorObj.pairFun or' eu).obj n).2 fz).obj fy ⟶ 𝟙 _)
    (hεc : (((TensorObj.pairIso (unitTensor hU) wy).app _).symm ≪≫
        (TensorObj.tensor (unitTensor hU) wy).mapIso k).hom ▷ _ ≫ εc = B ≫ ν.hom)
    (i₀ : 𝟙_ (gammaLevel (UnderUnits.diagram hU) 1) ≅ underObj hU (𝟙 (U oneLabel))) :
    ∃ p : ExactPairing (underObj hU fz) (underObj hU fy),
      (tensorIso hU wy fy fz).hom ≫ BicatCoslice.homMk (X := (⟨Q, _⟩ : BicatCoslice (U oneLabel)))
          (Y := ⟨U oneLabel, 𝟙 _⟩) ((TensorObj.pairFun or' eu).obj n).2 εc =
        p.evaluation' ≫ i₀.hom := by
  obtain ⟨g', hg', κc, κP, a', b', hab, hcut, hqc, hqP, hc, hP⟩ :=
    exists_openCurves_elbowRow hv j i
  let ι : openBord ⟶ fieldBord (frameType 1 1) := openBordι ≫ framesFieldIso.hom
  let W' := Functor.whiskerLeft joinIndex ι ≫ W
  have hh' : W' ≫ headRestrict M = pointFrom _ ≫ z₀ := by
    rw [Category.assoc, hh, ← Category.assoc]
    exact congrArg (· ≫ z₀) (CircleValue.pointFrom_unique _)
  have ht' : W' ≫ tailRestrict M = Functor.whiskerRight joinRight openBord ≫
      Functor.whiskerLeft forgetLast ι ≫ φ := by
    rw [Category.assoc, ht, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ φ) ?_
    ext d : 2
    exact (ι.naturality (joinRight.app d)).symm
  have hswap : (TensorObj.swapLabel ≫ TensorObj.swapLabel : twoLabel ⟶ twoLabel) = 𝟙 _ :=
    SegalGamma.hom_ext (by decide +revert)
  have hfold : (TensorObj.swapLabel ≫ gammaFold : twoLabel ⟶ oneLabel) = gammaFold :=
    SegalGamma.hom_ext (by decide +revert)
  obtain ⟨κ₂, h₂, hq₂, hcut₂⟩ : ∃ κ₂ : (openBord.obj (lineIndex 2 ⦋0⦌)) _⦋0⦌,
      imageCurve ι κ₂ = labelCut lastPair κ₃ ∧
        (imageCurve toListBord κ₂ = listRow (DimensionOne.Lists.capPoints hab) ∨
          imageCurve toListBord (labelCut TensorObj.swapLabel κ₂) =
            listRow (DimensionOne.Lists.capPoints hab)) ∧
        cutsAt (const ⦋0⦌ ⦋1⦌ 0) κc = labelCut gammaFold κ₂ := by
    by_cases e : g' = g
    · subst e
      exact ⟨κP, hP.trans hκ₃.symm, Or.inl hqP, hcut⟩
    · refine ⟨labelCut TensorObj.swapLabel κP, ?_, Or.inr ?_,
        hcut.trans (labelCut_labelCut hfold κP).symm⟩
      · refine (labelCut_imageCurve ι _ κP).symm.trans ((congrArg _ hP).trans
          ((labelCut_swap_elbowEnds hv j i ?_).trans hκ₃.symm))
        rcases hg' with h | h <;> rcases hg with h' | h' <;>
          (first
            | exact Or.inl ⟨h, h'⟩
            | exact Or.inr ⟨h, h'⟩
            | exact absurd (h.trans h'.symm) e)
      · rw [labelCut_labelCut hswap, labelCut_id]
        exact hqP
  have hsnd : (foldLast ≫ sndLabel : threeLabel ⟶ oneLabel) = lastPair ≫ gammaFold :=
    SegalGamma.hom_ext (by decide +revert)
  let ev := ((TensorObj.pairFun or' eu).obj n).2
  have hev₀ : ev.edge = labelPin sndLabel n.edge := edge_labelHom hM sndLabel _ _ n
  have hFP : IsBoundary W (u 2) (labelCut lastPair κ₃) (labelPin lastPair x₃)
      ((labelHom hM lastPair (hU lastPair) hright).obj F₃).edge := by
    have h := hF₃.map_label lastPair
    rw [huN] at h
    exact (congrArg (IsBoundary W (u 2) _ _) (edge_labelHom hM lastPair _ hright F₃)).mpr h
  refine exists_exactPairing_of_cap_image hMf z₀ toListBord
    (fun d ↦ (Bridge.isWeakEquivalence_iff _).2
      (DimensionOne.isWeakEquivalence_toListBord_app d))
    hh' ht' hU hu hue huN hcut₂ hqc wy hq₂ (xP := labelPin lastPair x₃) ?_
    (markOf_labelPin lastPair hright hxa) ((isBoundary_whiskerLeft_iff ι W).2 (h₂ ▸ hFP)) k ev ?_
    ?_ ((isRowValue_whiskerLeft_iff ι W).2 ?_) ν εc hεc i₀
  · refine (imageAt_labelPin_eq lastPair hx).trans ?_
    rw [curveCells_whiskerLeft, ← h₂]
    rfl
  · rw [hev₀, curveCells_whiskerLeft]
    refine (imageAt_labelPin_eq sndLabel hn).trans ?_
    rw [hκ, ← hc]
    rfl
  · rw [hev₀]
    refine (levelMap_mapPoint (labelSpace sndLabel) _ n.edge).trans
      ((congrArg (labelPin sndLabel) hstart).trans ?_)
    exact (labelPin_labelPin hsnd x₃).trans (labelPin_labelPin rfl x₃).symm
  · rw [hc, ← hκ, ← huN sndLabel]
    exact hB

end FusionFieldTheory.Extension
