/-
The family on loops of parameters at the selected boundary and its selection.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.FamilyLoops
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartReflect
import Canon.FusionFieldTheory.Proofs.Powers.PowerTarget

/-!
# The selected loops

Restricted along loops of parameters, a collapsed family at the selected boundary has head and
outer faces those of the theory read by constants, and at every pin of the head its value on the
arc of the cap is an invertible boundary beside one cell. Constant cells closed by the counit over
the conjugate of the selected counit select this cell when the composite of the halves selects
their endomorphisms, so when non-zero morphisms from their labels are fixed by the loop. The
selected cells are the restrictions of one cell of the whole family.

## Main results

* `FusionFieldTheory.exists_selectedLoops`: **the selection by loops.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed Limits Canon.Bordism HigherBord
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast directionSimplices)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight pointIndex)
open FusionFieldTheory.Extension (targetMap modelMap HasTwoCells IsRowValue headValue cutsAt
  IsStrictBoundary)
open FusionFieldTheory.Dualizable (TCReading)
open FusionFieldTheory.CircleValue (collapsedCurves pointFrom unitVertices headRestrict
  tailRestrict arcCurve)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open FusionFieldTheory.Powers
open TensorCat
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {F : (D ⋙ truncation 2 1) ⟶ A ⋙ truncation 2 1}
  (hF : ∀ n K, CobordismLow.DualLink.IsComponentInclusion ((F.app n).app K))
  (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1 (F.app oneLabel)).app a))
  (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
  {hM : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}
  {u : (coherentNat (forgetLast ⋙ CircleValue.curves)
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  (s : directionSimplices _⦋0⦌)
  {G : Type} {E : FinTensorCat.{0, 0, 1} k}

-- The clauses of the halves and of the selection are long types.
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
include hF harr hC hcut in
/-- **The selection by loops.** Where constant cells over labels select the composite of the halves
of the family along each loop exactly when non-zero morphisms from the labels are fixed by it, the
values of the restrictions on the arc are selected so by the cells closed by the counit over the
selected one. -/
theorem exists_selectedLoops
    (pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) {S : SSet.{0}}
    {φS : forgetLast ⋙ collapsedCurves ⟶ model (D ⋙ truncation 2 1) ⋙ ihom S}
    {WS : joinIndex ⋙ collapsedCurves ⟶
      onLevels shiftLevels ⋙ (model (D ⋙ truncation 2 1) ⋙ ihom S)}
    (hφS : Functor.whiskerLeft forgetLast CircleValue.collapse ≫ φS =
        strictHom u ≫ constPower (model (D ⋙ truncation 2 1)) S ∧
      WS ≫ headRestrict (model (D ⋙ truncation 2 1) ⋙ ihom S) =
        pointFrom _ ≫ unitVertices (D ⋙ truncation 2 1) pp ≫
          constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) S ∧
      WS ≫ tailRestrict (model (D ⋙ truncation 2 1) ⋙ ihom S) =
        Functor.whiskerRight joinRight collapsedCurves ≫ φS)
    (hWSb : ∀ {K : SSet.{0}} (l : K ⟶ S) (m : ℕ),
      IsStrictBoundary (strictHom u ≫ constPower (model (D ⋙ truncation 2 1)) K)
        (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ WS ≫
          Functor.whiskerLeft _ (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre l))) m
        ((unitVertices (D ⋙ truncation 2 1) pp ≫
            constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) K).app
              (Local.Index.mk m (cellIndex 0 0)) ≫
          (model (D ⋙ truncation 2 1) ⋙ ihom K).map (CircleValue.headCell m 0 0)))
    {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {f₁ : a ⟶ b} {f₂ : b ⟶ a} {lL : a ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2)
    (hl : lL.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2)
    {q₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
    (hq₀ : imageAt (pinnedι _) q₀ = headValue
      ((unitVertices (D ⋙ truncation 2 1) pp).app (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (CircleValue.headCell 1 0 0)) 0)
    (hqa : markOf (pinnedMark (diagramCells (model (D ⋙ truncation 2 1)))) q₀ = a.mark)
    {R : TCReading k (LabelBicat hN oneLabel)}
    {c : FinBimodCat k (FinTensorCat.vect k) E} {ev : FinBimodCat k E (FinTensorCat.vect k)}
    (e₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
      hN (modelMap F) oneLabel).obj a) (R.pt (FinTensorCat.vect k)))
    (e₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
      hN (modelMap F) oneLabel).obj b) (R.pt E))
    (j₁ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
      oneLabel).map f₁ ≅ (e₀.hom ≫ R.one c) ≫ e₁.inv)
    (j₂ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
      oneLabel).map f₂ ≅ e₁.hom ≫ R.one ev ≫ e₀.inv)
    (adj' : Bicategory.Adjunction (R.one ev) (R.one c))
    {Y : c ⟶ c}
    (Sel : (G → (Y ⟶ Y)) → Prop) (r : G → (circle ⟶ S))
    (hK : ∀ {hMS : IsSymmetricMonoidalComplete
        (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
      (adjF : Bicategory.Adjunction f₂ f₁),
      (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
          oneLabel).map₂ adjF.counit =
        (conjugateMapCompIso (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
            (modelMap F) oneLabel) e₀ e₁ j₁ j₂).hom ≫
          e₀.hom ◁ (adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫
            ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
              oneLabel).mapId a).inv →
      let ΦS := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel
      ∀ (P : ΦS.obj a ⟶ ΦS.obj a) (Q : ΦS.obj a ⟶ ΦS.obj b), DimensionTwo.DualPart.IsInvertible P →
      ∀ (R₀ : ΦS.obj a ⟶ ΦS.obj b) (w : P ≫ R₀ ≅ Q) (u' : ΦS.map f₁ ⟶ R₀)
        (c₂ : R₀ ≫ ΦS.map f₂ ⟶ 𝟙 (ΦS.obj a)) (u'' : R₀ ⟶ ΦS.map f₁),
      u'' = (ΦS.mapAdjunction adjF).homEquiv₂ c₂ ≫ (λ_ (ΦS.map f₁)).hom →
      IsRowValue WS (Extension.targetPin (constPower (model (D ⋙ truncation 2 1)) S) (m := 1) q₀)
        (cutsAt (SimplexCategory.δ (2 : Fin 3)) (topCurve CircleValue.collapse s))
        (Bicategory.whiskerLeft (c := ΦS.obj b) P u' ≫ w.hom) →
      IsRowValue WS (Extension.targetPin (constPower (model (D ⋙ truncation 2 1)) S) (m := 1) q₀)
        (cutsAt (SimplexCategory.δ (0 : Fin 3)) (topCurve CircleValue.collapse s))
        (w.inv ▷ ΦS.map f₂ ≫ (α_ P R₀ (ΦS.map f₂)).hom ≫
          Bicategory.whiskerLeft (c := ΦS.obj a) P c₂ ≫ (ρ_ P).hom) →
      ∃ A₀ : G → (Y ⟶ Y), Sel A₀ ∧
        ∀ (γ : G) (κ : f₁ ⟶ f₁) (l : c ⟶ c),
          (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
              oneLabel).map₂ κ ≫ j₁.hom = j₁.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv →
          let Tm := targetMap hMS hM (Functor.curry.map
            (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre (r γ)))) oneLabel
          (HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
              (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
              (Tm.map₂ (ΦS.map₂ κ)) (Tm.map₂ (u' ≫ u'')) ↔
            ∃ σ : l ⟶ Y, σ ≠ 0 ∧ σ ≫ A₀ γ = σ)) :
    let ΦK := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hM
      (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) circle)) oneLabel
    ∃ W₀ : G → (joinIndex ⋙ collapsedCurves ⟶
        onLevels shiftLevels ⋙ (model (D ⋙ truncation 2 1) ⋙ ihom circle)),
      (∀ γ, W₀ γ = WS ≫ Functor.whiskerLeft (onLevels shiftLevels)
        (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre (r γ)))) ∧
      (∀ γ, (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ W₀ γ) ≫
          headRestrict (model (D ⋙ truncation 2 1) ⋙ ihom circle) =
        pointFrom _ ≫ unitVertices (D ⋙ truncation 2 1) pp ≫
          constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) circle) ∧
      (∀ γ, (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ W₀ γ) ≫
          tailRestrict (model (D ⋙ truncation 2 1) ⋙ ihom circle) =
        Functor.whiskerRight joinRight CircleValue.curves ≫ strictHom u ≫
          constPower (model (D ⋙ truncation 2 1)) circle) ∧
      ∃ (adjF : Bicategory.Adjunction f₂ f₁) (A₀ : G → (Y ⟶ Y))
        (v : G → (ΦK.map lL ⟶ 𝟙 (ΦK.obj a))),
        (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
            oneLabel).map₂ adjF.counit =
          (conjugateMapCompIso (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap F) oneLabel) e₀ e₁ j₁ j₂).hom ≫
            e₀.hom ◁ (adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫
              ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
                oneLabel).mapId a).inv ∧
        Sel A₀ ∧
        (∀ γ {v₁ : levelPoint (pinned (diagramCells
              (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0} {e : LabelBicat hM oneLabel},
          imageAt (pinnedι _) v₁ = headValue ((unitVertices (D ⋙ truncation 2 1) pp ≫
            constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) circle).app
              (Local.Index.mk 1 (cellIndex 0 0)) ≫
            (model (D ⋙ truncation 2 1) ⋙ ihom circle).map (CircleValue.headCell 1 0 0)) 0 →
          markOf (pinnedMark _) v₁ = e.mark →
          ∃ Q : e ⟶ ΦK.obj a, DimensionTwo.DualPart.IsInvertible Q ∧
            IsRowValue (W₀ γ) v₁
              ((arcCurve CircleValue.collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
              (Bicategory.whiskerLeft (c := ΦK.obj a) Q (v γ) ≫ (ρ_ Q).hom)) ∧
        (∀ (γ : G) (κ : f₁ ⟶ f₁) (l : c ⟶ c),
          (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
              oneLabel).map₂ κ ≫ j₁.hom = j₁.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv →
          (HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
              (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
              (ΦK.map₂ ((isoOfCell (Extension.rowComp h₁.symm h₂.symm hl.symm)).hom ≫
                κ ▷ f₂ ≫ adjF.counit) ≫ (ΦK.mapId a).hom) (v γ) ↔
            ∃ σ : l ⟶ Y, σ ≠ 0 ∧ σ ≫ A₀ γ = σ)) ∧
        let ΦS := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
          (isSymmetricMonoidalComplete_modelPower S hC)
          (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel
        ∃ (vS : ΦS.map lL ⟶ 𝟙 (ΦS.obj a)) (P : ΦS.obj a ⟶ ΦS.obj a),
          DimensionTwo.DualPart.IsInvertible P ∧
          IsRowValue WS (Extension.targetPin (constPower (model (D ⋙ truncation 2 1)) S) (m := 1)
            q₀)
            ((arcCurve CircleValue.collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
            (Bicategory.whiskerLeft (c := ΦS.obj a) P vS ≫ (ρ_ P).hom) ∧
          (∃ (Q : ΦS.obj a ⟶ ΦS.obj b) (R₀ : ΦS.obj a ⟶ ΦS.obj b) (w : P ≫ R₀ ≅ Q)
              (u' : ΦS.map f₁ ⟶ R₀) (c₂ : R₀ ≫ ΦS.map f₂ ⟶ 𝟙 (ΦS.obj a)),
            IsRowValue WS (Extension.targetPin (constPower (model (D ⋙ truncation 2 1)) S) (m := 1)
                q₀) (cutsAt (SimplexCategory.δ (2 : Fin 3)) (topCurve CircleValue.collapse s))
              (Bicategory.whiskerLeft (c := ΦS.obj b) P u' ≫ w.hom) ∧
            IsRowValue WS (Extension.targetPin (constPower (model (D ⋙ truncation 2 1)) S) (m := 1)
                q₀) (cutsAt (SimplexCategory.δ (0 : Fin 3)) (topCurve CircleValue.collapse s))
              (w.inv ▷ ΦS.map f₂ ≫ (α_ P R₀ (ΦS.map f₂)).hom ≫
                Bicategory.whiskerLeft (c := ΦS.obj a) P c₂ ≫ (ρ_ P).hom)) ∧
          ∀ (γ : G) {f : a ⟶ a} (x : f ⟶ 𝟙 a) (y : f ⟶ lL),
            let Tm := targetMap (isSymmetricMonoidalComplete_modelPower S hC) hM (Functor.curry.map
              (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre (r γ)))) oneLabel
            HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
                (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
                (ΦK.map₂ x ≫ (ΦK.mapId a).hom) (ΦK.map₂ y ≫ v γ) ↔
              HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
                (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
                (Tm.map₂ (ΦS.map₂ x ≫ (ΦS.mapId a).hom)) (Tm.map₂ (ΦS.map₂ y ≫ vS)) := by
  intro ΦK
  let C := D ⋙ truncation 2 1
  have hMS : IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom S)) :=
    isSymmetricMonoidalComplete_modelPower S hC
  obtain ⟨adjF, hadjF⟩ := Extension.exists_adjunction_modelMap hF harr e₀ e₁ j₁ j₂ adj'
  have hW := hWSb (𝟙 S) 1
  have hWS : IsStrictBoundary (strictHom u ≫ constPower (model C) S)
      (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ WS) 1
      ((unitVertices C pp ≫ constPower (onLevels colLevels ⋙ model C) S).app
          (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model C ⋙ ihom S).map (CircleValue.headCell 1 0 0)) := by
    simpa using hW
  have hhead : ∀ {K : SSet.{0}} (l : K ⟶ S),
      ((unitVertices C pp ≫ constPower (onLevels colLevels ⋙ model C) S).app
          (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model C ⋙ ihom S).map (CircleValue.headCell 1 0 0)) ≫
          (Functor.whiskerLeft (model C) (pre l)).app _ =
      (unitVertices C pp ≫ constPower (onLevels colLevels ⋙ model C) K).app
          (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model C ⋙ ihom K).map (CircleValue.headCell 1 0 0) := by
    intro K l
    rw [Category.assoc, (Functor.whiskerLeft (model C) (pre l)).naturality, ← Category.assoc,
      ← Extension.constPower_comp_pre (onLevels colLevels ⋙ model C) l]
    simp only [NatTrans.comp_app, Category.assoc]
    rfl
  have hu₀ : imageAt (pinnedι _) (Extension.targetPin (constPower (model C) S) (m := 1) q₀) =
      headValue ((unitVertices C pp ≫ constPower (onLevels colLevels ⋙ model C) S).app
          (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model C ⋙ ihom S).map (CircleValue.headCell 1 0 0)) 0 := by
    refine (Extension.imageAt_targetPin _ q₀).trans
      ((congrArg (imageAt (Extension.targetCells _ 1)) hq₀).trans ?_)
    have e : ((unitVertices C pp).app (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model C).map (CircleValue.headCell 1 0 0)) ≫ (constPower (model C) S).app _ =
      (unitVertices C pp ≫ constPower (onLevels colLevels ⋙ model C) S).app
          (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model C ⋙ ihom S).map (CircleValue.headCell 1 0 0) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((constPower (model C) S).naturality (CircleValue.headCell 1 0 0))).trans
          (Category.assoc _ _ _).symm)
    exact congrArg (fun t ↦ headValue t 0) e
  let ΦS := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
    (Functor.curry.map (constPower (model C) S)) oneLabel
  have hue : markOf (pinnedMark (diagramCells (model C ⋙ ihom S)))
      (Extension.targetPin (constPower (model C) S) (m := 1) q₀) = (ΦS.obj a).mark :=
    ((Extension.targetMarkMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
      (Functor.curry.map (constPower (model C) S)) oneLabel).markOf_mapPoint q₀).trans
      (congrArg (Extension.targetMarkMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model C) S)) oneLabel).marks hqa)
  obtain ⟨P, Q, hP, R₀, w, u', c₂, u'', vS, hu'', hVS, hVf, hVg, hloop⟩ :=
    CircleValue.exists_loopValue hC hcut s hWS hu₀ hue hL hLp adjF h₁ h₂ hl
  obtain ⟨A₀, hA₀, hiff⟩ := hK adjF hadjF P Q hP R₀ w u' c₂ u'' hu'' hVf hVg
  choose v hv hsel using fun γ ↦ hloop (r γ) (hK := hM)
  refine ⟨fun γ ↦ WS ≫ Functor.whiskerLeft _ (Functor.whiskerLeft (model C) (pre (r γ))),
    fun _ ↦ rfl, fun γ ↦ (CircleValue.collapsed_head_tail_pre hφS.1 hφS.2.1 hφS.2.2 (r γ)).1,
    fun γ ↦ (CircleValue.collapsed_head_tail_pre hφS.1 hφS.2.1 hφS.2.2 (r γ)).2,
    adjF, A₀, v, hadjF, hA₀, fun γ {v₁ e} hv₁ hve ↦ ?_,
    fun γ κ l hκ ↦ ((hsel γ _ _).1 κ).trans (hiff γ κ l hκ),
    vS, P, hP, hVS, ⟨Q, R₀, w, u', c₂, hVf, hVg⟩, fun γ {f} x y ↦ (hsel γ _ _).2 x y⟩
  exact hv γ ((congrArg (fun t ↦ headValue t 0) (hhead (r γ))).symm ▸ hv₁) hve

end FusionFieldTheory
