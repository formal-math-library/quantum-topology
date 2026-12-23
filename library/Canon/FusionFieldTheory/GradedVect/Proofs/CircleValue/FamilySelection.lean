/-
Selection at the value of a family on the cut circle of the selected boundary, loop by loop.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ConstantCounits
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.FamilyHalves

/-!
# Selection at the halves of a family

The boundary of a family over parameters at the ends of the cut circle of the selected boundary is
invertible, so moved by its inverse the values on the two halves are cells `u` and `u'` at the
first short edge, `u'` the transpose of a cell `c₂` out of the second one. Along every map of
parameters the value of the restricted family on the arc of the cap is then the boundary beside the
restriction of one cell `v`, and two different arrows from a constant cell closed by a counit to it
are two different arrows from its endomorphism to the restriction of `u ≫ u'`.

## Main results

* `FusionFieldTheory.CircleValue.exists_familySelection`: **the selection along parameters.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed Limits Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast directionSimplices)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.Extension
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  (s : directionSimplices _⦋0⦌) {S : SSet.{0}}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom S))}
  {W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ (model C ⋙ ihom S)}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ (model C ⋙ ihom S).obj
      (Local.Index.mk 1 (cellIndex 0 0))}
  (hW : IsStrictBoundary (strictHom u ≫ constPower (model C) S)
    (Functor.whiskerLeft joinIndex collapse ≫ W₀) 1 h₀)
  {u₀ : levelPoint (pinned (diagramCells (model C ⋙ ihom S))) 0}
  (hu₀ : imageAt (pinnedι _) u₀ = headValue h₀ 0)
  {e : LabelBicat hM (1 : ℕ)}
  (hue : markOf (pinnedMark (diagramCells (model C ⋙ ihom S))) u₀ = e.mark)

set_option maxHeartbeats 800000 in
include hcut hW hu₀ hue in
/-- **The selection along parameters.** At the halves of a family some cells `u`, `u'` and `v`
give along every map of parameters the value of the restricted family on the arc of the cap, and
two different arrows to it from constant cells closed by a counit are two different arrows to
the restriction of `u ≫ u'`. -/
theorem exists_familySelection {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
      (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {f₁ : a ⟶ b} {f₂ : b ⟶ a} (adj : f₂ ⊣ f₁) {l : a ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2)
    (hl : l.edge = edgeOf (pinned (diagramCells (model C))) L 0 2) :
    let Φ := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hM
      (Functor.curry.map (constPower (model C) S)) oneLabel
    ∃ (P : e ⟶ Φ.obj a) (Q : e ⟶ Φ.obj b) (_ : IsInvertible P) (R : Φ.obj a ⟶ Φ.obj b)
      (w : P ≫ R ≅ Q) (u : Φ.map f₁ ⟶ R) (c₂ : R ≫ Φ.map f₂ ⟶ 𝟙 (Φ.obj a))
      (u' : R ⟶ Φ.map f₁) (v : Φ.map l ⟶ 𝟙 (Φ.obj a)),
      u' = (Φ.mapAdjunction adj).homEquiv₂ c₂ ≫ (λ_ (Φ.map f₁)).hom ∧
      IsRowValue W₀ u₀ (cutsAt (SimplexCategory.δ (2 : Fin 3)) (topCurve collapse s))
        (Bicategory.whiskerLeft (c := Φ.obj b) P u ≫ w.hom) ∧
      IsRowValue W₀ u₀ (cutsAt (SimplexCategory.δ (0 : Fin 3)) (topCurve collapse s))
        (w.inv ▷ Φ.map f₂ ≫ (α_ P R (Φ.map f₂)).hom ≫
          Bicategory.whiskerLeft (c := Φ.obj a) P c₂ ≫ (ρ_ P).hom) ∧
      IsRowValue W₀ u₀ ((arcCurve collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
        (Bicategory.whiskerLeft (c := Φ.obj a) P v ≫ (ρ_ P).hom) ∧
      ∀ {K : SSet.{0}} (r : K ⟶ S)
        {hK : IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom K))},
        let T := Functor.curry.map (Functor.whiskerLeft (model C) (pre r))
        let Tm := targetMap hM hK T oneLabel
        IsRowValue (W₀ ≫ Functor.whiskerLeft _ (Functor.whiskerLeft (model C) (pre r)))
            (targetPin (Functor.whiskerLeft (model C) (pre r)) (m := 1) u₀)
            ((arcCurve collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
            (Bicategory.whiskerLeft (c := Tm.obj (Φ.obj a)) (Tm.map P)
                (Tm.map₂ v ≫ (Tm.mapId (Φ.obj a)).hom) ≫ (ρ_ (Tm.map P)).hom) ∧
          ∀ {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
            {i : Functor.curry.obj (model C ⋙ ihom K) ⟶ AR}
            {s t : AR ⟶ Functor.curry.obj (model C ⋙ ihom K)} (hs : i ≫ s = 𝟙 _)
            (ht : i ≫ t = 𝟙 _) (k : f₁ ⟶ f₁),
            HasTwoCells hA hs ht (Tm.map₂ (Φ.map₂
                ((isoOfCell (rowComp h₁.symm h₂.symm hl.symm)).hom ≫ k ▷ f₂ ≫ adj.counit) ≫
                  (Φ.mapId a).hom)) (Tm.map₂ v) ↔
              HasTwoCells hA hs ht (Tm.map₂ (Φ.map₂ k)) (Tm.map₂ (u ≫ u')) := by
  intro Φ
  obtain ⟨P, Q, hP, hf, hg, hh, Vf, Vg, Vl, hVf, hVg, hVl, hVeq, hres⟩ :=
    exists_familyHalves hC hcut s hW hu₀ hue hL hLp h₁ h₂ hl
  obtain ⟨R, w, u, c₂, u', v, hu, ⟨hε, hu'⟩, hv, hiff⟩ := exists_constantHalves
    (Functor.curry.map (constPower (model C) S)) adj h₁.symm h₂.symm hl.symm hP hf hg hh Vf Vg
  have e : P ◁ v ≫ (ρ_ P).hom = Vl := hv.trans hVeq.symm
  refine ⟨P, Q, hP, R, w, u, c₂, u', v, hu', Eq.mp (congrArg (IsRowValue _ _ _) hu.symm) hVf,
    Eq.mp (congrArg (IsRowValue _ _ _) hε.symm) hVg, Eq.mp (congrArg (IsRowValue _ _ _) e.symm)
        hVl, ?_⟩
  intro K r hK T Tm
  refine ⟨?_, fun hs ht k ↦ hiff hs ht T rfl rfl k⟩
  refine Eq.mp (congrArg (IsRowValue _ _ _) ?_) (hres r)
  rw [← e]
  exact targetHom_map_whiskerLeft_rightUnitor T rfl rfl P v

end FusionFieldTheory.CircleValue
