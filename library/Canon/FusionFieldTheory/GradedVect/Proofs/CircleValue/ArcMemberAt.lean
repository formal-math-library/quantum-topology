/-
The member of a family of lifts at one parameter and the arrows of its closed arcs.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerReduction
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcArrows
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.EmptyCollapse
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FamilyBoundary
import Canon.FusionFieldTheory.Proofs.Powers.FamilyTheory

/-!
# The member of a family at a parameter

A map out of the product with parameters, read in the power by all of them and evaluated at one
parameter, is its restriction to that parameter. So the cells of a family of lifts on collapsed
curves give at each parameter cells for that lift, joined to its values keeping the first column,
and with them the arrows of the closed arcs into one pinned row.

## Main definitions

* `FusionFieldTheory.CircleValue.familyPoint`: the inclusion at a parameter.
* `FusionFieldTheory.CircleValue.powerAt`: evaluation of a power at a parameter.

## Main results

* `FusionFieldTheory.CircleValue.exists_arcMemberAt`: **the member and its arrows at a
  parameter.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Canon.Bordism
open HigherCat hiding cellIndex pinned decalage mapSpace
open HigherCat.Bridge (pinned pinnedι)
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (model)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (decalage joinIndex joinRight lineIndex lineMap onLevels
  shiftLevels colLevels)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open FusionFieldTheory.Extension (familyHom)

noncomputable section

namespace FusionFieldTheory.CircleValue

set_option backward.isDefEq.respectTransparency false

section Point

variable {J : Type} [SmallCategory J] {S : SSet.{0}} (s : S _⦋0⦌)

/-- The inclusion of a diagram into its product with parameters at one parameter. -/
def familyPoint (F : J ⥤ SSet.{0}) : F ⟶ F ⋙ tensorRight S where
  app d := lift (𝟙 (F.obj d)) (SSet.const s)
  naturality d d' a := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- Evaluation of a power at one parameter. -/
def powerAt (Y : J ⥤ SSet.{0}) : Y ⋙ ihom S ⟶ Y where
  app d := lift (SSet.const s) (𝟙 ((ihom S).obj (Y.obj d))) ≫ (ihom.ev S).app (Y.obj d)
  naturality d d' a := by
    change (ihom S).map (Y.map a) ≫ lift _ _ ≫ _ = (lift _ _ ≫ _) ≫ Y.map a
    rw [Category.assoc, show (ihom.ev S).app (Y.obj d) ≫ Y.map a =
        S ◁ (ihom S).map (Y.map a) ≫ (ihom.ev S).app (Y.obj d') from
      ((ihom.ev S).naturality (Y.map a)).symm, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (by simp)

variable {F Y Y' : J ⥤ SSet.{0}}

/-- A family read in the power and evaluated at a parameter is its restriction there. -/
theorem familyHom_powerAt (Φ : F ⋙ tensorRight S ⟶ Y) :
    familyHom Φ (𝟙 S) ≫ powerAt s Y = familyPoint s F ≫ Φ := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change curry ((β_ S (F.obj d)).hom ≫ F.obj d ◁ 𝟙 S ≫ Φ.app d) ≫ lift _ (𝟙 _) ≫
    (ihom.ev S).app (Y.obj d) = lift (𝟙 (F.obj d)) (SSet.const s) ≫ Φ.app d
  rw [← Category.assoc, show curry ((β_ S (F.obj d)).hom ≫ F.obj d ◁ 𝟙 S ≫ Φ.app d) ≫
      lift (SSet.const s) (𝟙 ((ihom S).obj (Y.obj d))) =
    lift (SSet.const s) (𝟙 (F.obj d)) ≫
      S ◁ curry ((β_ S (F.obj d)).hom ≫ F.obj d ◁ 𝟙 S ≫ Φ.app d) from by simp,
    Category.assoc, ← uncurry_eq, uncurry_curry, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, ← Category.assoc]
  exact congrArg (· ≫ Φ.app d) (by simp)

/-- Constants of a power are sections of its evaluations. -/
theorem constPower_powerAt : constPower Y S ≫ powerAt s Y = 𝟙 Y := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change curry (snd S (Y.obj d)) ≫ lift _ (𝟙 _) ≫ (ihom.ev S).app (Y.obj d) = 𝟙 (Y.obj d)
  rw [← Category.assoc, show curry (snd S (Y.obj d)) ≫
      lift (SSet.const s) (𝟙 ((ihom S).obj (Y.obj d))) =
    lift (SSet.const s) (𝟙 (Y.obj d)) ≫ S ◁ curry (snd S (Y.obj d)) from by simp,
    Category.assoc, ← uncurry_eq, uncurry_curry]
  simp

/-- **The strict value of a family at a parameter** is that of its member there. -/
theorem strictHom_familyTheory_point {G : J ⥤ SSet.{0}} (φ : S ⟶ coherentNat F G) :
    familyPoint s F ≫ strictHom (familyTheory φ) = strictHom (φ.app (op ⦋0⦌) s) := by
  let pt : (Δ[0] : SSet.{0}) _⦋0⦌ := pointVertex
  rw [show familyPoint s F = familyPoint pt F ≫
      Functor.whiskerLeft F ((tensoringRight SSet.{0}).map (SSet.const s : Δ[0] ⟶ S)) from
    NatTrans.ext (funext fun d ↦ by
      change lift _ _ = lift _ _ ≫ F.obj d ◁ _
      simp),
    Category.assoc, ← strictHom_familyTheory_comp, SSet.const_comp,
    strictHom_familyTheory_const, ← Category.assoc,
    show familyPoint pt F ≫ Canon.mapSpace.proj F (Δ[0] : SSet.{0}) = 𝟙 F from
      NatTrans.ext (funext fun d ↦ lift_fst _ _), Category.id_comp]

end Point

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {π : pointDiagram ⟶ model C}
  (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)

include hu in
/-- **The member of a family at a parameter and its arrows.** The values of a family of lifts
are joined to cells on collapsed curves in the power by the parameters. At every parameter `s`
these give, for the member `φ s`, cells joined to its values keeping the first column and arrows
of the closed arcs, with the collapsed cells the evaluations at `s` of those of the family. -/
theorem exists_arcMemberAt (hC : IsSymmetricMonoidalComplete C)
    {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌} {S : SSet.{0}}
    (φ : S ⟶ coherentNat curves (Functor.uncurry.obj (Codiagonal.obj (decalage C))))
    {e : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C)}
    {g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C}
    {W : joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ model C}
    {H : (joinCurves ⋙ tensorRight S) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      onLevels shiftLevels ⋙ model C}
    (hH₀ : ∀ d, SSet.ι₀ ≫ H.app d = (Functor.whiskerLeft joinIndex
      (strictHom (familyTheory (F := curves) φ)) ≫ e ≫ g).app d)
    (hH₁ : ∀ d, SSet.ι₁ ≫ H.app d = W.app d)
    (hHh : H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    {φS : forgetLast ⋙ collapsedCurves ⟶ model C ⋙ ihom S}
    {WS : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ (model C ⋙ ihom S)}
    {HS : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      onLevels shiftLevels ⋙ (model C ⋙ ihom S)}
    (hφS : Functor.whiskerLeft forgetLast collapse ≫ φS = strictHom u ≫ constPower (model C) S ∧
      WS ≫ headRestrict (model C ⋙ ihom S) =
        pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) S ∧
      WS ≫ tailRestrict (model C ⋙ ihom S) =
        Functor.whiskerRight joinRight collapsedCurves ≫ φS)
    (hHS₀ : cylinderStart joinCurves ≫ HS = familyHom W (𝟙 S))
    (hHS₁ : cylinderStop joinCurves ≫ HS = Functor.whiskerLeft joinIndex collapse ≫ WS)
    (hHSh : HS ≫ headRestrict (model C ⋙ ihom S) =
      pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) S)
    (s : S _⦋0⦌) :
    let v := φ.app (op ⦋0⦌) s
    let W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ model C :=
      WS ≫ Functor.whiskerLeft (onLevels shiftLevels) (powerAt s (model C))
    ∃ (φ₀ : forgetLast ⋙ collapsedCurves ⟶ model C)
      (K₁ K₂ : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C)
      (ζ : (collapsedCurves.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌)
      (d : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌)
      (Φ : (closedArcs : SSet.{0}) ⟶ arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d)
      (γ : Δ[1] ⟶ (diagramCells (model C) _⦋1⦌) _⦋0⦌)
      (G : Δ[1] ⊗ (closedArcs : SSet.{0}) ⟶ (diagramCells (model C) _⦋2⦌) _⦋0⦌)
      (H : Δ[1] ⊗ (closedArcs : SSet.{0}) ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌),
      (cylinderStart joinCurves ≫ K₁ = Functor.whiskerLeft joinIndex (strictHom v) ≫ e ≫ g ∧
        K₁ ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        cylinderStop joinCurves ≫ K₁ = cylinderStart joinCurves ≫ K₂ ∧
        K₂ ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        cylinderStop joinCurves ≫ K₂ = Functor.whiskerLeft joinIndex collapse ≫ W₀) ∧
      (Functor.whiskerLeft forgetLast collapse ≫ φ₀ = strictHom u ∧
        W₀ ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        W₀ ≫ tailRestrict (model C) = Functor.whiskerRight joinRight collapsedCurves ≫ φ₀ ∧
        ∀ {T : SSet.{0}} (k : T ⟶ emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0))),
          k ≫ emptyCurves.ι.app _ ≫ curves.map (rowBack 1 0) ≫ collapse.app _ =
            SSet.const ((collapsedCurves.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ)) ∧
      (Φ ≫ hoPullback.snd _ _) ≫ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
        closedArcs.ι ≫ (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0)) ∧
      (Φ ≫ hoPullback.snd _ _) ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋0⦌) =
        SSet.const (pinPoint (pointCell π 0 0), pinPoint (pointCell π 0 0)) ∧
      (((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ d =
        (shiftedValue W₀ 1 0 0).app (op ⦋0⦌)
          ((collapsedCurves.map (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌)
            ((collapsedCurves.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ)) ∧
      Φ ≫ hoPullback.fst _ _ ≫
          ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋1⦌) =
        edgeSquare W₀ (arcCurve collapse) ∧
      Φ ≫ hoPullback.path _ _ = MonoidalClosed.curry (lift H (SSet.const d)) ∧
      H ≫ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
        G ≫ sideFace (model C) 1 1 ∧
      pathSpace.incl _ 0 ≫ G = edgeTriangle W₀ (arcCurve collapse) ∧
      pathSpace.incl _ 1 ≫ G =
        edgeTriangle W₀ (arcCurve collapse) ≫ sideFace (model C) 1 0 ≫
          firstDegenerate (model C) ∧
      G ≫ sideFace (model C) 1 2 = fst _ _ ≫ γ ∧
      G ≫ sideFace (model C) 1 0 =
        snd _ _ ≫ edgeTriangle W₀ (arcCurve collapse) ≫ sideFace (model C) 1 0 ∧
      H ≫ Bridge.vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) =
        SSet.const (pinPoint (pointCell π 0 0)) ∧
      ∃ q : ((pinned (diagramCells (model C)) _⦋0⦌) _⦋0⦌) _⦋0⦌,
        SSet.π₀.mk q = SSet.π₀.mk (pinPoint (pointCell π 0 0)) ∧
        (∀ i : Fin 2,
          (Bridge.vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) i).app _ d =
            ![q, pinPoint (pointCell π 0 0)] i) ∧
        ∀ i : Fin 2, Φ ≫ hoPullback.fst _ _ ≫
            Bridge.vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋1⦌) i =
          SSet.const (((pinned (diagramCells (model C)) _⦋0⦌).map
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ (![q, pinPoint (pointCell π 0 0)] i)) := by
  intro v W₀
  have hhead : ∀ {X : Local.Diagram 2} (K : X ⟶ onLevels shiftLevels ⋙ (model C ⋙ ihom S)),
      (K ≫ Functor.whiskerLeft (onLevels shiftLevels) (powerAt s (model C))) ≫
          headRestrict (model C) =
        (K ≫ headRestrict (model C ⋙ ihom S)) ≫
          Functor.whiskerLeft (onLevels colLevels) (powerAt s (model C)) := fun K ↦ by
    rw [Category.assoc, Category.assoc]
    exact congrArg (K ≫ ·) (NatTrans.ext (funext fun d ↦ ((powerAt s (model C)).naturality _).symm))
  have hz : (unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) S) ≫
      Functor.whiskerLeft (onLevels colLevels) (powerAt s (model C)) = unitVertices C p := by
    rw [Category.assoc]
    exact (congrArg (unitVertices C p ≫ ·)
      (constPower_powerAt s (Y := onLevels colLevels ⋙ model C))).trans (Category.comp_id _)
  let φ₀ : forgetLast ⋙ collapsedCurves ⟶ model C := φS ≫ powerAt s (model C)
  have hφ₀ : Functor.whiskerLeft forgetLast collapse ≫ φ₀ = strictHom u := by
    rw [← Category.assoc, hφS.1, Category.assoc]
    exact (congrArg (strictHom u ≫ ·) (constPower_powerAt s)).trans (Category.comp_id _)
  have hW₀ : W₀ ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p := by
    rw [hhead, hφS.2.1, Category.assoc, hz]
  have hW₀t : W₀ ≫ tailRestrict (model C) =
      Functor.whiskerRight joinRight collapsedCurves ≫ φ₀ := by
    have h : Functor.whiskerLeft (onLevels shiftLevels) (powerAt s (model C)) ≫
          tailRestrict (model C) = tailRestrict (model C ⋙ ihom S) ≫ powerAt s (model C) :=
      NatTrans.ext (funext fun d ↦ ((powerAt s (model C)).naturality _).symm)
    rw [Category.assoc, h, ← Category.assoc, hφS.2.2, Category.assoc]
  let P := Functor.whiskerRight (familyPoint s joinCurves) (tensorRight (Δ[1] : SSet.{0}))
  have hK₂₀ : cylinderStart joinCurves ≫
      (HS ≫ Functor.whiskerLeft (onLevels shiftLevels) (powerAt s (model C))) =
        familyPoint s joinCurves ≫ W := by
    rw [← Category.assoc, hHS₀]
    exact familyHom_powerAt s W
  have hK₁₀ : cylinderStart joinCurves ≫ P ≫ H =
      Functor.whiskerLeft joinIndex (strictHom v) ≫ e ≫ g := by
    refine NatTrans.ext (funext fun d ↦ ?_)
    change SSet.ι₀ ≫ (familyPoint s joinCurves).app d ▷ Δ[1] ≫ H.app d = _
    rw [SSet.ι₀_comp_assoc, hH₀, ← NatTrans.comp_app,
      ← congrArg (Functor.whiskerLeft joinIndex) (strictHom_familyTheory_point s φ)]
    rfl
  have hK₁₁ : cylinderStop joinCurves ≫ P ≫ H = familyPoint s joinCurves ≫ W := by
    refine NatTrans.ext (funext fun d ↦ ?_)
    change SSet.ι₁ ≫ (familyPoint s joinCurves).app d ▷ Δ[1] ≫ H.app d = _
    rw [SSet.ι₁_comp_assoc, hH₁]
    rfl
  obtain ⟨d, Φ, γ, G, H', h⟩ := exists_arcArrows collapse _
    (fun {T} k ↦ emptyLine_of_constant collapse (pushout.inr _ _) pushout.condition k)
    hu hC W₀ hW₀ hW₀t hφ₀
  exact ⟨φ₀, P ≫ H, HS ≫ Functor.whiskerLeft (onLevels shiftLevels) (powerAt s (model C)), _, d,
    Φ, γ, G, H',
    ⟨hK₁₀, by rw [Category.assoc, hHh, ← Category.assoc, pointFrom_unique (_ ≫ _)],
      hK₁₁.trans hK₂₀.symm, by rw [hhead, hHSh, Category.assoc, hz],
      by rw [← Category.assoc, hHS₁, Category.assoc]⟩,
    ⟨hφ₀, hW₀, hW₀t,
      fun k ↦ emptyLine_of_constant collapse (pushout.inr _ _) pushout.condition k⟩, h⟩

end FusionFieldTheory.CircleValue
