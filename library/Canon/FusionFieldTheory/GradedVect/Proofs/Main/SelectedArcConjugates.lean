/-
The arrows of the closed arcs at the cap as conjugates.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcRowValue
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairReading
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedHx
import Canon.FusionFieldTheory.Proofs.LaxCoslice.CurveSquares

/-!
# The arrows at the cap as conjugates

For arrows of the closed arcs into the boundary at the empty line, the class at the square of the
cap is the value on the long part of the cut circle of the selected boundary. So where the pair
read at this circle is that of two lax triangles, which are carried to a cup and a cap, this class
is, after the bracket of the short edges, a cell over a conjugate, and the values on the halves
have conjugate halves wherever the cup and the cap factor.

## Main results

* `FusionFieldTheory.TwoDim.exists_arcConjugates`: **the arrows at the cap as conjugates.**
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge (pinned pinnedι mapPoint levelPoint levelMap vertexApp pinned_point_ext)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast directionSimplices)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Codiagonal (joinIndex joinRight lineIndex lineMap onLevels shiftLevels)
open FusionFieldTheory.CircleValue (curves headRestrict tailRestrict pointFrom rowBack emptyLine
  arcCurve edgeSquare edgeTriangle shiftedValue)
open FusionFieldTheory.Extension (IsRowValue cutsAt)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.BicatCoslice (IsStrong homMk)
open Canon (mapSpace)
open scoped Bicategory

universe w₂ v₂ u₂

noncomputable section

namespace FusionFieldTheory.TwoDim

set_option backward.isDefEq.respectTransparency false

/-- The two components of a map into a pair which is constant. -/
theorem app_of_comp_lift_eq_const {A B D : SSet.{0}} {τ : A ⟶ B} {f g : B ⟶ D} {a b : D _⦋0⦌}
    (h : τ ≫ lift f g = SSet.const ((a, b) : (MonoidalCategoryStruct.tensorObj D D) _⦋0⦌))
    (t : A _⦋0⦌) :
    f.app (op ⦋0⦌) (τ.app (op ⦋0⦌) t) = a ∧ g.app (op ⦋0⦌) (τ.app (op ⦋0⦌) t) = b := by
  constructor
  · have e' := h =≫ CartesianMonoidalCategory.fst _ _
    rw [Category.assoc, lift_fst, SSet.const_comp] at e'
    have e := (SSet.const t : Δ[0] ⟶ A) ≫= e'
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.comp_const] at e
    exact HigherCat.eq_of_const_eq e
  · have e' := h =≫ CartesianMonoidalCategory.snd _ _
    rw [Category.assoc, lift_snd, SSet.const_comp] at e'
    have e := (SSet.const t : Δ[0] ⟶ A) ≫= e'
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.comp_const] at e
    exact HigherCat.eq_of_const_eq e

/-- A pinned edge over the long side of a triangle with the pins of its outer vertices is the long
side. -/
theorem eq_edgeOf_long {Y : SimplicialObject (SimplicialObject SSet.{0})}
    {L : levelPoint (pinned Y) 2} {e : levelPoint (pinned Y) 1}
    (he : mapPoint (pinnedι Y) e =
      levelMap (SimplexCategory.δ (1 : Fin 3)) (mapPoint (pinnedι Y) L))
    (hv : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) e =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L) :
    e = edgeOf (pinned Y) L 0 2 := by
  refine Eq.trans ?_ (congrArg (levelMap · L) (by decide : SimplexCategory.δ (1 : Fin 3) = _))
  refine pinned_point_ext (he.trans ?_) fun i => (hv i).trans ?_
  · exact (congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) L)
      ((pinnedι Y).naturality (SimplexCategory.δ (1 : Fin 3)).op)).symm
  · refine Eq.trans ?_ (Bridge.IsPinned.levelMap_levelMap rfl L).symm
    exact congrArg (levelMap · L) (by fin_cases i <;> decide)

section Edge

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  (s : directionSimplices _⦋0⦌)

include hcut in
/-- The edge on the arc of the square of the cap is the long side of the top. -/
theorem arcEdge_topCut {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
      (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    (τ : (closedArcs : SSet.{0}) ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌)
    (hτ : τ ≫ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      closedArcs.ι ≫ (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0)))
    (hτc : τ ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋0⦌) =
      SSet.const (pinPoint (pointCell π 0 0), pinPoint (pointCell π 0 0))) :
    τ.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)) =
      edgeOf (pinned (diagramCells (model C))) L 0 2 := by
  let t := topCut.app (op ⦋0⦌) (cornerSquare s)
  refine eq_edgeOf_long ?_ fun i => ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌)) t).trans ?_
    refine Eq.trans ?_ (congrArg (levelMap (SimplexCategory.δ (1 : Fin 3)))
      (hL.trans (boundaryTop_eq_topArcs hcut s))).symm
    let θ := Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((SimplexCategory.δ (1 : Fin 3), 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌)))
    have key : ((strictHom u).app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌)
        (((forgetLast ⋙ curves).map θ).app (op ⦋0⦌) (topArcs s)) =
      ((model C).map θ).app (op ⦋0⦌)
        (((strictHom u).app (Local.Index.mk 1 (cellIndex 2 0))).app (op ⦋0⦌) (topArcs s)) :=
      (EdgePairs.app_app_of_comp_eq ((strictHom u).naturality θ) (topArcs s)).trans
        (EdgePairs.app_app_of_comp_eq rfl (topArcs s)).symm
    refine (congrArg (((strictHom u).app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌))
      (topArcs_long s)).trans ?_
    exact key
  · refine Eq.trans ?_ (hLp i).symm
    have h := app_of_comp_lift_eq_const hτc t
    fin_cases i
    exacts [h.1, h.2]

end Edge

variable {F : Local.Diagram 1} (q : curves ⟶ F) (ζ : (F.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌)
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  {φ : forgetLast ⋙ F ⟶ model C} (hφ : Functor.whiskerLeft forgetLast q ≫ φ = strictHom u)
  (s : directionSimplices _⦋0⦌)
  (hq : ∀ {T : SSet.{0}}
    (k : T ⟶ emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0))),
    k ≫ emptyCurves.ι.app _ ≫ curves.map (rowBack 1 0) ≫ q.app _ =
      SSet.const ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ))
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ model C}
  {z : (Functor.const _).obj (MonoidalCategoryStruct.tensorUnit SSet.{0}) ⟶
    onLevels Codiagonal.colLevels ⋙ model C}
  (hW : W ≫ headRestrict (model C) = pointFrom _ ≫ z)
  (hWt : W ≫ tailRestrict (model C) = Functor.whiskerRight joinRight F ≫ φ)
  {B : Type u₂} [Bicategory.{w₂, v₂} B]

include hcut hφ hq hW hWt in
/-- **The arrows at the cap as conjugates.** For arrows of the closed arcs as given by
`exists_arcArrows`, two lax triangles in the component of the pair read at the cut circle of the
selected boundary and squares from their images to two triangles with composite over `K`, every
class at the square of the cap is the bracket of the short edges followed by a cell over a
conjugate of `K`. -/
theorem exists_arcConjugates {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
      (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (ha : a.mark = pointCell π 0 0) {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2)
    {d : levelPoint (pinned (diagramCells (model C))) 1}
    {Φ : (closedArcs : SSet.{0}) ⟶ arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d}
    {G : MonoidalCategoryStruct.tensorObj Δ[1] (closedArcs : SSet.{0}) ⟶
      (diagramCells (model C) _⦋2⦌) _⦋0⦌}
    {H : MonoidalCategoryStruct.tensorObj Δ[1] (closedArcs : SSet.{0}) ⟶
      (pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌}
    (hτ : (Φ ≫ hoPullback.snd _ _) ≫
        ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      closedArcs.ι ≫ (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0)))
    (hτc : (Φ ≫ hoPullback.snd _ _) ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋0⦌) =
      SSet.const (pinPoint (pointCell π 0 0), pinPoint (pointCell π 0 0)))
    (hd : (((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ d =
      (shiftedValue W 1 0 0).app (op ⦋0⦌)
        ((F.map (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌)
          ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ)))
    (hQ : Φ ≫ hoPullback.fst _ _ ≫
        ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋1⦌) =
      edgeSquare W (arcCurve q))
    (hpath : Φ ≫ hoPullback.path _ _ = MonoidalClosed.curry (lift H (SSet.const d)))
    (hH : H ≫ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      G ≫ sideFace (model C) 1 1)
    (hG₀ : pathSpace.incl _ 0 ≫ G = edgeTriangle W (arcCurve q))
    (hG₁ : pathSpace.incl _ 1 ≫ G =
      edgeTriangle W (arcCurve q) ≫ sideFace (model C) 1 0 ≫ firstDegenerate (model C))
    (hGt : G ≫ sideFace (model C) 1 0 =
      snd _ _ ≫ edgeTriangle W (arcCurve q) ≫ sideFace (model C) 1 0)
    (hHv : H ≫ vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) =
      SSet.const (pinPoint (pointCell π 0 0)))
    {q₀ : levelPoint (pinned (diagramCells (model C))) 0}
    (hq₀ : SSet.π₀.mk q₀ = SSet.π₀.mk (pinPoint (pointCell π 0 0)))
    (hdv : ∀ i : Fin 2, (vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) i).app _ d =
      ![q₀, pinPoint (pointCell π 0 0)] i)
    (hQv : ∀ i : Fin 2, Φ ≫ hoPullback.fst _ _ ≫
        vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋1⦌) i =
      SSet.const (((pinned (diagramCells (model C)) _⦋0⦌).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ (![q₀, pinPoint (pointCell π 0 0)] i)))
    (Φ' : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel ⥤ᵖ B)
    (y : (LaxSpan.pairs (labelCells (model C) 1)) _⦋0⦌)
    (hy : SSet.π₀.mk ((EdgePairs.read W 1).app (op ⦋0⦌) (topCurve q s)) = SSet.π₀.mk y)
    {θ : Fin 2 → levelPoint (pinned (labelCells (model C) 1)) 2}
    {k : Fin 2 → ((pinned (labelCells (model C) 1) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hyt : ∀ j, (LaxSpan.half _ j ≫ LaxSpan.triangle _).app (op ⦋0⦌) y =
      mapPoint (pinnedι _) (θ j))
    (hys : ∀ j, (LaxSpan.half _ j ≫ LaxSpan.square _).app (op ⦋0⦌) y =
      imageAt (pinnedι _) (k j))
    {o' a₁ b₁ c₁ : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {G₀ : o' ⟶ a₁} {g₁ : a₁ ⟶ b₁} {G₁ : o' ⟶ b₁} {g₂ : b₁ ⟶ c₁} {G₂ : o' ⟶ c₁}
    (e₀₀ : edgeOf _ (θ 0) 0 1 = G₀.edge) (e₀₁ : edgeOf _ (θ 0) 1 2 = g₁.edge)
    (hs₀ : edgeSource (pinned (labelCells (model C) 1) _⦋1⦌) (k 0) = edgeOf _ (θ 0) 0 2)
    (ht₀ : edgeTarget (pinned (labelCells (model C) 1) _⦋1⦌) (k 0) = G₁.edge)
    (e₁₀ : edgeOf _ (θ 1) 0 1 = G₁.edge) (e₁₁ : edgeOf _ (θ 1) 1 2 = g₂.edge)
    (hs₁ : edgeSource (pinned (labelCells (model C) 1) _⦋1⦌) (k 1) = edgeOf _ (θ 1) 0 2)
    (ht₁ : edgeTarget (pinned (labelCells (model C) 1) _⦋1⦌) (k 1) = G₂.edge)
    {p p' : B} {P : Φ'.obj o' ⟶ p} {P₁ : Φ'.obj o' ⟶ p'} {c : p ⟶ p'} {c' : p' ⟶ p}
    {β : P ≫ c ⟶ P₁} {δ' : P₁ ≫ c' ⟶ P}
    {l₀ : (BicatCoslice.map Φ' rfl).obj ⟨a₁, G₀⟩ ⟶ ⟨p, P⟩} (hl₀ : IsStrong l₀)
    {l₁ : (BicatCoslice.map Φ' rfl).obj ⟨b₁, G₁⟩ ⟶ ⟨p', P₁⟩} (hl₁ : IsStrong l₁)
    {l₂ : (BicatCoslice.map Φ' rfl).obj ⟨c₁, G₂⟩ ⟶ ⟨p, P⟩} (hl₂ : IsStrong l₂)
    (hsq₁ : (BicatCoslice.map Φ' rfl).map (homMk (X := ⟨a₁, G₀⟩) (Y := ⟨b₁, G₁⟩) g₁
        (Extension.triangleValue (h := isMarked_label
            (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel)
          (ω := θ 0) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk e₀₀)) (eqToHom (congrArg HoPoint.mk e₀₁))
          (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 0) hs₀ ht₀))) ≫ l₁ =
      l₀ ≫ homMk (X := ⟨p, P⟩) (Y := ⟨p', P₁⟩) c β)
    (hsq₂ : (BicatCoslice.map Φ' rfl).map (homMk (X := ⟨b₁, G₁⟩) (Y := ⟨c₁, G₂⟩) g₂
        (Extension.triangleValue (h := isMarked_label
            (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel)
          (ω := θ 1) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk e₁₀)) (eqToHom (congrArg HoPoint.mk e₁₁))
          (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 1) hs₁ ht₁))) ≫ l₂ =
      l₁ ≫ homMk (X := ⟨p', P₁⟩) (Y := ⟨p, P⟩) c' δ')
    (K : c ≫ c' ⟶ 𝟙 p) (hK : P ◁ K ≫ (ρ_ P).hom = (α_ _ _ _).inv ≫ β ▷ c' ≫ δ') :
    ∃ (e₀ : Bicategory.Equivalence (Φ'.obj a) p) (e₁ : Bicategory.Equivalence (Φ'.obj b) p')
      (j₁ : Φ'.map f₁ ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j₂ : Φ'.map f₂ ≅ e₁.hom ≫ c' ≫ e₀.inv),
      (∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
          (edgeOf (pinned (diagramCells (model C))) L 0 2) d) _⦋0⦌,
        (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r =
            Φ.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)) →
        ∀ v : (⟨edgeOf (pinned (diagramCells (model C))) L 0 2⟩ : HoPoint
            ((isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
              oneLabel).isPinned.segal 1)) ⟶ ⟨d⟩,
          HoPoint.arrow v =
              ⟨edgeOf (pinned (diagramCells (model C))) L 0 2, d, SSet.π₀.mk r⟩ →
          ∃ (g' : a ⟶ a) (ψ : f₁ ≫ f₂ ⟶ g')
            (o : g'.point ⟶ (⟨d⟩ : HoPoint ((isMarked_label
              (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel).isPinned.segal 1)))
            (t : Φ'.map g' ≅ e₀.hom ≫ 𝟙 p ≫ e₀.inv),
            IsIso o ∧
            v = bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
                (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) ≫
              (show (f₁ ≫ f₂).point ⟶ g'.point from ψ) ≫ o ∧
            Φ'.map₂ ψ ≫ t.hom =
              (conjugateMapCompIso Φ' e₀ e₁ j₁ j₂).hom ≫ e₀.hom ◁ (K ▷ e₀.inv)) ∧
      ∀ {X : p ⟶ p'} (γ : P ≫ X ≅ P₁) {β₀ : c ⟶ X} {δ₀ : X ≫ c' ⟶ 𝟙 p},
        P ◁ β₀ ≫ γ.hom = β → P ◁ δ₀ ≫ (ρ_ P).hom = (α_ _ _ _).inv ≫ γ.hom ▷ c' ≫ δ' →
        ∀ {Ea : a ⟶ a} {E₁ : a ⟶ b} {Vf : Ea ≫ f₁ ⟶ E₁} {Vg : E₁ ≫ f₂ ⟶ Ea},
          IsRowValue W q₀ (cutsAt (SimplexCategory.δ (2 : Fin 3)) (topCurve q s)) Vf →
          IsRowValue W q₀ (cutsAt (SimplexCategory.δ (0 : Fin 3)) (topCurve q s)) Vg →
          BicatCoslice.HasConjugateHalves Φ' e₀ e₁ j₁ j₂ Vf Vg β₀ δ₀ := by
  obtain ⟨Fa, rfl, -, hqh, hqm, hrow⟩ := CircleValue.exists_arcRowValue q ζ (a := a) hC hq hW hWt
    hφ ha hτ hτc hd hQ hpath hH hG₀ hG₁ hGt hHv hq₀ hdv hQv
  obtain ⟨l, hl, Vl, hVl, hclass⟩ := hrow (topCut.app (op ⦋0⦌) (cornerSquare s))
  have hlL : l.edge = edgeOf (pinned (diagramCells (model C))) L 0 2 :=
    hl.trans (arcEdge_topCut hcut s hL hLp _ hτ hτc)
  obtain ⟨F₁, Vf, Vg, Q, Q₁, β', γ', k₀, k₁, k₂, hVf, hVg, hk₀, hk₁, hk₂, hsf, hsg, hK',
      hfac⟩ :=
    Extension.exists_curveSquares Φ' (Local.isInjectivelyFibrant_model
        (Local.isTarget_of_isSymmetricMonoidalComplete hC))
      (Extension.isStrictBoundary_of_eq φ W z hW hWt 1)
      (hL.trans (curveCells_topCurve q hcut hφ s).symm) h₁.symm h₂.symm hlL.symm hqh hqm
      (arcCurve_topCut q s ▸ hVl) y hy hyt hys e₀₀ e₀₁ hs₀ ht₀ e₁₀ e₁₁ hs₁ ht₁ hl₀ hl₁ hl₂
      hsq₁ hsq₂ K hK
  obtain ⟨e₀, e₁, j₁, j₂, hv, hhalf⟩ :=
    exists_selectedClass q hcut hφ s hC hW hWt hL Φ' h₁ h₂ hlL hqh rfl hVl
      (x := Φ.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
      (hl.symm.trans hlL) hclass hVf hVg β' γ' hk₀ hk₂ hk₁ hsf hsg K hK'
  refine ⟨e₀, e₁, j₁, j₂, hv, ?_⟩
  intro X γ β₀ δ₀ hβ hδ Ea E₁ Uf Ug hUf hUg
  obtain rfl : Ea = Fa := hUf.isBoundary.1.eq hVf.isBoundary.1
  obtain rfl : E₁ = F₁ := hUf.isBoundary.2.eq hVf.isBoundary.2
  obtain rfl := hUf.unique hVf
  obtain rfl := hUg.unique hVg
  obtain ⟨γ₁, hβ', hδ'⟩ := hfac γ hβ hδ
  exact hhalf γ₁ hβ' hδ'

end FusionFieldTheory.TwoDim
