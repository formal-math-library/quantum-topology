/-
The lowered edge of the family of lifts at a member.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CubePoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredBoxes
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedSquares
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcMemberAt
import Canon.FusionFieldTheory.Proofs.Extension.BoundaryTransport

/-!
# The lowered edge of the lifts with exact boxes

At a member the values of the family of lifts at a curve cut in two, lowered to the middle time,
end at an edge which is the long side of a triangle over the second short row. Pushed along a map
of the model, the exact cube over a square from an idle edge to the long row is the data of two
edges of the undercategory: at one end the boxes of the lifts, at the other an idle edge followed
by the square with the given value.

## Main results

* `FusionFieldTheory.LiftFamily.boxValue_member`: the boxes at a member are those of the lifts.
* `FusionFieldTheory.LiftFamily.exists_loweredCubeCells`: **the data of the two edges.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat hiding cellIndex pinned decalage pairIndex
open HigherCat.Bridge
open HigherBord CobordismLow
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model Index vertexIndex)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels shiftHead joinIndex lineIndex
  lifts proj pointIndex pairIndex pairHom readCell)
open FusionFieldTheory.CircleValue (curves joinCurves exactShift exactPoint shiftedCell cellMap
  unitVertices headCell powerAt constPower_powerAt)
open FusionFieldTheory.Extension
open SimplexCategory (σ δ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.LiftFamily

variable {C B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)
  (ρ : model C ⟶ Functor.uncurry.obj B)

/-- The family moved to collapsed curves, at a member. -/
abbrev memberCells (t : (lifts (proj C) (rowsBase u)) _⦋0⦌) :
    joinIndex ⋙ CircleValue.collapsedCurves ⟶ onLevels shiftLevels ⋙ model C :=
  LF.collapsed ≫ Functor.whiskerLeft (onLevels shiftLevels) (powerAt t (model C))

/-- **The boxes at a member are those of the lifts**, pushed. -/
theorem boxValue_member (t : (lifts (proj C) (rowsBase u)) _⦋0⦌) (a b : ℕ)
    (y : (curves.obj (lineIndex 1 (Codiagonal.join ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    SSet.const ((ρ.app _).app (op ⦋0⦌) ((boxValue (LF.memberCells t) 1 a b).app (op ⦋0⦌)
      ((CircleValue.collapse.app _).app (op ⦋0⦌) y))) =
        LF.pushedBox (SSet.const t : Δ[0] ⟶ _) ρ a b y := by
  let v := (boxValue LF.collapsed 1 a b).app (op ⦋0⦌)
    ((CircleValue.collapse.app _).app (op ⦋0⦌) y)
  have h : SSet.const t ≫ powerFamilyAt v ≫ ρ.app _ =
      LF.pushedBox (SSet.const t : Δ[0] ⟶ _) ρ a b y := by
    refine ((powerFamilyAt_pushPower (SSet.const t : Δ[0] ⟶ _) ρ v).symm.trans ?_)
    refine Eq.trans (congrArg powerFamilyAt ?_) (LF.powerFamilyAt_boxValue _ ρ a b y)
    exact (congrArg (fun f => f.app (op ⦋0⦌) ((CircleValue.collapse.app _).app (op ⦋0⦌) y))
      (boxValue_whiskerLeft (pushPower (SSet.const t : Δ[0] ⟶ _) ρ) LF.collapsed 1 a b)).symm
  have h' : (SSet.const v : Δ[0] ⟶ _) ≫ (powerAt t (model C)).app _ =
      SSet.const t ≫ powerFamilyAt v := by
    change _ ≫ lift (SSet.const t) (𝟙 _) ≫ _ = _ ≫ lift (𝟙 _) (SSet.const v) ≫ _
    rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, SSet.comp_const,
      Category.comp_id, Category.comp_id, SSet.comp_const]
  rw [← h, ← Category.assoc, ← h', boxValue_whiskerLeft, SSet.const_comp, SSet.const_comp]
  rfl

/-- A pushed cell under a pair of operators is the pushed image. -/
theorem pushCell_map {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌)
    {z : ((labelCells (model C) (1 : ℕ) _⦋a⦌) _⦋b⦌) _⦋0⦌}
    {z' : ((labelCells (model C) (1 : ℕ) _⦋a'⦌) _⦋b'⦌) _⦋0⦌} (h : rowAt θ' (faceAt θ z) = z') :
    (SSet.const ((ρ.app _).app (op ⦋0⦌) z) : Δ[0] ⟶ _) ≫
        (Functor.uncurry.obj B).map (cellMap 1 θ θ') =
      SSet.const ((ρ.app _).app (op ⦋0⦌) z') := by
  subst h
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  refine ((congrArg (fun f => f.app (op ⦋0⦌) z) (ρ.naturality (cellMap 1 θ θ'))).symm.trans ?_)
  exact congrArg ((ρ.app _).app (op ⦋0⦌))
    (congrArg (fun f => f.app (op ⦋0⦌) z) (RowMembers.labelCells_map θ θ').symm)

/-- The family at a member is strict over the collapsed theory there. -/
theorem isStrictBoundary_memberCells (t : (lifts (proj C) (rowsBase u)) _⦋0⦌) :
    IsStrictBoundary (LF.collapsedTheory ≫ powerAt t (model C)) (LF.memberCells t) 1
      ((unitVertices C p).app (Index.mk 1 (cellIndex 0 0)) ≫ (model C).map (headCell 1 0 0)) := by
  let S := lifts (proj C) (rowsBase u)
  let P := powerAt t (model C)
  have hhead : ((unitVertices C p ≫
        CobordismLow.DimensionOne.constPower (onLevels colLevels ⋙ model C) S).app
      (Index.mk 1 (cellIndex 0 0)) ≫ (model C ⋙ ihom S).map (headCell 1 0 0)) ≫ P.app _ =
      (unitVertices C p).app (Index.mk 1 (cellIndex 0 0)) ≫ (model C).map (headCell 1 0 0) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (P.naturality _)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))))
    exact NatTrans.congr_app (constPower_powerAt (Y := model C) t)
      ((onLevels colLevels).obj (Index.mk 1 (cellIndex 0 0)))
  exact hhead ▸ (isStrictBoundary_of_eq LF.collapsedTheory LF.collapsed
      (unitVertices C p ≫ CobordismLow.DimensionOne.constPower (onLevels colLevels ⋙ model C) S)
      LF.collapsed_head LF.collapsed_tail 1).map_target P

/-- The collapsed theory at a member, on curves, is the theory of curves. -/
theorem collapse_collapsedTheory (t : (lifts (proj C) (rowsBase u)) _⦋0⦌) :
    Functor.whiskerLeft forgetLast CircleValue.collapse ≫
        LF.collapsedTheory ≫ powerAt t (model C) = strictHom u := by
    rw [← Category.assoc, LF.collapsedTheory_collapse, Category.assoc, constPower_powerAt,
      Category.comp_id]

/-- **The data of the two edges.** At a member, over a square from an idle edge to the long row of
a curve cut in two: the lowered edge with the comparison through which the values on the second
short row go, and the data of two edges which end at the boxes of the lifts at the curve and start
idle followed by a square with the given value. -/
theorem exists_loweredCubeCells (hC : IsSymmetricMonoidalComplete C)
    (t : (lifts (proj C) (rowsBase u)) _⦋0⦌)
    {q : levelPoint (pinned (labelCells (model C) (1 : ℕ))) 0}
    (hq : imageAt (pinnedι _) q = headValue
      ((unitVertices C p).app (Index.mk 1 (cellIndex 0 0)) ≫ (model C).map (headCell 1 0 0)) 0)
    (κ : (curves.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌)
    {L : levelPoint (pinned (labelCells (model C) (1 : ℕ))) 2}
    (hL : mapPoint (pinnedι _) L = (curveCells (strictHom u) 1 2 0).app (op ⦋0⦌) κ)
    {e a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) ((1 : ℕ) : SegalGamma)}
    {f : a ⟶ b} {g : b ⟶ a} {bottom long : a ⟶ a}
    (hf : edgeOf _ L 0 1 = f.edge) (hg : edgeOf _ L 1 2 = g.edge)
    (hl : edgeOf _ L 0 2 = long.edge) {F₀ : e ⟶ a} {F₁ : e ⟶ b} {Vf : F₀ ≫ f ⟶ F₁}
    (hVf : IsRowValue (LF.memberCells t) q
      (cutsAt (δ (2 : Fin 3)) ((CircleValue.collapse.app _).app (op ⦋0⦌) κ)) Vf)
    {x₀ : levelPoint (pinned (labelCells (model C) (1 : ℕ))) 0}
    (hbottom : bottom.edge = levelMap (σ (0 : Fin 1)) x₀)
    (square : ((pinned (labelCells (model C) (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hsquare : ∀ i : Fin 2, columnAt i square = degenerateColumn 1 x₀) (cell : bottom ⟶ long)
    (hcell : cellArrowOf (Local.isSymmetricMonoidalComplete_curry_model hC) cell =
      HoArrow.ofEdge square) :
    ∃ (E : e ⟶ a) (T : F₁ ≫ g ≅ E) (k₀ : ((pinned (labelCells (model C) (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (hs : edgeSource (pinned (labelCells (model C) (1 : ℕ)) _⦋1⦌) k₀ = F₀.edge)
      (ht : edgeTarget (pinned (labelCells (model C) (1 : ℕ)) _⦋1⦌) k₀ = E.edge)
      (Θ : ((labelCells (model C) (1 : ℕ) _⦋2⦌) _⦋1⦌) _⦋0⦌)
      (τ : ((labelCells (model C) (1 : ℕ) _⦋1⦌) _⦋2⦌) _⦋0⦌)
      (c : Codiagonal.CubeCells B 1 Δ[0]),
      (∀ i, columnAt i k₀ = degenerateColumn 1 (![q, x₀] i)) ∧
      (HoPoint.edgeHom (p := F₀.point) (q := E.point) k₀ hs ht : F₀ ⟶ E) =
        (Bicategory.rightUnitor F₀).inv ≫ Bicategory.whiskerLeft F₀ (g := 𝟙 a) (h := f ≫ g)
          ((idleIso bottom hbottom).inv ≫ cell ≫ (isoOfCell (rowComp hf hg hl)).hom) ≫
            (α_ F₀ f g).inv ≫ Vf ▷ g ≫ T.hom ∧
      (∀ {F₂ : e ⟶ a} {Vg : F₁ ≫ g ⟶ F₂}, IsRowValue (LF.memberCells t) q
          (cutsAt (δ (0 : Fin 3)) ((CircleValue.collapse.app _).app (op ⦋0⦌) κ)) Vg →
        ∃ (k : ((pinned (labelCells (model C) (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
          (hs : edgeSource (pinned (labelCells (model C) (1 : ℕ)) _⦋1⦌) k = E.edge)
          (ht : edgeTarget (pinned (labelCells (model C) (1 : ℕ)) _⦋1⦌) k = F₂.edge),
          IsPinnedBox (LF.memberCells t) (a := 0) (b := 1) k (cutsAt (σ (1 : Fin 2))
            (cutsAt (δ (0 : Fin 3)) ((CircleValue.collapse.app _).app (op ⦋0⦌) κ)))
            ![q, endOf g.edge] ∧
          Vg = T.hom ≫ (HoPoint.edgeHom (p := E.point) (q := F₂.point) k hs ht : E ⟶ F₂)) ∧
      c.cube = readCell (q := shiftLevels.obj (pairIndex ⦋1⦌ ⦋1⦌)) (𝟙 ⦋2⦌) (𝟙 ⦋1⦌)
        (SSet.const ((ρ.app (Index.mk 1 (cellIndex 2 1))).app (op ⦋0⦌) Θ)) ∧
      c.triangle = readCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋2⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋2⦌)
        (SSet.const ((ρ.app (Index.mk 1 (cellIndex 1 2))).app (op ⦋0⦌) τ)) ∧
      c.point = exactPoint ρ p ∧
      faceAt (δ (0 : Fin 3)) Θ = imageAt (pinnedι _) square ∧
      rowAt (const ⦋0⦌ ⦋1⦌ 0) Θ = mapPoint (pinnedι _) (triangleOf _ F₀.edge 0 1 1) ∧
      (SSet.const ((ρ.app (Index.mk 1 (cellIndex 2 1))).app (op ⦋0⦌) Θ) : Δ[0] ⟶ _) ≫
          (Functor.uncurry.obj B).map (cellMap 1 (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋1⦌ 1)) =
        LF.pushedBox (SSet.const t : Δ[0] ⟶ _) ρ 1 0
          (cutsAt (σ (0 : Fin 2)) (cutsAt (δ (1 : Fin 3)) κ)) ∧
      (SSet.const ((ρ.app (Index.mk 1 (cellIndex 1 2))).app (op ⦋0⦌) τ) : Δ[0] ⟶ _) ≫
          (Functor.uncurry.obj B).map (cellMap 1 (𝟙 ⦋1⦌) (δ (0 : Fin 3))) =
        LF.pushedBox (SSet.const t : Δ[0] ⟶ _) ρ 0 1 κ ∧
      rowAt (δ (1 : Fin 3)) τ = imageAt (pinnedι _) k₀ ∧
      rowAt (δ (2 : Fin 3)) τ = faceAt (δ (1 : Fin 3)) Θ := by
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let S := lifts (proj C) (rowsBase u)
  let P := powerAt t (model C)
  have hW := LF.isStrictBoundary_memberCells t
  have hth := LF.collapse_collapsedTheory t
  have hL' : mapPoint (pinnedι _) L = (curveCells (LF.collapsedTheory ≫ P) 1 2 0).app (op ⦋0⦌)
      ((CircleValue.collapse.app _).app (op ⦋0⦌) κ) := by
    have h : curveCells (strictHom u) 1 2 0 =
        CircleValue.collapse.app (lineIndex 1 ⦋2⦌) ≫
          curveCells (LF.collapsedTheory ≫ P) 1 2 0 := by
      rw [← hth]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (CircleValue.collapse.naturality _)).trans (Category.assoc _ _ _))
    exact hL.trans (congrArg (fun f : curves.obj (lineIndex 1 ⦋2⦌) ⟶
      (model C).obj (Index.mk 1 (cellIndex 2 0)) => f.app (op ⦋0⦌) κ) h)
  have hθs : edgeSource (pinned (labelCells (model C) (1 : ℕ)) _⦋1⦌) square = bottom.edge :=
    (congrArg Sigma.fst hcell).symm
  have hθt : edgeTarget (pinned (labelCells (model C) (1 : ℕ)) _⦋1⦌) square = long.edge :=
    (congrArg (fun w => w.2.1) hcell).symm
  have hcell' : cell =
      (HoPoint.edgeHom (p := bottom.point) (q := long.point) square hθs hθt : bottom ⟶ long) :=
    HoPoint.arrow_injective (hcell.trans (HoPoint.arrow_edgeHom _ _ _).symm)
  obtain ⟨E, T, k₀, hs, ht, Θ, τ, hc, hβ, hVg, h₂, hF, h₁, r₀, r₁, t₂, t₀, t₁, tc⟩ :=
    BicatCoslice.exists_loweredBoxes (hM := hM) (Local.isInjectivelyFibrant_model
      (Local.isTarget_of_isSymmetricMonoidalComplete hC))
      hW hq hL' hf hg hl hVf hbottom square hθs hθt hsquare
  -- the first face, read
  let L₀ : Δ[0] ⟶ S := SSet.const t
  let y₀ := cutsAt (σ (0 : Fin 1)) (cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (2 : Fin 3)) κ))
  have hF₀ : (SSet.const ((ρ.app _).app (op ⦋0⦌) (mapPoint (pinnedι _) F₀.edge)) : Δ[0] ⟶ _) =
      LF.pushedBox L₀ ρ 0 0 y₀ := by
    rw [← LF.boxValue_member ρ t 0 0 y₀]
    refine congrArg (fun z => SSet.const ((ρ.app _).app (op ⦋0⦌) z))
      (hVf.isBoundary.1.image.trans (congrArg _ ?_))
    simp only [y₀, cutsAt_collapse]
  obtain ⟨c, hcube, htriangle, -, -, hpoint⟩ := Codiagonal.exists_cubeCells (m := 1)
    (SSet.const ((ρ.app _).app (op ⦋0⦌) Θ) : Δ[0] ⟶ _) (SSet.const ((ρ.app _).app (op ⦋0⦌) τ))
    (SSet.const ((ρ.app _).app (op ⦋0⦌) (mapPoint (pinnedι _) F₀.edge)))
    (fun i => SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) (![q, x₀] i))))
    (exactPoint ρ p)
    ((pushCell_map ρ _ _ ((rowAt_id _).trans h₂)).trans
      (pushCell_map ρ _ _ (congrArg (rowAt _) (faceAt_id _))).symm)
    (pushCell_map ρ _ _ ((rowAt_id _).trans hF))
    (by
      have hx : SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) (![q, x₀] (0 : Fin 2)))) =
          LF.pushedBox L₀ ρ 0 0 y₀ ≫ (Functor.uncurry.obj B).map
            (cellMap 1 (const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)) := by
        refine Eq.trans ?_ (congrArg (· ≫ _) hF₀)
        exact (pushCell_map ρ _ _ ((rowAt_id _).trans hF)).symm
      let u₀ : pairIndex ⦋0⦌ ⦋0⦌ ⟶ cellIndex 0 0 := Codiagonal.toCell (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
      have e : (B.obj (1 : ℕ)).map (colLevels.map u₀ ≫ shiftHead.app (cellIndex 0 0)).op =
          (Functor.uncurry.obj B).map (vertexIndex 1
            (colLevels.map u₀ ≫ shiftHead.app (cellIndex 0 0))) := by
        change _ = (B.map (𝟙 _)).app _ ≫ _
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
        rfl
      have key := congrArg (fun z => L₀ ≫ z ≫ (B.obj (1 : ℕ)).map (colLevels.map u₀).op)
        (CircleValue.exactShift_head ρ LF.joinCells LF.joinCells_head LF.joinCells_tail 1
          (q := cellIndex 0 0) y₀)
      refine Eq.trans ?_ (key.trans ?_)
      · refine (congrArg (readCell (q := colLevels.obj (pairIndex ⦋0⦌ ⦋0⦌))
          (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)) hx).trans ?_
        refine ((congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)).trans
          (congrArg (L₀ ≫ ·) ?_)
        refine ((congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)).trans
          (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine congrArg (exactShift ρ LF.joinCells (Index.mk 1 (cellIndex 0 0)) y₀ ≫ ·) ?_
        refine Eq.trans ?_ (((B.obj (1 : ℕ)).map_comp _ _).trans rfl)
        refine Eq.trans ?_ e.symm
        rw [← Functor.map_comp, ← Functor.map_comp]
        refine congrArg (Functor.uncurry.obj B).map (Prod.ext rfl
          (Quiver.Hom.unop_inj (funext fun i => ?_)))
        fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by
          change Fin 1 at k; fin_cases k; rfl))
      · refine (congrArg (L₀ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (exactPoint ρ p ≫ ·) (Codiagonal.unitColumn_map (colLevels.map u₀))))).trans ?_
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.comp_const _ _)))
    ((pushCell_map ρ _ _ ((congrArg (rowAt _) (faceAt_id _)).trans t₂)).trans
      (pushCell_map ρ _ _ (rowAt_id _)).symm)
    (fun i => (pushCell_map ρ _ _ ((rowAt_id _).trans (tc i))).trans
      (pushCell_map ρ _ _ (congrArg (rowAt _) (faceAt_id _))).symm)
  refine ⟨E, T, k₀, hs, ht, Θ, τ, c, hc, hcell' ▸ hβ, hVg, hcube, htriangle, hpoint, h₁, r₀,
    ?_, ?_, t₁, t₂⟩
  · refine (pushCell_map ρ _ _ (((congrArg (rowAt _) (faceAt_id _)).trans r₁).trans
      (congrArg _ ?_))).trans (LF.boxValue_member ρ t 1 0 _)
    simp only [cutsAt_collapse]
  · exact (pushCell_map ρ _ _ ((congrArg (rowAt _) (faceAt_id _)).trans t₀)).trans
      (LF.boxValue_member ρ t 0 1 κ)

end FusionFieldTheory.LiftFamily

end
