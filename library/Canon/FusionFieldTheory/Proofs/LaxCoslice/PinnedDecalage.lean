import Canon.FusionFieldTheory.Proofs.LaxCoslice.MarkedDecalage
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PathRows
import Canon.FusionFieldTheory.Proofs.LaxCoslice.RealisationNatural

/-!
# The décalage of a pinned space

For a bisimplicial space `Y` and a point `u` of level `(0, 0)`, a point of the décalage of the
pinned space at `u` gives a cell of `Y`, a degenerate cell, and paths from the face opposite to
the first vertex to the degenerate cell and from the first column to `u`.

## Main definitions and results

* `FusionFieldTheory.PinnedDecalage.cone Y u`: the cells with these two paths.
* `FusionFieldTheory.PinnedDecalage.toCone`: the map, with `toCone_map`, its naturality.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.PinnedDecalage

open MarkedDecalage

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The first column. -/
def firstVertex (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    shifted Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (Y _⦋0⦌) where
  app a := Y.map (SimplexCategory.const ⦋0⦌ ⦋a.unop.len + 1⦌ 0).op
  naturality a b θ := by
    change Y.map (shiftHom θ.unop).op ≫ Y.map _ = Y.map _ ≫ 𝟙 _
    rw [Category.comp_id, ← Y.map_comp, ← op_comp, const_zero_comp_shiftHom]

/-- A point of level `(0, 0)` in every level `(0, q)`. -/
def vertexPoint (Y : SimplicialObject (SimplicialObject SSet.{u})) (u : levelPoint Y 0) :
    terminalSpace.{u} ⟶ Y _⦋0⦌ :=
  markPoint u ≫ pointsMap (Y _⦋0⦌)

/-- The shifted cell, the degenerate cell and the first column. -/
abbrev coneSource (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    shifted Y ⟶ Y ⊗ (Functor.const SimplexCategoryᵒᵖ).obj (Y _⦋0⦌) :=
  lift (outerFace Y) (firstVertex Y)

/-- The degenerate cells and the point. -/
abbrev coneTarget (Y : SimplicialObject (SimplicialObject SSet.{u})) (u : levelPoint Y 0) :
    lowerRows Y ⊗ (Functor.const SimplexCategoryᵒᵖ).obj terminalSpace.{u} ⟶
      Y ⊗ (Functor.const SimplexCategoryᵒᵖ).obj (Y _⦋0⦌) :=
  lowerMap Y ⊗ₘ (Functor.const SimplexCategoryᵒᵖ).map (vertexPoint Y u)

/-- The cells after a first vertex with the two paths. -/
abbrev cone (Y : SimplicialObject (SimplicialObject SSet.{u})) (u : levelPoint Y 0) :
    SimplicialObject (SimplicialObject SSet.{u}) :=
  hoPullbackRows (coneSource Y) (coneTarget Y u)

/-- The component at the first vertex of powers by vertices. -/
def firstComponent (Z : SimplicialObject SSet.{u}) :
    coneFunctor.op ⋙ vertexRows Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Z where
  app a :=
    { app := fun b => vertexPower.π (op ⦋a.unop.len + 1⦌) (Z.obj b) (0 : Fin (a.unop.len + 2))
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The path of the first vertex of a simplex of the pinned space. -/
def pinPath (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    shifted (pinned Y) ⟶ pathRows.obj ((Functor.const SimplexCategoryᵒᵖ).obj (Y _⦋0⦌)) :=
  Functor.whiskerLeft coneFunctor.op (rowsPath (vertexLeg Y) (markLeg Y)) ≫
    pathRows.map (firstComponent (Y _⦋0⦌))

/-- The path of the first vertex starts at the first column. -/
theorem pinPath_ev_zero :
    pinPath Y ≫ evRows 0 _ =
      Functor.whiskerLeft coneFunctor.op (pinnedι Y) ≫ firstVertex Y :=
  NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pathSpace.map_ev (((firstComponent (Y _⦋0⦌)).app a).app b) 0)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ((firstComponent (Y _⦋0⦌)).app a).app b)
          (hoPullback.condition₀ (((vertexLeg Y).app (coneFunctor.op.obj a)).app b)
            (((markLeg Y).app (coneFunctor.op.obj a)).app b)).symm)))).trans
      (Category.assoc _ _ _)))

/-- The path of the first vertex ends at its mark. -/
theorem pinPath_ev_one :
    pinPath Y ≫ evRows 1 _ =
      firstMark (pinnedMark Y) ≫ (Functor.const SimplexCategoryᵒᵖ).map (pointsMap (Y _⦋0⦌)) := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pathSpace.map_ev (((firstComponent (Y _⦋0⦌)).app a).app b) 1)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ((firstComponent (Y _⦋0⦌)).app a).app b)
          (hoPullback.condition₁ (((vertexLeg Y).app (coneFunctor.op.obj a)).app b)
            (((markLeg Y).app (coneFunctor.op.obj a)).app b)).symm)))).trans ?_))
  have h := congrArg (fun t => t.app b)
    ((marksLeg Y).naturality (SimplexCategory.const ⦋0⦌ ⦋a.unop.len + 1⦌ 0).op)
  exact (congrArg (fun t => (t ≫ vertexPower.π (op ⦋0⦌) ((discreteSpace (levelPoint Y 0)).obj b)
    (0 : Fin 1)) ≫ (pointsMap (Y _⦋0⦌)).app b) h).symm

/-- The map of degenerate cells of a map. -/
def lowerRowsOf (γ : Y ⟶ Y') : lowerRows Y ⟶ lowerRows Y' :=
  Functor.whiskerRight γ ((evaluation _ _).obj (op ⦋0⦌) ⋙ Functor.const SimplexCategoryᵒᵖ)

/-- The degeneracies are natural. -/
theorem lowerRowsOf_lowerMap (γ : Y ⟶ Y') : lowerRowsOf γ ≫ lowerMap Y' = lowerMap Y ≫ γ :=
  NatTrans.ext (funext fun a => constMap_naturality (γ.app a))

section Components

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  (σ : W _⦋0⦌ ⟶ discreteSpace S) (s : S)

/-- The path of the face opposite to the first vertex. -/
def facePath : space σ s ⟶ pathRows.obj W :=
  rowsPath _ _

/-- The degenerate cell. -/
def lowerPart : space σ s ⟶ lowerRows W :=
  hoPullbackRows.snd _ _

/-- The projection to the point. -/
def pointPart : space σ s ⟶ (Functor.const SimplexCategoryᵒᵖ).obj terminalSpace.{u} :=
  hoPullbackRows.fst _ _ ≫ hoPullbackRows.snd _ _

/-- The path starts at the face opposite to the first vertex. -/
theorem facePath_ev_zero : facePath σ s ≫ evRows 0 W = forget σ s ≫ outerFace W :=
  (rowsPath_ev_zero _ _).trans (Category.assoc _ _ _).symm

/-- The path ends at the degenerate cell. -/
theorem facePath_ev_one : facePath σ s ≫ evRows 1 W = lowerPart σ s ≫ lowerMap W :=
  rowsPath_ev_one _ _

/-- The first vertices are marked. -/
theorem forget_firstMark :
    forget σ s ≫ firstMark σ =
      pointPart σ s ≫ (Functor.const SimplexCategoryᵒᵖ).map (markPoint s) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
      (hasConstantPaths_discrete S).hoPullback_condition (((firstMark σ).app a).app b)
        ((markPoint s).app b))))).trans (Category.assoc _ _ _).symm)

end Components

variable (u : levelPoint Y 0)

/-- The degenerate cell and the point of a point of the décalage. -/
def coneSnd :
    space (pinnedMark Y) u ⟶
      lowerRows Y ⊗ (Functor.const SimplexCategoryᵒᵖ).obj terminalSpace.{u} :=
  lift (lowerPart _ u ≫ lowerRowsOf (pinnedι Y))
    (pointPart _ u)

/-- The two paths of a point of the décalage. -/
def conePaths :
    space (pinnedMark Y) u ⟶
      pathRows.obj (Y ⊗ (Functor.const SimplexCategoryᵒᵖ).obj (Y _⦋0⦌)) :=
  pairRows (facePath _ u ≫ pathRows.map (pinnedι Y)) (forget (pinnedMark Y) u ≫ pinPath Y)

/-- The paths start at the cell. -/
theorem conePaths_ev_zero :
    (forget (pinnedMark Y) u ≫ Functor.whiskerLeft coneFunctor.op (pinnedι Y)) ≫ coneSource Y =
      conePaths u ≫ evRows 0 _ := by
  have e : Functor.whiskerLeft coneFunctor.op (pinnedι Y) ≫ outerFace Y =
      outerFace (pinned Y) ≫ pinnedι Y := NatTrans.ext (funext fun a =>
    ((pinnedι Y).naturality (SimplexCategory.δ (0 : Fin (a.unop.len + 2))).op).symm)
  rw [conePaths, pairRows_ev, coneSource, comp_lift]
  refine congrArg₂ lift ?_ ?_
  · rw [Category.assoc, e, Category.assoc (facePath _ u), map_evRows,
      reassoc_of% (facePath_ev_zero (pinnedMark Y) u)]
  · rw [Category.assoc, Category.assoc (forget _ u), pinPath_ev_zero]

/-- The paths end at the degenerate cell and the point. -/
theorem conePaths_ev_one :
    coneSnd u ≫ coneTarget Y u = conePaths u ≫ evRows 1 _ := by
  rw [conePaths, pairRows_ev, coneSnd, coneTarget, lift_map]
  refine congrArg₂ lift ?_ ?_
  · rw [Category.assoc, lowerRowsOf_lowerMap, Category.assoc (facePath _ u), map_evRows,
      reassoc_of% (facePath_ev_one (pinnedMark Y) u)]
  · rw [Category.assoc (forget _ u), pinPath_ev_one, vertexPoint, Functor.map_comp,
      reassoc_of% (forget_firstMark (pinnedMark Y) u)]

/-- **The map to the cells with the two paths.** -/
def toCone : space (pinnedMark Y) u ⟶ cone Y u :=
  rowsMk (forget (pinnedMark Y) u ≫ Functor.whiskerLeft coneFunctor.op (pinnedι Y)) (coneSnd u)
    (conePaths u) (conePaths_ev_zero u) (conePaths_ev_one u)

variable {u} (γ : Y ⟶ Y')

/-- The cell and the first column are natural. -/
theorem coneSource_naturality :
    coneSource Y ≫ (γ ⊗ₘ (Functor.const SimplexCategoryᵒᵖ).map (γ.app (op ⦋0⦌))) =
      Functor.whiskerLeft coneFunctor.op γ ≫ coneSource Y' := by
  rw [coneSource, coneSource, lift_map, comp_lift]
  refine congrArg₂ lift ?_ ?_
  · exact NatTrans.ext (funext fun a =>
      γ.naturality (SimplexCategory.δ (0 : Fin (a.unop.len + 2))).op)
  · exact NatTrans.ext (funext fun a =>
      γ.naturality (SimplexCategory.const ⦋0⦌ ⦋a.unop.len + 1⦌ 0).op)

/-- The degenerate cells and the point are natural. -/
theorem coneTarget_naturality {u' : levelPoint Y' 0} (e : mapPoint γ u = u') :
    coneTarget Y u ≫ (γ ⊗ₘ (Functor.const SimplexCategoryᵒᵖ).map (γ.app (op ⦋0⦌))) =
      (lowerRowsOf γ ⊗ₘ 𝟙 _) ≫ coneTarget Y' u' := by
  subst e
  rw [coneTarget, coneTarget, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    lowerRowsOf_lowerMap, Category.id_comp, ← Functor.map_comp, vertexPoint, vertexPoint,
    Category.assoc, pointsMap_naturality, ← Category.assoc]
  refine congrArg (fun t => _ ⊗ₘ (Functor.const SimplexCategoryᵒᵖ).map (t ≫ pointsMap _)) ?_
  exact NatTrans.ext (funext fun _ =>
    SSet.const_comp (X := Δ[0]) (Y := discrete.obj (levelPoint Y 0)) u (discrete.map _))

/-- The map of the cells with two paths of a map. -/
def coneMap {u' : levelPoint Y' 0} (e : mapPoint γ u = u') : cone Y u ⟶ cone Y' u' :=
  hoPullbackRows.map (Functor.whiskerLeft coneFunctor.op γ) (lowerRowsOf γ ⊗ₘ 𝟙 _)
    (γ ⊗ₘ (Functor.const SimplexCategoryᵒᵖ).map (γ.app (op ⦋0⦌))) (coneSource_naturality γ)
    (coneTarget_naturality γ e)

/-- The path of the first vertex is natural. -/
theorem pinPath_naturality :
    Functor.whiskerLeft coneFunctor.op (pinnedMap γ) ≫ pinPath Y' =
      pinPath Y ≫ pathRows.map ((Functor.const SimplexCategoryᵒᵖ).map (γ.app (op ⦋0⦌))) := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_path _ _ _
    (congrArg (fun t => (t.app (coneFunctor.op.obj a)).app b) (vertexLeg_naturality γ))
    (congrArg (fun t => (t.app (coneFunctor.op.obj a)).app b) (markLeg_naturality γ)))).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (((ihom Δ[1]).map_comp _ _).symm.trans ((ihom Δ[1]).map_comp _ _))

variable {hY : IsMarked (pinnedMark Y)} {hY' : IsMarked (pinnedMark Y')} (F : MarkMap hY hY')

/-- **The map to the cells with two paths is natural.** -/
theorem toCone_map (hF : F.space = pinnedMap γ) {u' : levelPoint Y' 0} (hs : F.marks u = u')
    (e : mapPoint γ u = u') :
    spaceMap F hs ≫ toCone u' = toCone u ≫ coneMap γ e := by
  have hι : F.space ≫ pinnedι Y' = pinnedι Y ≫ γ := hF ▸ pinnedMap_comp_pinnedι γ
  refine rows_hom_ext ?_ ?_ ?_
  · rw [toCone, toCone, coneMap, Category.assoc, rowsMk_fst, Category.assoc, rowsMap_fst,
      ← Category.assoc (rowsMk _ _ _ _ _), rowsMk_fst, ← Category.assoc (spaceMap F hs),
      spaceMap_forget, Category.assoc, Category.assoc, ← Functor.whiskerLeft_comp, hι,
      Functor.whiskerLeft_comp]
  · have hl : spaceMap F hs ≫ lowerPart (pinnedMark Y') u' =
        lowerPart (pinnedMark Y) u ≫ lowerRowsOf F.space :=
      rowsMap_snd _ _ _ (pointedFace_naturality F hs) (lowerMap_naturality F)
    rw [toCone, toCone, coneMap, Category.assoc, rowsMk_snd, Category.assoc, rowsMap_snd,
      ← Category.assoc (rowsMk _ _ _ _ _), rowsMk_snd, coneSnd, coneSnd, comp_lift, lift_map]
    refine congrArg₂ lift ?_ ?_
    · rw [reassoc_of% hl, Category.assoc]
      exact congrArg (_ ≫ ·) ((Functor.whiskerRight_comp _ _ _).symm.trans
        ((congrArg (fun t => Functor.whiskerRight t _) hι).trans (Functor.whiskerRight_comp _ _ _)))
    · rw [Category.comp_id]
      exact NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  · have hp : spaceMap F hs ≫ facePath (pinnedMark Y') u' =
        facePath (pinnedMark Y) u ≫ pathRows.map F.space :=
      rowsMap_path _ _ _ (pointedFace_naturality F hs) (lowerMap_naturality F)
    rw [toCone, toCone, coneMap, Category.assoc, rowsMk_path, Category.assoc, rowsMap_path,
      ← Category.assoc (rowsMk _ _ _ _ _), rowsMk_path, conePaths, conePaths, comp_pairRows,
      pairRows_map]
    refine congrArg₂ pairRows ?_ ?_
    · rw [reassoc_of% hp, Category.assoc, ← pathRows.map_comp, ← pathRows.map_comp, hι]
    · rw [← Category.assoc (spaceMap F hs), spaceMap_forget, Category.assoc, Category.assoc, hF,
        pinPath_naturality]

end FusionFieldTheory.PinnedDecalage
