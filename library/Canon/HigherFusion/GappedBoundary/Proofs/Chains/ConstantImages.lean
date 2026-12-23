/-
Images in homotopy bicategories under maps that factor through the point.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ReversedPinned
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ChainSegal

/-!
# Maps through the point in homotopy bicategories

The pinned cells of the point have one point at every level.  So a map of fold Segal spaces that
factors through the point carries all edges to one edge and all cells to identities of names.

* `HigherFusion.subsingleton_levelPoint_pinned_point`: the levels of the point.
* `HigherFusion.mapPoint_eq_of_factor`: all edges have one image.
* `HigherFusion.mapCell_eq_eqToHom_of_factor`: all cells have identities as images.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion

/-- Into a homotopy fibre product of spaces with one map into each there is at most one map. -/
theorem subsingleton_hom_hoPullback {W X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : Subsingleton (W ⟶ X)) (hY : Subsingleton (W ⟶ Y))
    (hZ : Subsingleton (Δ[1] ⊗ W ⟶ Z)) : Subsingleton (W ⟶ hoPullback f g) := by
  refine ⟨fun a b => pullback.hom_ext ?_ ?_⟩
  · exact CartesianMonoidalCategory.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · exact MonoidalClosed.uncurry_injective (Subsingleton.elim _ _)

/-- Into a discrete space on one point there is at most one map. -/
theorem subsingleton_hom_discrete {W : SSet.{u}} {S : Type u} [Subsingleton S] :
    Subsingleton (W ⟶ discrete.obj S) :=
  ⟨fun a b => NatTrans.ext (funext fun k => by ext x; exact Subsingleton.elim (α := S) _ _)⟩

variable {m : ℕ}

/-- The point, as a fold space. -/
abbrev pointFold : NUpleSimplicialSpace.{u} (m + 2) :=
  (Functor.const _).obj (Δ[0] : SSet.{u})

instance : Subsingleton (levelPoint ((pointFold.{u} (m := m)).cells 1) 0) :=
  have : Subsingleton ((Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u})) :=
    ⟨fun a b => SSet.stdSimplex.isTerminalObj₀.hom_ext a b⟩
  SSet.yonedaEquiv.symm.injective.subsingleton (α := (Δ[0] : SSet.{u}) _⦋0⦌)

/-- Into the pinned cells of the point there is at most one map. -/
theorem subsingleton_hom_pinned_point (W : SSet.{u}) (a b : SimplexCategoryᵒᵖ) :
    Subsingleton (W ⟶ ((pinned ((pointFold.{u} (m := m)).cells 1)).obj a).obj b) := by
  have hT : ∀ W : SSet.{u}, Subsingleton (W ⟶ (Δ[0] : SSet.{u})) := fun W =>
    ⟨fun a b => SSet.stdSimplex.isTerminalObj₀.hom_ext a b⟩
  exact subsingleton_hom_hoPullback
    (((vertexLeg ((pointFold.{u} (m := m)).cells 1)).app a).app b)
    (((markLeg ((pointFold.{u} (m := m)).cells 1)).app a).app b) (hT _)
    ⟨fun p q => vertexPower.hom_ext fun v => (subsingleton_hom_discrete (W := W)
      (S := levelPoint ((pointFold.{u} (m := m)).cells 1) 0)).elim _ _⟩
    ⟨fun p q => vertexPower.hom_ext fun v => (hT _).elim _ _⟩

/-- The pinned cells of the point have one point at each level. -/
instance subsingleton_levelPoint_pinned_point (a : ℕ) :
    Subsingleton (levelPoint (pinned ((pointFold.{u} (m := m)).cells 1)) a) :=
  have := subsingleton_hom_pinned_point.{u} (m := m) (Δ[0] : SSet.{u}) (op ⦋a⦌) (op ⦋0⦌)
  SSet.yonedaEquiv.symm.injective.subsingleton
    (α := (((pinned ((pointFold.{u} (m := m)).cells 1)).obj (op ⦋a⦌)).obj (op ⦋0⦌)) _⦋0⦌)

/-- Between two points of a level of the pinned cells of the point there is one cell. -/
theorem subsingleton_cell_point (h : IsPinned (pinned ((pointFold.{u} (m := m)).cells 1)))
    {a : ℕ} (x y : levelPoint (pinned ((pointFold.{u} (m := m)).cells 1)) a) :
    Subsingleton (h.Cell x y) := by
  let X := (pinned ((pointFold.{u} (m := m)).cells 1)).obj (op ⦋a⦌)
  have hX : ∀ (W : SSet.{u}) (b : SimplexCategoryᵒᵖ), Subsingleton (W ⟶ X.obj b) := fun W b =>
    subsingleton_hom_pinned_point W _ b
  have hmap : ∀ x' y', Subsingleton (SSet.π₀ (mapSpace X x' y')) := fun x' y' => by
    have : Subsingleton ((Δ[0] : SSet.{u}) ⟶ mapSpace X x' y') :=
      subsingleton_hom_hoPullback _ _ (hX _ _)
        ⟨fun p q => SSet.stdSimplex.isTerminalObj₀.hom_ext p q⟩
        ⟨fun p q => CartesianMonoidalCategory.hom_ext _ _ ((hX _ _).elim _ _) ((hX _ _).elim _ _)⟩
    have := SSet.yonedaEquiv.symm.injective.subsingleton (α := (mapSpace X x' y') _⦋0⦌)
    exact SSet.π₀.mk_surjective.subsingleton
  exact ⟨fun p q => (hmap _ _).elim p q⟩

/-- The image of an identity of names is one. -/
theorem mapCell_eqToHom' {W W' : SimplicialObject (SimplicialObject SSet.{u})} (φ : W ⟶ W')
    (hW : IsPinned W) (hW' : IsPinned W') {a : ℕ} {x y : levelPoint W a} (e : x = y) :
    hW.mapCell hW' φ rfl rfl (eqToHom (congrArg HoPoint.mk e)) =
      eqToHom (congrArg HoPoint.mk (congrArg (mapPoint φ) e)) := by
  subst e
  exact hW.mapCell_id hW' φ

/-- Images of points under composites. -/
theorem mapPoint_comp' {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} (φ : W ⟶ W')
    (ψ : W' ⟶ W'') {a : ℕ} (x : levelPoint W a) :
    mapPoint (φ ≫ ψ) x = mapPoint ψ (mapPoint φ x) :=
  rfl

/-- Identities of names with equal ends have one arrow. -/
theorem arrow_eqToHom_congr {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {a b c d : HoPoint hZ} (e : a = b) (e' : c = d) (h : a = c) (_h' : b = d) :
    HoPoint.arrow (eqToHom e) = HoPoint.arrow (eqToHom e') := by
  subst e e' h
  rfl

variable {A B : NUpleSimplicialSpace.{u} (m + 2)} (g : A ⟶ B) (s : pointFold ⟶ B)
  (hg : g = toPoint A ≫ s)

/-- The map on cells of a composite. -/
theorem cellsMap_one_comp {C : NUpleSimplicialSpace.{u} (m + 2)} (φ : A ⟶ B) (ψ : B ⟶ C) :
    Bridge.cellsMap 1 (φ ≫ ψ) = Bridge.cellsMap 1 φ ≫ Bridge.cellsMap 1 ψ :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => rfl))

/-- The map on pinned cells of a composite. -/
theorem pinnedMap_cellsMap_comp {C : NUpleSimplicialSpace.{u} (m + 2)} (φ : A ⟶ B) (ψ : B ⟶ C) :
    pinnedMap (Bridge.cellsMap 1 (φ ≫ ψ)) =
      pinnedMap (Bridge.cellsMap 1 φ) ≫ pinnedMap (Bridge.cellsMap 1 ψ) :=
  (congrArg pinnedMap (cellsMap_one_comp φ ψ)).trans (Bridge.pinnedMap_comp _ _).symm

include hg in
/-- All points of a level have one image. -/
theorem mapPoint_eq_of_factor {a : ℕ} (x y : levelPoint (pinned (A.cells 1)) a) :
    mapPoint (pinnedMap (Bridge.cellsMap 1 g)) x =
      mapPoint (pinnedMap (Bridge.cellsMap 1 g)) y := by
  subst hg
  rw [pinnedMap_cellsMap_comp, mapPoint_comp', mapPoint_comp']
  exact congrArg (mapPoint (pinnedMap (Bridge.cellsMap 1 s))) (Subsingleton.elim
    (mapPoint (pinnedMap (Bridge.cellsMap 1 (toPoint A))) x)
    (mapPoint (pinnedMap (Bridge.cellsMap 1 (toPoint A))) y))

include hg in
/-- All cells have identities of names as images. -/
theorem mapCell_eq_eqToHom_of_factor (hW : IsPinned (pinned (A.cells 1)))
    (hW' : IsPinned (pinned (B.cells 1))) {x y : levelPoint (pinned (A.cells 1)) 1}
    {x' y' : levelPoint (pinned (B.cells 1)) 1}
    (hx : mapPoint (pinnedMap (Bridge.cellsMap 1 g)) x = x')
    (hy : mapPoint (pinnedMap (Bridge.cellsMap 1 g)) y = y') (f : hW.Cell x y) :
    hW.mapCell hW' (pinnedMap (Bridge.cellsMap 1 g)) hx hy f =
      eqToHom (congrArg HoPoint.mk
        (hx.symm.trans ((mapPoint_eq_of_factor g s hg x y).trans hy))) := by
  subst hx hy hg
  have hP : IsNUpleSegal (pointFold.{u} (m := m)) :=
    isNFoldSegal_const_point.1
  have hT : IsPinned (pinned ((pointFold.{u} (m := m)).cells 1)) :=
    (isMarked_pinned (fun a => hP.isSegalSpace_cells_row (by omega) a)
      (fun b => hP.isSegalSpace_cells_column one_pos (by omega) b)).isPinned
  let T := pinnedMap (Bridge.cellsMap 1 (toPoint A))
  let S := pinnedMap (Bridge.cellsMap 1 s)
  have e : mapPoint T x = mapPoint T y := Subsingleton.elim _ _
  have key : hT.mapCell hW' S rfl rfl (hW.mapCell hT T rfl rfl f) =
      eqToHom (congrArg HoPoint.mk (congrArg (mapPoint S) e)) := by
    rw [(subsingleton_cell_point hT _ _).elim (hW.mapCell hT T rfl rfl f)
      (eqToHom (congrArg HoPoint.mk e))]
    exact mapCell_eqToHom' S hT hW' e
  apply HoPoint.arrow_injective
  refine Eq.trans ?_ ((congrArg HoPoint.arrow key).trans ?_)
  · rw [IsPinned.arrow_mapCell, IsPinned.arrow_mapCell, IsPinned.arrow_mapCell, HoArrow.map_map]
    rw [pinnedMap_cellsMap_comp, NatTrans.comp_app]
  · exact arrow_eqToHom_congr _ _
      (congrArg HoPoint.mk (by rw [pinnedMap_cellsMap_comp, mapPoint_comp']))
      (congrArg HoPoint.mk (by rw [pinnedMap_cellsMap_comp, mapPoint_comp']))

end HigherFusion
