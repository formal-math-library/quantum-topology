import Canon.HigherFusion.Ribbon.Proofs.ColumnComparisons
import Canon.HigherFusion.Ribbon.Proofs.FullTurnClass
import Canon.HigherFusion.Ribbon.Proofs.IsoNerveFunctor
import Canon.HigherFusion.Ribbon.Proofs.TangleColumn
import Canon.HigherFusion.Ribbon.Proofs.TurnReading
import Canon.Tangle.FramedRibbon

/-!
# The twist clause of the truncation of tangles

Let a functor from the truncation of the ribbon category presented by tangles to framed tangles
carry the paths of configurations to the classes of framed tangles that join their ends.  It
carries the loop of the full turn to the twist: the loop is the reading of the pullback along the
full turn, and the class of that pullback between its ends is the twist.

## Main results

* `HigherFusion.RotatedPictureExtension.map_pathMor_eq_pathHom`: the morphism at a path of a simplicial
  space mapped into the delooping.
* `HigherFusion.edgeIso_turnReading`: the class of the turned reading is the twist.
* `HigherFusion.map_endHom_comp_twist_of_levelData`: the twist clause at every value on the
  cell of one point.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat
open FusionFieldTheory.RotationSphere
open HigherCat.NUpleSimplicialSpace (objMap curryMap)
open TangleGeneral.Labels

noncomputable section

namespace HigherFusion

namespace RotatedPictureExtension

variable {C : RotatedPictureExtension}

/-- A map to the levels of the truncation carries the morphism at a path to that at the image
path of values of the delooping. -/
theorem map_pathMor_eq_pathHom {Z : SimplicialObject SSet.{0}}
    (f : NUpleSimplicialSpace.ofSimplicial.obj Z ⟶ C.truncationSpace)
    {x y : (Z _⦋0⦌) _⦋0⦌} (g : SSet.Edge x y) {u u' : C.squareValues _⦋0⦌} (e : SSet.Edge u u')
    (h : (f.app (op (zeroIndex 1))).app (op ⦋1⦌) g.edge = C.squareObjects.app (op ⦋1⦌) e.edge)
    (hx : objMap f x = C.squareObjects.app (op ⦋0⦌) u)
    (hy : objMap f y = C.squareObjects.app (op ⦋0⦌) u') :
    (hoCat.map f).map (Ribbon.LevelData.pathMor g) =
      eqToHom (congrArg hoCat.mk hx) ≫ C.pathHom e ≫ eqToHom (congrArg hoCat.mk hy).symm := by
  obtain ⟨g₀, g₁, hg⟩ := exists_map_homOfPath_eq
    (X := NUpleSimplicialSpace.ofSimplicial.obj Z) (x := x) (y := y) f (Ribbon.edgePath g)
    ((Ribbon.edgePath_zero g).trans
      (congrArg SSet.const (NUpleSimplicialSpace.ofSimplicial_objZero Z x).symm))
    ((Ribbon.edgePath_one g).trans
      (congrArg SSet.const (NUpleSimplicialSpace.ofSimplicial_objZero Z y).symm))
  refine hg.trans ?_
  have hq : Ribbon.edgePath g ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex 0)) =
      SSet.yonedaEquiv.symm e.edge ≫ C.squarePaths := by
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    simp only [Equiv.apply_symm_apply]
    have hn := ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋1⦌)) g.edge
    have hz : ((NUpleSimplicialSpace.ofSimplicial.obj Z).map
        (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋1⦌) g.edge = g.edge := by
      exact congrArg (fun k : Z _⦋0⦌ ⟶ Z _⦋0⦌ => k.app (op ⦋1⦌) g.edge)
        ((congrArg (fun k : ⦋0⦌ ⟶ ⦋0⦌ => Z.map k.op)
          (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (Z.map_id _))
    exact ((congrArg _ hz.symm).trans hn).trans (congrArg
      ((C.truncationSpace.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋1⦌)) h)
  exact Ribbon.LevelData.homOfPath_congr hx hy hq g₀ g₁
    (C.intervalVertex_edge e).1 (C.intervalVertex_edge e).2

/-- An endomorphism sent, up to a conjugation, to a natural automorphism is sent to it. -/
theorem map_eq_app_of_conj {B E : Type} [SmallCategory B] [SmallCategory E] (θ : 𝟭 E ≅ 𝟭 E)
    (G : B ⥤ E) {u u' : B} (hu : u' = u) {m : u ⟶ u} {z : E} (e : G.obj u' ≅ z)
    (h : G.map (eqToHom hu ≫ m ≫ eqToHom hu.symm) = e.hom ≫ θ.hom.app z ≫ e.inv) :
    G.map m = θ.hom.app (G.obj u) := by
  subst hu
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h, ← Category.assoc]
  exact (Iso.comp_inv_eq e).2 (θ.hom.naturality e.hom)

/-- Along a functor, the loop of the full turn is a natural automorphism everywhere once it is so
at the turned readings of tangles. -/
theorem map_endHom_comp_twist {E : Type} [SmallCategory E] (θ : 𝟭 E ≅ 𝟭 E)
    (G : BraidedTruncation C.Y ⥤ E) [G.Full] [G.Faithful]
    {j : Picture.forget.op ⋙ OrientedTang.onCells ⟶ C.G} {i : OrientedTang ⟶ C.Y}
    {w : coherentNat (parameterDiagram boxParam labelledValues)
      (BoxCell.toIndex.op ⋙ C.Y) _⦋0⦌}
    (hj : ∀ J, IsWeakEquivalence (j.app J))
    (hw : SSet.π₀.mk
        ((coherentNat.precomp tangleValues (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w) =
      SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerLeft BoxCell.toIndex.op i)))
    (hv : SSet.π₀.mk
        ((coherentNat.precomp (cutDiagram ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
          (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) C.comparison) =
      SSet.π₀.mk ((coherentNat.precomp aroundInclusion
        (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w))
    (h : ∀ x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌,
      G.map (C.pathHom ((turnReading x).map (i.app (op squareIndex)))) =
        θ.hom.app (G.obj (C.pathObj ((i.app (op squareIndex)).app (op ⦋0⦌)
          ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x)))))
    (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    G.map (C.endHom a 0) ≫ θ.hom.app (G.obj (C.objectClass a)) = G.map (C.endHom a 1) := by
  let θ' : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y) :=
    NatIso.ofComponents (fun X => G.preimageIso (θ.app (G.obj X))) fun {X Y} g =>
      G.map_injective (by simpa using θ.hom.naturality (G.map g))
  have hθ' : ∀ X, G.map (θ'.hom.app X) = θ.hom.app (G.obj X) := fun X => by simp [θ']
  rw [← hθ', ← G.map_comp]
  refine congrArg G.map (C.twist_eq_of_tangleValues θ' j hj (fun x => G.map_injective ?_) a)
  obtain ⟨p, hp⟩ := exists_endHom_eq_turnReading hw hv x
  rw [← hp, G.map_comp, hθ', G.map_comp, G.map_comp, G.map_comp, h]
  congr 1
  have := θ.hom.naturality (G.map p.hom)
  simp only [Functor.id_map] at this
  rw [← this, ← Category.assoc, ← G.map_comp, p.inv_hom_id, G.map_id, Category.id_comp]

end RotatedPictureExtension


/-- The multi-index of the objects of the column is that of the cell of one point. -/
theorem columnIndex_squareIndex : Ribbon.columnIndex ⦋1⦌ ⦋1⦌ ⦋0⦌ = squareIndex :=
  funext fun a => by fin_cases a <;> rfl

/-- Tangles over the cell of one point, as the objects of the column. -/
abbrev squareColumn : OrientedTang.obj (op squareIndex) ⟶ (Ribbon.tangleColumn ⦋1⦌ ⦋1⦌) _⦋0⦌ :=
  OrientedTang.map (eqToHom columnIndex_squareIndex).op

/-- The selection of intervals of that identification. -/
abbrev squareSelect : ∀ a : Fin 3, Fin (Ribbon.columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌ a + 1) →o
    Fin ((squareIndex a).len + 1) := fun a => (eqToHom columnIndex_squareIndex a).toOrderHom

/-- That selection keeps the frames. -/
theorem keepsFrame_squareSelect : Ribbon.KeepsFrame squareSelect := fun a => by
  have key : ∀ {k k' : Fin 3 → SimplexCategory} (e : k = k') (b : Fin 3),
      (eqToHom e b).toOrderHom 0 = 0 ∧
        (eqToHom e b).toOrderHom (Fin.last (k b).len) = Fin.last (k' b).len := by
    rintro k k' rfl b
    exact ⟨rfl, rfl⟩
  exact key columnIndex_squareIndex a.castSucc

/-- The class of the loop of the full turn at the objects of the column is the twist. -/
theorem edgeIso_turnReading (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) :
    (Ribbon.edgeIso ((turnReading x).map squareColumn)).hom =
      TangleB.FT.twist.hom.app (Ribbon.endWord (squareColumn.app (op ⦋0⦌)
        ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x))) := by
  set y := squareColumn.app (op ⦋0⦌) ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x)
  have hj := Ribbon.JoinsPlaces.of_reindex (σ := (turnReading x).edge) keepsFrame_squareSelect
    le_rfl (Ribbon.isPlaceHom_edgeIso ((turnReading x).map squareColumn)).2.2.2
  have hc := Ribbon.HasConfig.of_reindex
    (σ := (OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x) keepsFrame_squareSelect
    (Ribbon.endData y).hasConfig
  have key : ∀ i : Fin ((squareIndex 2).len + 1), i = 0 →
      Ribbon.HasConfig ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x)
        (ExtSimplex.vertex 0) i
        (Ribbon.endData y).config →
      Ribbon.JoinsPlaces (turnReading x).edge (ExtSimplex.vertex 0) (ExtSimplex.vertex 1) i i
        (Ribbon.endData y).straightening (Ribbon.endData y).straightening
        (Ribbon.edgeIso ((turnReading x).map squareColumn)).hom →
      (Ribbon.edgeIso ((turnReading x).map squareColumn)).hom =
        TangleB.FT.twist.hom.app (Ribbon.endWord y) := by
    rintro _ rfl hP hj'
    have he : (turnReading x).edge = Ribbon.turnedFamily (x.1 0 OrderHom.id OrderHom.id)
        (x.2.1 0 OrderHom.id OrderHom.id) := Ribbon.pull_fullTurn_eq x _
    have hσ : (OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x = x.1 0 OrderHom.id
        OrderHom.id :=
      congrArg (fun θ => x.1 0 θ OrderHom.id)
        (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
    rw [he] at hj'
    rw [hσ] at hP
    exact hj'.unique (Ribbon.HasConfig.joinsPlaces_turnedFamily hP _)
  exact key _ (Subsingleton.elim (α := Fin 1) _ _) hc hj

/-- **The twist clause.**  A functor with the values of the level data of tangles at paths sends
the loop of the full turn to the twist, at every value on the cell of one point. -/
theorem map_endHom_comp_twist_of_levelData {C : RotatedPictureExtension}
    (G : BraidedTruncation C.Y ⥤ TangleB.FT) [G.Full] [G.Faithful]
    {j : Picture.forget.op ⋙ OrientedTang.onCells ⟶ C.G} {i : OrientedTang ⟶ C.Y}
    {w : coherentNat (parameterDiagram boxParam labelledValues)
      (BoxCell.toIndex.op ⋙ C.Y) _⦋0⦌}
    (hj : ∀ J, IsWeakEquivalence (j.app J))
    (hw : SSet.π₀.mk
        ((coherentNat.precomp tangleValues (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w) =
      SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerLeft BoxCell.toIndex.op i)))
    (hv : SSet.π₀.mk
        ((coherentNat.precomp (cutDiagram ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
          (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) C.comparison) =
      SSet.π₀.mk ((coherentNat.precomp aroundInclusion
        (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w))
    (f : NUpleSimplicialSpace.ofSimplicial.obj (Ribbon.tangleColumn ⦋1⦌ ⦋1⦌) ⟶ C.truncationSpace)
    (hf : squareColumn ≫ f.app (op (zeroIndex 1)) = i.app (op squareIndex) ≫ C.squareObjects)
    (e : ∀ x, G.obj ((hoCat.map f).obj (hoCat.mk x)) ≅ Ribbon.endWord x)
    (he : ∀ {x y} (g : SSet.Edge x y), G.map ((hoCat.map f).map (Ribbon.LevelData.pathMor g)) =
      (e x).hom ≫ (Ribbon.edgeIso g).hom ≫ (e y).inv)
    (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    G.map (C.endHom a 0) ≫ TangleB.FT.twist.hom.app (G.obj (C.objectClass a)) =
      G.map (C.endHom a 1) := by
  refine RotatedPictureExtension.map_endHom_comp_twist TangleB.FT.twist G hj hw hv (fun x => ?_) a
  let g := (turnReading x).map squareColumn
  have hfn : ∀ (L : SimplexCategoryᵒᵖ) (z : (OrientedTang.obj (op squareIndex)).obj L),
      (f.app (op (zeroIndex 1))).app L (squareColumn.app L z) =
        C.squareObjects.app L ((i.app (op squareIndex)).app L z) := fun L z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hf L) z
  have hx := hfn (op ⦋0⦌) ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x)
  have hmap := he g
  rw [RotatedPictureExtension.map_pathMor_eq_pathHom f g ((turnReading x).map (i.app (op squareIndex)))
    (hfn _ _) hx hx, edgeIso_turnReading x] at hmap
  exact RotatedPictureExtension.map_eq_app_of_conj TangleB.FT.twist G (congrArg hoCat.mk hx) (e _) hmap

end HigherFusion

end
