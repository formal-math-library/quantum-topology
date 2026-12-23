import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.BoxPart
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.LittleSingles
import Canon.FactorizationHomology.BoxComparison

/-!
# The boxes of a grid

The boxes of a grid in the standard cube are a sequence of boxes in `ℝⁿ`, so grids are read at once
as families of open subsets of `ℝⁿ` and as families of little cubes.

## Main definitions and results

* `Checks.PointedMorita.gridTuple`: the boxes of a grid.
* `Checks.PointedMorita.gridTuples_comp_cubes`: read as little cubes, they are the cubes of the grid.
-/

universe w

open CategoryTheory MonoidalCategory Opposite Simplicial InfinityCat FactorizationHomology
open FactorizationHomology.Iterated FactorizationHomology.CubeCollage FieldTheoryResults.DefectTriple

noncomputable section

namespace Checks.PointedMorita

variable {n : ℕ}

/-- The box of a cell of a grid in the standard cube. -/
def gridBox (g : CubeGrid.{w} n) (i : Fin (DeltaN.numCells g.shape)) : RnBox n :=
  .ofEnds (g.cellLo i) (g.cellHi i) (g.cellLo_lt_cellHi i)

theorem set_gridBox (g : CubeGrid.{w} n) (i : Fin (DeltaN.numCells g.shape)) :
    (gridBox g i).set = g.box i := by
  ext y
  simp only [RnBox.mem_set, gridBox, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
  rfl

/-- The boxes of a grid in the standard cube, in the order of the cells. -/
def gridTuple (n : ℕ) : CubeGrid.{w} n ⥤ BoxTuple n where
  obj g := .of (gridBox g)
  map {g g'} f := ⟨Grid.cells.map f, fun a b h => by
      refine RnBox.set_subset_iff.1 ?_
      change (gridBox g a).set ⊆ (gridBox g' b).set
      rw [set_gridBox, set_gridBox]
      exact Grid.box_subset f h, fun a a' b _ _ hne => by
      change Disjoint (gridBox g a).set (gridBox g a').set
      rw [set_gridBox, set_gridBox]
      exact g.disjoint_box hne⟩
  map_id g := Subtype.ext (CategoryTheory.Functor.map_id Grid.cells g)
  map_comp f f' := Subtype.ext (CategoryTheory.Functor.map_comp Grid.cells f f')

/-- Chains of grids as chains of sequences of boxes. -/
def gridTuples (n : ℕ) : nerve (CubeGrid.{w} n) ⟶ boxTuples.{w} n where
  app _ := ↾fun x => ⟨x ⋙ gridTuple n⟩
  naturality _ _ _ := rfl

/-- The little cubes as families of single cubes among the families of unions of cubes. -/
def littleToFamilies (n : ℕ) : LittleCubesOperad.lift.{w} n ⟶ (cubeFamilies.{w} n : SSet.{w}) :=
  SSet.uliftFunctor.{w, 0}.map (littleToPart n) ≫ cubesToFamilies n

/-- The morphism of families of single cubes of a morphism of grids. -/
def gridSingles {g g' : CubeGrid.{w} n} (f : g ⟶ g') :
    singlesFamily n (DeltaN.numCells g.shape) ⟶ singlesFamily n (DeltaN.numCells g'.shape) :=
  CubeObj.ofRectHom ⟨⟨(CubeGrid.cubesMap f).1, (CubeGrid.cubesMap f).2⟩,
    CubeGrid.isRectilinear_cubesMap f⟩

theorem toCollageHom_gridSingles {g g' : CubeGrid.{w} n} (f : g ⟶ g') :
    (toCollageHom n _ _ (gridSingles f)).1.1 = (CubeGrid.cubesMap f).1 := by
  have h := (CubeObj.homHomeomorph (singlesFamily n (DeltaN.numCells g.shape))
    (singlesFamily n (DeltaN.numCells g'.shape))).apply_symm_apply
      ⟨⟨(CubeGrid.cubesMap f).1, (CubeGrid.cubesMap f).2⟩, CubeGrid.isRectilinear_cubesMap f⟩
  exact congrArg (fun F => F.1.1) h

/-- The rectilinear map of two boxes of grids, one inside the other. -/
theorem rectHomeomorph_rel {g g' : CubeGrid.{w} n} (f : g ⟶ g')
    {i : Fin (DeltaN.numCells g.shape)} {i' : Fin (DeltaN.numCells g'.shape)}
    (h : Grid.cells.map f i = some i') (hle : gridBox g i ≤ gridBox g' i') :
    rectHomeomorph n (RectMap.rel (g.cellLo i) (g.cellHi i) (g'.cellLo i') (g'.cellHi i')) =
      RnBox.emb hle := by
  have hc := CubeGrid.rel_cond f h
  refine RectEmb.ext (funext fun d => ?_) (funext fun d => ?_)
  · refine (RectMap.rel_scale hc d).trans ?_
    change _ = ((g.cellHi i d - g.cellLo i d) / 2) / ((g'.cellHi i' d - g'.cellLo i' d) / 2)
    rw [div_div_div_cancel_right₀ two_ne_zero]
  · refine (RectMap.rel_shift hc d).trans ?_
    change _ = ((g.cellLo i d + g.cellHi i d) / 2 - (g'.cellLo i' d + g'.cellHi i' d) / 2) /
      ((g'.cellHi i' d - g'.cellLo i' d) / 2)
    rw [← sub_div, div_div_div_cancel_right₀ two_ne_zero]
    congr 1
    ring

/-- The slot of a component that goes to the base point. -/
theorem forgetSlot_ofSlot_of_inl {X Y : CubeObj.Families n} {l : ℕ}
    (e : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l) {i : Fin X.1} (a : Fin (X.2 i).down)
    {s : {s : FrFam.Slot (Sum.inl (X.2 i).down : Piece n) (CubeObj.toRect Y).1 // s.IsRect}}
    (h : s.1 = Sum.inl PUnit.unit) :
    CubeObj.forgetSlot e a (CubeObj.ofSlot s) = Sum.inl PUnit.unit := by
  obtain ⟨s, hs⟩ := s
  obtain rfl : s = _ := h
  rfl

/-- The slot of a component that is embedded in a member. -/
theorem forgetSlot_ofSlot_of_inr {X Y : CubeObj.Families n} {l : ℕ}
    (e : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l) {i : Fin X.1} (a : Fin (X.2 i).down)
    {s : {s : FrFam.Slot (Sum.inl (X.2 i).down : Piece n) (CubeObj.toRect Y).1 // s.IsRect}}
    {j : Fin Y.1} {ε : Emb1 (Sum.inl (X.2 i).down : Piece n) (Sum.inl (Y.2 j).down)}
    (h : s.1 = Sum.inr ⟨j, ε⟩) :
    ∃ hε : ε.IsRect, CubeObj.forgetSlot e a (CubeObj.ofSlot s) =
      Sum.inr ⟨e ⟨j, cubeIndex ⟨ε, hε⟩ a⟩, rectHomeomorph n (cubeMap ⟨ε, hε⟩ a)⟩ := by
  obtain ⟨s, hs⟩ := s
  obtain rfl : s = _ := h
  exact ⟨hs, rfl⟩

theorem singlesToLittle_gridSingles {g g' : CubeGrid.{w} n} (f : g ⟶ g') :
    singlesToLittle (gridSingles f) = (BoxTuple.toCubeFam n).map ((gridTuple n).map f) := by
  refine Subtype.ext (funext fun i => ?_)
  refine (CubeObj.forget_apply (Equiv.sigmaUnique (Fin (DeltaN.numCells g.shape)) fun _ => Fin 1)
    (Equiv.sigmaUnique (Fin (DeltaN.numCells g'.shape)) fun _ => Fin 1) (gridSingles f)
    ⟨i, (0 : Fin 1)⟩).trans ?_
  change CubeObj.forgetSlot _ _ (CubeObj.ofSlot _) = BoxTuple.slot ((gridTuple n).map f) i
  have hs : (CubeGrid.cubesMap f).1 i = FrFam.Slot.ofOption (Y := CubeGrid.cubes g')
    (Grid.cells.map f i) fun i' => some (CubeGrid.boxEmb g g' i i') := rfl
  rcases h : Grid.cells.map f i with _ | i'
  · rw [BoxTuple.slot_of_eq_none ((gridTuple n).map f) h]
    rw [h] at hs
    exact forgetSlot_ofSlot_of_inl _ _ hs
  · rw [BoxTuple.slot_of_eq_some ((gridTuple n).map f) h]
    rw [h] at hs
    replace hs := hs.trans (FrFam.Slot.ofOption_some_of_eq_some (Y := CubeGrid.cubes g') rfl)
    obtain ⟨hε, he⟩ := forgetSlot_ofSlot_of_inr (X := singlesFamily n (DeltaN.numCells g.shape))
      (Y := singlesFamily n (DeltaN.numCells g'.shape))
      (Equiv.sigmaUnique (Fin (DeltaN.numCells g'.shape)) fun _ => Fin 1) (i := i) (0 : Fin 1)
      (s := ⟨_, CubeGrid.isRectilinear_cubesMap f i⟩) hs
    refine he.trans (congrArg Sum.inr (congrArg (Sigma.mk i') ?_))
    exact (congrArg (rectHomeomorph n) (cubeMap_eq (a' := (0 : Fin 1)) fun _ => rfl)).trans
      (rectHomeomorph_rel f h _)

/-- The boxes of a morphism of grids, read as little cubes and then as numbers of cubes. -/
theorem littleHom_gridTuple {g g' : CubeGrid.{w} n} (f : g ⟶ g') :
    (littleHom n (DeltaN.numCells g.shape) (DeltaN.numCells g'.shape)
      ((BoxTuple.toCubeFam n).map ((gridTuple n).map f))).1.1 = (CubeGrid.cubesMap f).1 :=
  (congrArg (fun F => (littleHom n _ _ F).1.1) (singlesToLittle_gridSingles f).symm).trans
    ((congrArg (fun F => F.1.1) (littleHom_singlesToLittle (gridSingles f))).trans
      (toCollageHom_gridSingles f))

/-- The constant simplex at a morphism of little cubes is constant. -/
theorem toSSetObjEquiv_constSimplex {m l : CubeFam n} (f : m ⟶ l) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of (m ⟶ l)) d (CoherentNerve.constSimplex f d) t = f := by
  unfold CoherentNerve.constSimplex
  rw [CubeFam.homEquiv'_eq]
  rfl

/-- The boxes of grids, read as little cubes, are the cubes of the grids. -/
theorem gridTuples_comp_cubes (n : ℕ) :
    gridTuples.{w} n ≫ boxTupleToCubes n ≫ littleToFamilies n = CubeGrid.toCubeFamilies n := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
  refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) fun i j ↦ (Category.comp_id _).trans ?_
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun t ↦ ?_)
  refine Eq.trans ?_ (FrFam.simplexMap_constSimplex _ d t).symm
  refine Subtype.ext (Eq.trans ?_ (littleHom_gridTuple _))
  exact congrArg (fun F => (littleHom n _ _ F).1.1) (toSSetObjEquiv_constSimplex
    ((BoxTuple.toCubeFam n).map ((gridTuple n).map ((CoherentNerve.down _ ⋙ x).map
      (homOfLE (SimplicialThickening.Path.le (ComposableArrows.left p)))))) d t)

end Checks.PointedMorita
