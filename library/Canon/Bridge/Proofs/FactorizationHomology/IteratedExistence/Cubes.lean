import Canon.Bridge.Proofs.FactorizationHomology.Agree.Sections
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.BoxGrid
import Canon.Bridge.Proofs.InfinityCat.Rectification.GridIndex
import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex
import Canon.FactorizationHomology.IteratedAlgebra
import Canon.Lemmas.HigherCat.CutIndex
import Canon.Lemmas.InfinityCat.TrivialDelta

/-!
# Grids of boxes and grids in the standard cube

Grids of boxes and grids in the standard cube are the same category in different universes, so
grids of boxes map to the families of cubes, over the cut functor.

## Main definitions

* `FactorizationHomology.Iterated.boxCubes`: the map from grids of boxes to families of cubes.
* `FactorizationHomology.Iterated.cutCells`: its pointed sets of boxes, in Segal's category.
-/

universe w

open CategoryTheory Opposite Simplicial InfinityCat

namespace FactorizationHomology.Iterated

variable {n : ℕ}

/-- An interval covers another exactly when Segal's functor sends the second to the first. -/
theorem cutIndex_eq_succ_iff_covers {a b : SimplexCategory} (θ : a ⟶ b) (γ : Fin a.len)
    (e : Fin b.len) :
    HigherCat.cutIndex θ.toOrderHom e.succ = γ.succ ↔ Canon.SegalGamma.Covers θ γ e := by
  rw [HigherCat.cutIndex_eq_succ_iff, Canon.SegalGamma.Covers, Fin.lt_def, Fin.le_def,
    Fin.val_succ, Nat.lt_succ_iff, Nat.succ_le_iff]

/-- The boxes of a grid as a grid in the standard cube. -/
def toCubeGrid (n : ℕ) : BoxGrid n ⥤ CubeGrid.{w} n where
  obj X := ⟨⟨(DeltaN.toOverZero.{w} n).obj (DeltaN.of X.index), X.lo, X.hi⟩,
    fun d l => ⟨X.lo_gt d l, X.lo_lt_one d l, X.neg_one_lt_hi d l, X.hi_lt d l, X.lo_lt_hi d l⟩,
    X.gap⟩
  map {_ Y} f := ⟨(DeltaN.toOverZero.{w} n).map (X := DeltaN.of Y.index) f.1,
    fun d l l' h => f.2 d l l' ((cutIndex_eq_succ_iff_covers _ _ _).1 h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A grid in the standard cube as a grid of boxes. -/
def ofCubeGrid (n : ℕ) : CubeGrid.{w} n ⥤ BoxGrid n where
  obj g :=
    { index := g.shape
      lo := g.lo
      hi := g.hi
      lo_gt := fun d l => (g.2.1 d l).1
      lo_lt_hi := g.lo_lt_hi
      hi_lt := fun d l => (g.2.1 d l).2.2.2.1
      gap := fun d _ _ h => g.hi_lt_lo d h }
  map f := ⟨f.1.left, fun d l l' h => f.2 d l l' ((cutIndex_eq_succ_iff_covers _ _ _).2 h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A grid in the standard cube is the grid of its boxes. -/
theorem ofCubeGrid_comp_toCubeGrid (n : ℕ) :
    ofCubeGrid.{w} n ⋙ toCubeGrid n = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun g => ?_) fun g g' f => ?_
  · obtain ⟨⟨⟨X, ⟨⟨⟩⟩, h⟩, lo, hi⟩, hg⟩ := g
    obtain rfl := DeltaN.hom_zero_ext h fun k => SimplexCategory.isTerminalZero.from (X.shape k)
    rfl
  · obtain ⟨⟨⟨X, ⟨⟨⟩⟩, h⟩, lo, hi⟩, hg⟩ := g
    obtain rfl := DeltaN.hom_zero_ext h fun k => SimplexCategory.isTerminalZero.from (X.shape k)
    obtain ⟨⟨⟨Y, ⟨⟨⟩⟩, h'⟩, lo', hi'⟩, hg'⟩ := g'
    obtain rfl := DeltaN.hom_zero_ext h' fun k => SimplexCategory.isTerminalZero.from (Y.shape k)
    exact heq_of_eq (Subtype.ext (Over.OverMorphism.ext rfl))

/-- The chains of grids of boxes as chains of grids in the standard cube. -/
def boxMap (n : ℕ) : SSet.uliftFunctor.{w, 0}.obj (nerve (BoxGrid n)) ⟶ nerve (CubeGrid.{w} n)
    where
  app _ := ↾fun x => x.down ⋙ toCubeGrid n
  naturality _ _ _ := rfl

/-- The chains of grids in the standard cube as chains of grids of boxes. -/
def gridMap (n : ℕ) : nerve (CubeGrid.{w} n) ⟶ SSet.uliftFunctor.{w, 0}.obj (nerve (BoxGrid n))
    where
  app _ := ↾fun x => ULift.up (x ⋙ ofCubeGrid n)
  naturality _ _ _ := rfl

theorem gridMap_boxMap (n : ℕ) : gridMap.{w} n ≫ boxMap n = 𝟙 _ := by
  ext d x
  change x ⋙ (ofCubeGrid n ⋙ toCubeGrid n) = x
  rw [ofCubeGrid_comp_toCubeGrid]
  rfl

/-- The map from grids of boxes to families of cubes, one cube for each box. -/
noncomputable def boxCubes (n : ℕ) :
    SSet.uliftFunctor.{w, 0}.obj (nerve (BoxGrid n)) ⟶ (cubeFamilies.{w} n : SSet.{w}) :=
  boxMap n ≫ CubeGrid.toCubeFamilies n

theorem gridMap_boxCubes (n : ℕ) : gridMap.{w} n ≫ boxCubes n = CubeGrid.toCubeFamilies n := by
  rw [boxCubes, ← Category.assoc, gridMap_boxMap, Category.id_comp]

/-- The pointed sets of cells of multi-simplices, numbered lexicographically, in Segal's
category. -/
def cutGamma (n : ℕ) : (Canon.MultiSimplex n)ᵒᵖ ⥤ Canon.SegalGamma :=
  (DeltaN.lift.{0} n).op ⋙ DeltaN.cut.{0} n ⋙ FinPtd.toSegal

/-- The two numberings of the cells are naturally isomorphic. -/
noncomputable def cutGammaIso (n : ℕ) :
    Canon.SegalGamma.ofSimplices n ≅ cutGamma n :=
  Functor.isoWhiskerRight (ofSimplicesIso.{0} n) FinPtd.toSegal

/-- The pointed sets of the cubes of grids are the sets of cells. -/
theorem toCubes_comp_indexFunctor (n : ℕ) :
    CubeGrid.toCubes.{w} n ⋙ FrFam.indexFunctor n = Grid.cells := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun g g' f => heq_of_eq (funext fun i => ?_)
  show (FrFam.Slot.ofOption (Y := CubeGrid.cubes g') (Grid.cells.map f i) _).index =
    Grid.cells.map f i
  cases h : Grid.cells.map f i <;> rfl

/-- The pointed sets of boxes in the lexicographic numbering, on chains. -/
def cutCells (n : ℕ) : nerve (BoxGrid n) ⟶ nerve Canon.SegalGamma :=
  nerveMap (BoxGrid.toBase n ⋙ cutGamma n)

/-- The families of cubes of grids of boxes lie over the sets of boxes. -/
theorem boxCubes_proj (n : ℕ) :
    boxCubes.{w} n ≫ cubeFamilies.proj n =
      SSet.uliftFunctor.map (cutCells n) ≫ Rectification.segalNerve := by
  have h : CubeGrid.toCubeFamilies.{w} n ≫ cubeFamilies.proj n = nerveMap Grid.cells := by
    refine Eq.trans (b := (nerveMap (CubeGrid.toCubes n) ≫ FrOp.ofNerve n) ≫ FrOp.proj n) rfl ?_
    rw [Category.assoc, FrOp.ofNerve_comp_proj]
    exact congrArg nerveMap (toCubes_comp_indexFunctor n)
  rw [boxCubes, Category.assoc, h]
  rfl

end FactorizationHomology.Iterated
