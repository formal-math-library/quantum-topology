import Canon.ChainFactorization.HigherCentre.EndomorphismObject
import Canon.FurtherTheory.CubesProduct
import Canon.FurtherTheory.IntervalModules
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.ChainFactorization.CubeProductFunctor
import Canon.Lemmas.ChainFactorization.GridOrder
import Canon.Lemmas.ChainFactorization.SingleIntervals
import Canon.Lemmas.FactorizationHomology.Properties.Exact

/-!
# The centre of an algebra over the little cubes

An action on an algebra `B` over the little `d`-cubes has as its algebra part an associative
algebra in algebras over the little `d`-cubes, and so a functor of two variables on the little
intervals and the little `d`-cubes.  By the additivity theorem (Lurie, *Higher algebra*, 5.1.2.2)
these are the algebras over the little `(d + 1)`-cubes, the comparison being restriction along the
product of little intervals with little `d`-cubes.  So a centre of `B` is to give an algebra over
the little `(d + 1)`-cubes.  Higher Hochschild cohomology takes `B` to this centre, whose values
are the maps of modules over `B` from `B` to itself.

## Main definitions

* `ChainFactorization.gridProduct d`: the product of grids of intervals with families of unions
  of `d`-cubes, in families of unions of `(d + 1)`-cubes.
* `ChainFactorization.gridModules`: the intervals of a grid as colours `𝔞` of left modules; on
  families of intervals of grids it is `FurtherTheory.intervalModules`.
* `ChainFactorization.IsHigherCentre q d B Z`: `Z` is the centre of `B`, an algebra over the
  little `(d + 1)`-cubes.
* `ChainFactorization.IsHigherHochschildCohomology q d HC`: `HC` is higher Hochschild cohomology,
  as a functor of equivalences of algebras.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

variable {d : ℕ}

/-! ### The product of grids with families of cubes -/

section Product

variable {Δ : SimplexCategoryᵒᵖ} (x : (nerve (CubeGrid.{u} 1)).obj Δ)
  (S : (cubeFamilies.{u} d : SSet.{u}).obj Δ)

/-- The grid at a vertex of a simplex of grids. -/
abbrev gridAt (i : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))) : CubeGrid.{u} 1 :=
  (x : ComposableArrows (CubeGrid.{u} 1) Δ.unop.len).obj i.as.down

/-- Simplices of paths only go from a vertex to a later one. -/
theorem le_of_path {n : ℕ} {i j : SimplicialThickening (ULift (Fin (n + 1)))}
    {d' : SimplexCategoryᵒᵖ} (e : (i ⟶[SSet] j).obj d') : i.as.down ≤ j.as.down :=
  SimplicialThickening.Path.le (i := i.as) (j := j.as)
    ((e : ComposableArrows (i ⟶ j) d'.unop.len).obj 0)

/-- The morphism of grids of a simplex of grids from a vertex to a later one. -/
abbrev gridStep {i j : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))}
    (h : i.as.down ≤ j.as.down) : gridAt x i ⟶ gridAt x j :=
  (x : ComposableArrows (CubeGrid.{u} 1) Δ.unop.len).map (homOfLE h)

/-- The product morphisms over a simplex of paths: at every point of the simplex, the product of
the morphism of grids with the morphism of families there. -/
def productPath {i j : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))} {d' : SimplexCategoryᵒᵖ}
    (e : (i ⟶[SSet] j).obj d') :
    C(stdSimplex ℝ (Fin (d'.unop.len + 1)),
      prodFam (DeltaN.numCells (gridAt x i).shape) (S.1.obj i) ⟶
        prodFam (DeltaN.numCells (gridAt x j).shape) (S.1.obj j)) where
  toFun t := prodHom (gridStep x (le_of_path e)) (FrFam.simplexMap ((S.1.map i j).app d' e) t) (S.2 i j d' e t)
  continuous_toFun := (continuous_prodHom (gridStep x (le_of_path e))).comp
    ((FrFam.simplexMap ((S.1.map i j).app d' e)).continuous.subtype_mk (S.2 i j d' e))

/-- At a point of the simplex, the morphism depends only on the morphism of families there. -/
theorem productPath_eq {i j : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))}
    {d' : SimplexCategoryᵒᵖ} (e : (i ⟶[SSet] j).obj d') (t : stdSimplex ℝ (Fin (d'.unop.len + 1)))
    {γ : gridAt x i ⟶ gridAt x j} (hγ : gridStep x (le_of_path e) = γ) {f : S.1.obj i ⟶ S.1.obj j}
    (hf : FrFam.simplexMap ((S.1.map i j).app d' e) t = f) (h : FrFam.Hom.IsRectilinear f) :
    productPath x S e t = prodHom γ f h := by
  subst hf hγ
  rfl

/-- The product morphisms as a map of simplicial sets of morphisms. -/
def productMap (i j : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))) :
    (i ⟶[SSet] j) ⟶ SimplicialCategory.sHom (prodFam (DeltaN.numCells (gridAt x i).shape) (S.1.obj i))
        (prodFam (DeltaN.numCells (gridAt x j).shape) (S.1.obj j)) where
  app d' := ↾fun e => (TopCat.toSSetObjEquiv _ d').symm (productPath x S e)
  naturality d' d'' g := by
    ext e
    apply (TopCat.toSSetObjEquiv _ d'').injective
    ext t
    change productPath x S ((i ⟶[SSet] j).map g e) t =
      productPath x S e (stdSimplex.map g.unop t)
    have h : FrFam.simplexMap ((S.1.map i j).app d'' ((i ⟶[SSet] j).map g e)) t =
        FrFam.simplexMap ((S.1.map i j).app d' e) (stdSimplex.map g.unop t) := by
      rw [NatTrans.naturality_apply (S.1.map i j) g e]
      exact FrFam.simplexMap_naturality g _ t
    exact (productPath_eq x S _ t (γ := gridStep x (le_of_path e)) rfl h (S.2 i j d' e _)).trans
      (productPath_eq x S e (stdSimplex.map g.unop t) rfl rfl (S.2 i j d' e _)).symm

/-- The morphism at a point of a product simplex. -/
theorem simplexMap_productMap {i j : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))}
    {d' : SimplexCategoryᵒᵖ} (e : (i ⟶[SSet] j).obj d')
    (t : stdSimplex ℝ (Fin (d'.unop.len + 1))) :
    FrFam.simplexMap ((productMap x S i j).app d' e) t = productPath x S e t :=
  rfl

/-- An enriched functor takes a composite of simplices of paths to the composite of their
images. -/
theorem map_eComp_app {J : Type} [LinearOrder J] {n : ℕ}
    (F : EnrichedFunctor SSet.{0} (SimplicialThickening J) (FrFam.{u} n))
    (i j k : SimplicialThickening J) {d' : SimplexCategoryᵒᵖ} (e : (i ⟶[SSet] j).obj d')
    (e' : (j ⟶[SSet] k).obj d') :
    (F.map i k).app d' ((eComp SSet.{0} i j k).app d' (e, e')) =
      CoherentNerve.sComp ((F.map i j).app d' e) ((F.map j k).app d' e') :=
  congrArg (fun φ => φ.app d' (e, e')) (F.map_comp i j k)

/-- On a simplex, the product of grids with families of unions of cubes. -/
def gridProductSimplex :
    EnrichedFunctor SSet.{0} (SimplicialThickening (ULift (Fin (Δ.unop.len + 1))))
      (FrFam.{u} (d + 1)) where
  obj i := prodFam (DeltaN.numCells (gridAt x i).shape) (S.1.obj i)
  map i j := productMap x S i j
  map_id i := by
    ext d' ⟨⟩
    refine (TopCat.toSSetObjEquiv _ d').injective (ContinuousMap.ext fun t => ?_)
    have h : FrFam.simplexMap ((S.1.map i i).app d'
        ((eId SSet.{0} i).app d' PUnit.unit)) t = 𝟙 (S.1.obj i) :=
      (congrArg (fun u => FrFam.simplexMap u t)
        (congrArg (fun φ => φ.app d' PUnit.unit) (S.1.map_id i))).trans rfl
    refine ((simplexMap_productMap x S _ t).trans (productPath_eq x S _ t (γ := 𝟙 (gridAt x i))
      ((x : ComposableArrows (CubeGrid.{u} 1) Δ.unop.len).map_id i.as.down) h
      (h ▸ S.2 i i d' _ t))).trans ((prodHom_id _ _ _).trans rfl)
  map_comp i j k := by
    ext d' ⟨e, e'⟩
    change (productMap x S i k).app d' ((eComp SSet.{0} i j k).app d' (e, e')) =
      CoherentNerve.sComp ((productMap x S i j).app d' e) ((productMap x S j k).app d' e')
    refine (TopCat.toSSetObjEquiv _ d').injective (ContinuousMap.ext fun t => ?_)
    refine Eq.trans ?_ (FrFam.simplexMap_sComp _ _ t).symm
    exact ((productPath_eq x S _ t
      (γ := gridStep x (le_of_path e) ≫ gridStep x (le_of_path e'))
      ((x : ComposableArrows (CubeGrid.{u} 1) Δ.unop.len).map_comp
        (homOfLE (le_of_path e)) (homOfLE (le_of_path e')))
      ((congrArg (fun u => FrFam.simplexMap u t) (map_eComp_app S.1 i j k e e')).trans
        (FrFam.simplexMap_sComp _ _ t))
      ((S.2 i j d' e t).comp (S.2 j k d' e' t))).trans
      (prodHom_comp _ _ _ _ (S.2 i j d' e t) (S.2 j k d' e' t) _))

/-- The product simplex is a simplex of families of unions of cubes. -/
theorem gridProductSimplex_mem :
    (gridProductSimplex x S : (FrOp.{u} (d + 1)).obj Δ) ∈ (cubeFamilies.{u} (d + 1)).obj Δ :=
  fun i j d' e t => isRectilinear_prodHom (gridStep x (le_of_path e)) _ (S.2 i j d' e t)

end Product

/-- The product of grids of intervals in `(-1, 1)` with families of unions of `d`-cubes: the
map from the product of the nerve of grids in one direction with the families of unions of
`d`-cubes to the families of unions of `(d + 1)`-cubes.  A grid with `N` intervals and a family
with `m` members go to the family with a member for each pair `(i, a)`, numbered from `0` with
`(i, a)` the member `i m + a`, which has as many cubes as the member `a`; a pair of a morphism
of grids and a rectilinear morphism goes to the product embeddings, `(t, y) ↦ (σ t, ρ y)` on
each cube, where `σ` describes one interval inside the other.  The new coordinate is the first. -/
def gridProduct (d : ℕ) :
    nerve (CubeGrid.{u} 1) ⊗ (cubeFamilies.{u} d : SSet.{u}) ⟶
      (cubeFamilies.{u} (d + 1) : SSet.{u}) where
  app Δ := ↾fun p => ⟨gridProductSimplex p.1 p.2, gridProductSimplex_mem p.1 p.2⟩
  naturality Δ Δ' g := by
    ext p
    refine Subtype.ext (EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_)
    ext d' e
    rfl

/-! ### The intervals of a grid as algebras -/

/-- A grid of intervals as a family of colours `𝔞` of left modules, one member for each
interval, with the fibres of a morphism of grids ordered from left to right. -/
def gridModulesFunctor : CubeGrid.{u} 1 ⥤ ModuleFamily.{u} where
  obj g := ⟨DeltaN.numCells g.shape, leftModuleOperad.Pair.mk (DeltaN.numCells g.shape) ∅, id⟩
  map f :=
    ⟨(⟨(Grid.cells.map f, cellsFibre f),
        fun a => (pairwise_cellsFibre f a).imp fun h => ne_of_lt h, mem_cellsFibre f,
        fun _ h => h.elim, fun _ h => h.elim⟩, Grid.cells.map f), fun _ => Option.map_id'.symm⟩
  map_id g := Subtype.ext (Prod.ext
    (leftModuleOperad.Pair.Hom.ext (Grid.cells.map_id g) (funext (cellsFibre_id g)))
    (Grid.cells.map_id g))
  map_comp f f' := Subtype.ext (Prod.ext
    (leftModuleOperad.Pair.Hom.ext (Grid.cells.map_comp f f') (funext (cellsFibre_comp f f')))
    (Grid.cells.map_comp f f'))

/-- The map from the grids of intervals in `(-1, 1)` to the envelope of the left module operad
that sends a grid to the family of one algebra colour `𝔞` for each interval, and a morphism of
grids to the operations that multiply the intervals in one interval in their order from left to
right: the comparison of the little intervals with the associative operad, followed by the
inclusion of the latter at the colour `𝔞`.  It is the restriction to grids of the map
`FurtherTheory.intervalModules`, which is defined on all unions of little intervals
(`FurtherTheory.toCubeFamilies_intervalModules`).  For centres in a symmetric monoidal ∞-category,
agreement on grids is agreement on all unions of little intervals:
`FurtherTheory.isHigherCentre_iff_grid`.  The map `FurtherTheory.intervalModules` is an equivalence
onto the families of colours `𝔞`, the comparison of Example 5.1.0.7
(`FurtherTheory.LittleIntervals.exists_isEquivalence_intervalModules`).

See more: lurie-ha p.759
See more: lurie-ha p.506
Convention: the little intervals act through grids of intervals, as in FactorizationHomology.IsIteratedAlgebraOf. -/
def gridModules : nerve (CubeGrid.{u} 1) ⟶ nerve ModuleFamily.{u} :=
  nerveMap gridModulesFunctor

/-! ### The centre as an algebra over the little cubes -/

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) (d : ℕ)

/-- The algebra `Z` over the little `(d + 1)`-cubes *is the centre of* the algebra `B` over the
little `d`-cubes, in `q : V ⟶ N(Fin_*)`, which is to be a symmetric monoidal ∞-category: some
action on `B` that is final among all actions on `B` has as its algebra part, read on little
intervals and little `d`-cubes by their comparison with the associative operad, a functor of two
variables naturally equivalent over the pointed finite sets to `Z` on the products of intervals
with cubes.  By additivity such a `Z` is determined up to equivalence
(`ChainFactorization.IsHigherCentre.iff_areNaturallyEquivalentOver`).  In presentable categories it
is the centralizer of the identity of `B` as a module over itself over the little `d`-cubes
(`FieldTheoryResults.DefectTriple.isModuleCentralizer_of_isCentre`), the object of the higher Deligne
conjecture.

See more: ayala-francis-tanaka-stratified p.5
See more: lurie-ha p.886
Convention: a relation, centres being unique up to equivalence where they exist; associative algebras in algebras over the d-cubes are compared with algebras over the (d + 1)-cubes by restriction along the product ρ of intervals and cubes of additivity. -/
def IsHigherCentre (B : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌)
    (Z : (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ F : (algebraActions (cubeFamilies.proj.{u} d) q B : SSet.{u}) _⦋0⦌,
    IsCentre (cubeFamilies.proj.{u} d) q B F ∧
      AreNaturallyEquivalentOver q
        ((FurtherTheory.intervalModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
          (homVertexEquiv _ V).symm F.1)
        (FurtherTheory.cubesProduct (Nat.add_comm 1 d) ≫ (homVertexEquiv _ V).symm Z.1)

/-- The little intervals as points of colour `𝔞` in the ∞-operad `LM` of left modules: the
comparison of the little intervals with the associative operad. -/
def littleIntervalModules : (singleCubes.{u} 1 : SSet.{u}) ⟶ (moduleOperad.{u} : SSet.{u}) :=
  Subcomplex.lift ((singleCubes 1).ι ≫ FurtherTheory.intervalModules)
    (range_le_fullSubcomplex _ bijective_index_intervalModules)

/-- The map of the ∞-operad of little `d`-cubes, the families of single cubes, to the nerve of
pointed finite sets. -/
abbrev singleCubesProj : (singleCubes.{u} d : SSet.{u}) ⟶ NFin.{u} :=
  (singleCubes d).ι ≫ cubeFamilies.proj d

/-- The restriction of symmetric monoidal functors on families of unions of `d`-cubes to the little
`d`-cubes, which takes an algebra to its values and operations on single cubes. -/
def littleCubesPart : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
    (ihom (singleCubes.{u} d : SSet.{u})).obj V :=
  (core _).ι ≫ (FunTensor (cubeFamilies.proj.{u} d) q).ι ≫
    (MonoidalClosed.pre (singleCubes.{u} d).ι).app V

/-- `HC` *is higher Hochschild cohomology* `B ↦ HC*(B)` of algebras over the little `d`-cubes in the
symmetric monoidal ∞-category `q : V ⟶ N(Fin_*)`, with its structure of an algebra over the little
`(d + 1)`-cubes: the map of ∞-groupoids that takes `B` to the maps of modules over `B` from `B` to
itself, with the structure on them that the higher Deligne conjecture asserts, that of the centre of
`B`.  That is, there are left modules in the algebras over the little `d`-cubes, depending
functorially on equivalences of algebras, such that the one at `B` is an action on `B` that is final
among all actions on `B`, its algebra has at each cube the centralizer of the identity of `B` in the
modules over `B` as its value, and the algebras that act, read on little intervals and little
`d`-cubes, are naturally equivalent, naturally also in `B`, to `HC` on the products of intervals
with cubes.  The clause on the values follows from the others wherever higher Hochschild cohomology
exists (`ChainFactorization.IsHigherHochschildCohomology.iff_isHomTerminal`).  In a
tensor-presentable ∞-category it always does:
`ChainFactorization.isHigherHochschildCohomology_iff_isHomTerminal`.

Convention: functorial in equivalences only, hence a map of cores; a relation, characterised by the centre's universal property and its values; Mod_B(B,B) is read as the centralizer of the identity of B; algebras over (d+1)-cubes are compared along the product ρ of intervals and cubes. 

Its value at `B` is a centre of `B`
(`ChainFactorization.IsHigherHochschildCohomology.isHigherCentre`), and any two such functors agree
on the products of intervals with cubes, naturally in `B`
(`ChainFactorization.IsHigherHochschildCohomology.areNaturallyEquivalentOver`).

See more: ayala-francis-tanaka-stratified p.5
See more: ayala-francis-tanaka-stratified p.17
See more: lurie-ha p.886 -/
def IsHigherHochschildCohomology
    (HC : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (core (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) : SSet.{u})) : Prop :=
  IsSymmetricMonoidal q ∧
  ∃ S : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (algebraModules (singleCubesProj.{u} d) q : SSet.{u}),
    S ≫ algebraModules.module (singleCubesProj.{u} d) q = littleCubesPart q d ∧
      (∀ B : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) _⦋0⦌,
        (∃ h : S.app _ B ∈ (fibre (algebraModules.module (singleCubesProj.{u} d) q)
            ((littleCubesPart q d).app _ B)).obj _,
          IsHomTerminal (fibre (algebraModules.module (singleCubesProj.{u} d) q)
            ((littleCubesPart q d).app _ B) : SSet.{u}) ⟨S.app _ B, h⟩) ∧
        ∀ X : (underlying (singleCubesProj.{u} d) : SSet.{u}) _⦋0⦌,
          IsModuleCentralizer (singleCubesProj.{u} d) q
            ((homVertexEquiv _ V).symm ((littleCubesPart q d).app _ B)) X.1
            (pointedModules.ι ≫ lift (𝟙 _) (SSet.const X.1) ≫
              (homVertexEquiv _ V).symm ((algebraModules.bifunctor _ q).app _ (S.app _ B)))) ∧
      AreNaturallyEquivalentOver q
        (MonoidalClosed.uncurry (S ≫ algebraModules.bifunctor _ q ≫ (MonoidalClosed.pre
          (littleIntervalModules ▷ (singleCubes.{u} d : SSet.{u}))).app V))
        (MonoidalClosed.uncurry (HC ≫ (core _).ι ≫
          (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι ≫
            (MonoidalClosed.pre (((singleCubes.{u} 1).ι ⊗ₘ (singleCubes.{u} d).ι) ≫
              FurtherTheory.cubesProduct (Nat.add_comm 1 d))).app V))

end ChainFactorization
