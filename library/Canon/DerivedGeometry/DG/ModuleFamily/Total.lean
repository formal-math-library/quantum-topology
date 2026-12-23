import Canon.DerivedGeometry.DG.Algebra
import Canon.DerivedGeometry.DG.OperatorCategory
import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.InfinityCat.CoCartesian

/-!
# The total space of the family of dg modules

A semifree algebra `R` and finitely many semifree `R`-modules `M₁, …, Mₚ` give, for every
simplex `Δⁿ`, the algebra `R ⊗ Ω(Δⁿ)` and the base changes of the modules to it, `Ω` being the
polynomial forms.  An `m`-simplex of maps from one such tuple to another is a family of maps of
the operator category of dg modules, natural in the simplices of `Δᵐ`, whose algebra part fixes
the forms.  The coherent nerve of this simplicial category is the total space of the family.

## Main definitions

* `DerivedGeometry.SemifreeTuple k`: an algebra with a tuple of modules;
* `DerivedGeometry.moduleTuples k`: the simplicial category;
* `DerivedGeometry.moduleFamily k`: its coherent nerve.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A semifree algebra with a finite tuple of semifree modules over it. -/
structure SemifreeTuple (k : Type u) [CommRing k] where
  /-- The algebra. -/
  alg : {R : CommDGAlgCat.{u} k // IsSemifree R}
  /-- The pointed finite set of positions. -/
  index : FinPtd.{u}
  /-- The modules. -/
  obj : Fin index.card → SemifreeModule alg.1.obj

namespace SemifreeTuple

variable (X : SemifreeTuple k)

/-- The algebra `R ⊗ Ω(Δⁿ)` with the base changes of the modules. -/
noncomputable def level (n : SimplexCategoryᵒᵖ) : ModuleTuple.{u} k where
  alg := (tensorForms X.alg.1).obj n
  index := X.index
  obj a := ((X.obj a).baseChange ((constIncl X.alg.1).app n).hom).toDGModule

lemma constIncl_map {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') (r : X.alg.1.obj.carrier) :
    ((tensorForms X.alg.1).map f).hom.toAlgHom (((constIncl X.alg.1).app n).hom.toAlgHom r) =
      ((constIncl X.alg.1).app n').hom.toAlgHom r :=
  (congrArg (fun g : X.alg.1 ⟶ (tensorForms X.alg.1).obj n' => g.hom.toAlgHom r)
    ((constIncl X.alg.1).naturality f)).symm

lemma constIncl_comp {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') :
    ((constIncl X.alg.1).app n).hom ≫ ((tensorForms X.alg.1).map f).hom =
      ((constIncl X.alg.1).app n').hom :=
  DGAlgCat.Hom.ext (AlgHom.ext (X.constIncl_map f))

/-- The pullback along a map of simplices, as a map of the operator category. -/
noncomputable def levelMap {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') :
    X.level n ⟶ X.level n' where
  algHom := (tensorForms X.alg.1).map f
  indexHom := 𝟙 X.index
  maps a := MultilinearMap.ofSemilinear ((tensorForms X.alg.1).map f).hom (X.level n).obj a
    (ModuleTuple.fibre_id a) ((X.level n').obj a)
    ((X.obj a).baseChangeMap ((constIncl X.alg.1).app n).hom ((constIncl X.alg.1).app n').hom
      ((tensorForms X.alg.1).map f).hom)
    (fun h => SemifreeModule.baseChangeMap_mem _ _ h)
    (fun r u => SemifreeModule.baseChangeMap_smul _ _ r u)
    (fun u => SemifreeModule.baseChangeMap_d _ _ (X.constIncl_comp f) u)

lemma levelMap_id (n : SimplexCategoryᵒᵖ) : X.levelMap (𝟙 n) = 𝟙 (X.level n) := by
  refine ModuleTuple.Hom.ext ((tensorForms X.alg.1).map_id n) rfl fun a x => ?_
  change (X.obj a).baseChangeMap _ _ ((tensorForms X.alg.1).map (𝟙 n)).hom (x a).val = (x a).val
  rw [(tensorForms X.alg.1).map_id]
  exact SemifreeModule.baseChangeMap_id _ _

lemma levelMap_comp {n n' n'' : SimplexCategoryᵒᵖ} (f : n ⟶ n') (g : n' ⟶ n'') :
    X.levelMap (f ≫ g) = X.levelMap f ≫ X.levelMap g := by
  refine ModuleTuple.Hom.ext ((tensorForms X.alg.1).map_comp f g)
    (Category.comp_id _).symm fun a x => ?_
  change (X.obj a).baseChangeMap _ _ ((tensorForms X.alg.1).map (f ≫ g)).hom (x a).val =
    (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) •
      (X.obj a).baseChangeMap _ _ ((tensorForms X.alg.1).map g).hom
        ((X.obj a).baseChangeMap _ _ ((tensorForms X.alg.1).map f).hom (x a).val)
  rw [Koszul.crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · rw [(tensorForms X.alg.1).map_comp]
    exact SemifreeModule.baseChangeMap_comp _ _ _ _ _
  · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : c = i' := Option.some_injective _ hi'
    exact lt_asymm hbc h

/-- The simplicial object `n ↦ (R ⊗ Ω(Δⁿ); base changes of the modules)`. -/
noncomputable def forms : SimplicialObject (ModuleTuple.{u} k) where
  obj := X.level
  map := X.levelMap
  map_id := X.levelMap_id
  map_comp := X.levelMap_comp

@[simp] lemma forms_map_algHom {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') :
    (X.forms.map f).algHom = (tensorForms X.alg.1).map f := rfl

@[simp] lemma forms_map_indexHom {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') :
    (X.forms.map f).indexHom = 𝟙 X.index := rfl

end SemifreeTuple

variable (X Y : SemifreeTuple k)

/-- The algebra part of a simplex of maps of tuples. -/
noncomputable def algebraPart :
    SimplicialCategory.sHom X.forms Y.forms ⟶
      SimplicialCategory.sHom (tensorForms X.alg.1) (tensorForms Y.alg.1) where
  app d := ↾fun F =>
    { app := fun n θ => (F.app n θ).algHom
      naturality := fun f θ => congrArg ModuleTuple.Hom.algHom (F.naturality f θ) }
  naturality _ _ _ := rfl

/-- The simplices of maps of tuples whose algebra part fixes the forms. -/
noncomputable def tupleMaps : (SimplicialCategory.sHom X.forms Y.forms).Subcomplex :=
  (mapsUnderForms X.alg.1 Y.alg.1).preimage (algebraPart X Y)

variable (k)

/-- The simplicial category of semifree algebras with tuples of semifree modules: an object is
`(R; M₁, …, Mₚ)`, and an `m`-simplex of maps to `(S; N₁, …, N_q)` is a map of algebras
`R → S ⊗ Ω(Δᵐ)`, a pointed map `α` of positions and, for each `j`, a semilinear multilinear
chain map from the `Mᵢ` with `α i = j` to `N_j ⊗ Ω(Δᵐ)`.  For each algebra it restricts to the
category of operators of the simplicial coloured operad of semifree modules over it.

See more: standard textbooks
See more: lurie-ha p.176
Convention: the mapping spaces are the natural families of maps with polynomial forms as coefficients, fixing the forms; all positions of a tuple share one algebra and one map of algebras, so that the algebra varies along the category of operators. -/
noncomputable def moduleTuples :
    SimplicialSubcategory (SimplicialObject (ModuleTuple.{u} k)) (SemifreeTuple k) where
  obj X := X.forms
  hom X Y := tupleMaps X Y
  id_mem X := (semifreeAlgebras k).id_mem X.alg
  comp_mem {X Y Z d a b} ha hb :=
    (semifreeAlgebras k).comp_mem (x := X.alg) (y := Y.alg) (z := Z.alg) ha hb

/-- The total space of the family of modules: the homotopy coherent nerve of the simplicial
category of semifree algebras with finite tuples of semifree modules, an `m`-simplex of maps
being a family of semilinear multilinear maps into `N ⊗ Ω(Δᵐ)`.  The source's ground ring contains
`ℚ`; over other rings the same nerve is a default value, nothing is claimed.

See more: standard textbooks
Convention: the model of all, not only connective, modules over connective commutative dg algebras for a ground ring containing ℚ; no such hypothesis is needed to define it. -/
noncomputable def moduleFamily : SSet.{u + 1} :=
  SimplicialNerve (moduleTuples k).Obj

end DerivedGeometry
