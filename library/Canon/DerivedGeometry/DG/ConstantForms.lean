import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.DG.SemifreeOperators
import Canon.Lemmas.DerivedGeometry.DG.MultilinearBaseChange
import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Semifree modules as objects of the family of modules

A tuple of semifree modules over `R` gives, at every level of the forms, the tuple of base changes
to `R ⊗ Ω(Δⁿ)`, and a map of tuples its base changes.  This is the comparison from the category
of semifree modules with multilinear chain maps to the infinity-category of modules over `R`.

## Main definitions

* `DerivedGeometry.SemifreeTuple.constants X n`: the map `m ↦ m ⊗ 1` to the level `n`;
* `DerivedGeometry.constantFormsFunctor R`: the functor to tuples of semifree modules with forms;
* `DerivedGeometry.constantForms R`: the map `N(SemifreeOperators R) ⟶ Mod R`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreeTuple

variable (X : SemifreeTuple k) (n : SimplexCategoryᵒᵖ)

/-- The underlying tuple of dg modules. -/
noncomputable abbrev toModuleTuple : ModuleTuple.{u} k :=
  ⟨X.alg.1, X.index, fun a => (X.obj a).toDGModule⟩

/-- The map `m ↦ m ⊗ 1` from a tuple to its base change to the forms on a simplex. -/
noncomputable def constants : X.toModuleTuple ⟶ X.level n where
  algHom := (constIncl X.alg.1).app n
  indexHom := 𝟙 X.index
  maps a := MultilinearMap.ofSemilinear ((constIncl X.alg.1).app n).hom X.toModuleTuple.obj a
    (ModuleTuple.fibre_id a) ((X.level n).obj a)
    ((X.obj a).toBaseChange ((constIncl X.alg.1).app n).hom)
    (fun h => (X.obj a).toBaseChange_mem _ h)
    (fun r u => (X.obj a).toBaseChange_smul _ r u)
    (fun u => (X.obj a).toBaseChange_d _ u)

variable {X n}

/-- A map out of a level preceded by the constants. -/
lemma constants_comp_maps {Z : ModuleTuple.{u} k} (g : X.level n ⟶ Z) (j : Fin Z.index.card)
    (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    ((X.constants n ≫ g).maps j).toFun x =
      (g.maps j).toFun (baseChangeElements X.obj ((constIncl X.alg.1).app n).hom x) := by
  change ((crossing _ _ _).negOnePow : ℤ) • (g.maps j).toFun _ = _
  rw [show crossing (X.constants n).indexHom _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one, one_smul]
  refine (g.maps j).congr' fun a _ => DGModule.Homog.ext ?_ rfl
  change ∑ b ∈ fibre (𝟙 X.index : X.index ⟶ X.index) a, (x b).degree = _
  exact (Finset.sum_congr (ModuleTuple.fibre_id (n := X.index) a) fun _ _ => rfl).trans
    (Finset.sum_singleton (fun b => (x b).degree) a)

/-- A map out of a level is known on the constants. -/
lemma hom_ext_constants {Z : ModuleTuple.{u} k} {g h : X.level n ⟶ Z}
    (hA : g.algHom = h.algHom) (hI : g.indexHom = h.indexHom)
    (e : X.constants n ≫ g = X.constants n ≫ h) : g = h := by
  refine X.hom_ext_gen hA hI fun j i => ?_
  have hgen := baseChangeElements_genTuple X.obj ((constIncl X.alg.1).app n).hom i
  refine (congrArg (g.maps j).toFun hgen.symm).trans (((constants_comp_maps g j _).symm.trans
    ?_).trans ((constants_comp_maps h j _).trans (congrArg (h.maps j).toFun hgen)))
  rw [e]

/-- The constants are compatible with the restrictions along maps of simplices. -/
lemma constants_levelMap {n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') :
    X.constants n ≫ X.levelMap f = X.constants n' := by
  refine ModuleTuple.Hom.ext (InducedCategory.hom_ext (X.constIncl_comp f))
    (Category.id_comp _) fun j x => ?_
  refine (constants_comp_maps (X.levelMap f) j x).trans (Finsupp.ext fun i => ?_)
  exact congrArg (fun q : X.alg.1.obj ⟶ ((tensorForms X.alg.1).obj n').obj =>
    q.toAlgHom ((show (X.obj j).basis →₀ _ from (x j).val) i)) (X.constIncl_comp f)

end SemifreeTuple

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A tuple of semifree modules over `R`, as a tuple over a semifree algebra. -/
abbrev SemifreeOperators.toTuple (X : SemifreeOperators R.1) : SemifreeTuple k :=
  ⟨R, X.index, X.obj⟩

open SemifreeTuple

variable {X Y Z : SemifreeOperators R.1} (F : X ⟶ Y)

/-- A map of tuples of semifree modules has an extension to each level of the forms. -/
lemma exists_levelExtension (n : SimplexCategoryᵒᵖ) :
    ∃ G : X.toTuple.level n ⟶ Y.toTuple.level n, G.algHom = 𝟙 _ ∧ G.indexHom = F.1.indexHom ∧
      X.toTuple.constants n ≫ G = F.1 ≫ Y.toTuple.constants n := by
  let c := ((constIncl R.1).app n).hom
  have hsq : c ≫ 𝟙 _ = F.1.algHom.hom ≫ c :=
    (Category.comp_id _).trans ((Category.id_comp c).symm.trans
      (congrArg (fun (q : R.1.obj ⟶ R.1.obj) => q ≫ c)
        (congrArg InducedCategory.Hom.hom F.2).symm))
  choose g hg using fun j => exists_baseChangeMultilinearMap (φ' := 𝟙 _) X.obj hsq (F.1.maps j)
  let G : X.toTuple.level n ⟶ Y.toTuple.level n := ⟨𝟙 _, F.1.indexHom, g⟩
  refine ⟨G, rfl, rfl, ModuleTuple.Hom.ext ?_ ?_ fun j x => ?_⟩
  · exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (fun q : R.1 ⟶ R.1 => q ≫ (constIncl R.1).app n) F.2.symm))
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  refine (constants_comp_maps G j x).trans ?_
  refine (hg j x).trans ?_
  change _ = ((crossing F.1.indexHom _ _).negOnePow : ℤ) •
    (Y.obj j).toBaseChange c ((F.1.maps j).toFun x)
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · rfl
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ e, e ∈ fibre (F.1.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
      F.1.indexHom e = some j := fun e he => by
    have he' : (F.1.indexHom e).bind some = some j := mem_fibre.1 he
    rwa [Option.bind_fun_some] at he'
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- The extension of a map of tuples of semifree modules to a level of the forms. -/
noncomputable def levelExtension (n : SimplexCategoryᵒᵖ) :
    X.toTuple.level n ⟶ Y.toTuple.level n :=
  Classical.choose (exists_levelExtension F n)

lemma levelExtension_algHom (n : SimplexCategoryᵒᵖ) : (levelExtension F n).algHom = 𝟙 _ :=
  (Classical.choose_spec (exists_levelExtension F n)).1

lemma levelExtension_indexHom (n : SimplexCategoryᵒᵖ) :
    (levelExtension F n).indexHom = F.1.indexHom :=
  (Classical.choose_spec (exists_levelExtension F n)).2.1

/-- The extension commutes with the constants; that determines it. -/
@[reassoc]
lemma constants_levelExtension (n : SimplexCategoryᵒᵖ) :
    X.toTuple.constants n ≫ levelExtension F n = F.1 ≫ Y.toTuple.constants n :=
  (Classical.choose_spec (exists_levelExtension F n)).2.2

variable (R) in
/-- The functor that takes a tuple of semifree modules over `R` to its base changes to the forms on
all simplices, and a map to its base changes. -/
noncomputable def constantFormsFunctor : SemifreeOperators R.1 ⥤ (moduleTuples k).Obj where
  obj X := X.toTuple
  map {X Y} F := ⟨{
      app := levelExtension F
      naturality := fun n n' f => by
        refine hom_ext_constants ?_ ?_ ?_
        · exact ((congrArg ((tensorForms R.1).map f ≫ ·) (levelExtension_algHom F n')).trans
            (Category.comp_id _)).trans ((congrArg (· ≫ (tensorForms R.1).map f)
              (levelExtension_algHom F n)).trans (Category.id_comp _)).symm
        · exact ((congrArg (𝟙 X.index ≫ ·) (levelExtension_indexHom F n')).trans
            (Category.id_comp _)).trans ((congrArg (· ≫ 𝟙 Y.index)
              (levelExtension_indexHom F n)).trans (Category.comp_id _)).symm
        · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ levelExtension F n')
            (constants_levelMap f)).trans (constants_levelExtension F n'))).trans
            (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.toTuple.levelMap f)
              (constants_levelExtension F n)).trans ((Category.assoc _ _ _).trans
                (congrArg (F.1 ≫ ·) (constants_levelMap f))))).symm) },
    fun n θ => (congrArg ((formsIncl R.1).app n ≫ ·) (levelExtension_algHom F n)).trans
      (Category.comp_id _)⟩
  map_id X := Subtype.ext <| NatTrans.ext <| funext fun n => by
    refine hom_ext_constants (levelExtension_algHom _ n) (levelExtension_indexHom _ n) ?_
    refine (constants_levelExtension _ n).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  map_comp {X Y Z} F G := Subtype.ext <| NatTrans.ext <| funext fun n => by
    show levelExtension (F ≫ G) n = levelExtension F n ≫ levelExtension G n
    refine hom_ext_constants ((levelExtension_algHom (F ≫ G) n).trans ?_)
      ((levelExtension_indexHom (F ≫ G) n).trans ?_)
      ((constants_levelExtension (F ≫ G) n).trans ?_)
    · exact ((congrArg₂ (· ≫ ·) (levelExtension_algHom F n) (levelExtension_algHom G n)).trans
        (Category.id_comp _)).symm
    · exact (congrArg₂ (· ≫ ·) (levelExtension_indexHom F n) (levelExtension_indexHom G n)).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (F.1 ≫ ·)
        (constants_levelExtension G n).symm).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ levelExtension G n) (constants_levelExtension F n).symm).trans
            (Category.assoc _ _ _))))

/-- The image of a chain of tuples lies over the algebra `R`. -/
theorem constantFormsFunctor_toAlgebra (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (nerveMap (constantFormsFunctor R) ≫ CoherentNerve.ofNerve (moduleTuples k).Obj) ≫
      moduleFamilyToAlgebra k = SSet.const (algebraVertex R) := by
  ext d x
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext e σ
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  exact levelExtension_algHom _ n

/-- The modules over `R` presented by semifree ones: a chain of tuples of semifree modules and
multilinear chain maps goes to its base changes to the forms on all simplices.  As with `Mod`, a
default value over ground rings that do not contain `ℚ`.

See more: standard textbooks
Convention: the modules are those of the family, presented by semifree modules and their polynomial forms. -/
noncomputable def constantForms (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    nerve (SemifreeOperators R.1) ⟶ (Mod (algebraVertex R) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (nerveMap (constantFormsFunctor R) ≫ CoherentNerve.ofNerve _)
    (InfinityCat.range_le_fibre _ _ _ (constantFormsFunctor_toAlgebra R))

end DerivedGeometry
