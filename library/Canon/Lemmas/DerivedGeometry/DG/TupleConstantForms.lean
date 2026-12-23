import Canon.DerivedGeometry.DG.ConstantForms

/-!
# Maps of semifree tuples over varying algebras as edges of the family of modules

A map of tuples of semifree modules over a map of semifree algebras extends uniquely to the levels
of the polynomial forms, compatibly with the constants.  So the category of semifree tuples with
the maps of the operator category maps to the simplicial category of tuples, functorially in the
algebra.

## Main definitions

* `DerivedGeometry.SemifreeTuples k`: semifree tuples with the maps of the operator category;
* `DerivedGeometry.tupleConstantForms k`: the functor to the simplicial category of tuples, over
  `DerivedGeometry.algebraConstantForms k` by `DerivedGeometry.tupleConstantForms_toAlgebra`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- Semifree tuples with all maps of the operator category between them. -/
abbrev SemifreeTuples : Type (u + 1) :=
  InducedCategory (ModuleTuple.{u} k) (SemifreeTuple.toModuleTuple (k := k))

open SemifreeTuple

variable {X Y Z : SemifreeTuple k} (F : X.toModuleTuple ⟶ Y.toModuleTuple)

/-- A map of semifree tuples has an extension to each level of the forms. -/
lemma exists_tupleExtension (n : SimplexCategoryᵒᵖ) :
    ∃ G : X.level n ⟶ Y.level n, G.algHom = formsMap F.algHom n ∧
      G.indexHom = F.indexHom ∧ X.constants n ≫ G = F ≫ Y.constants n := by
  choose g hg using fun j => exists_baseChangeMultilinearMap (φ' := (formsMap F.algHom n).hom)
    X.obj (congrArg InducedCategory.Hom.hom (constIncl_formsMap F.algHom n)) (F.maps j)
  let G : X.level n ⟶ Y.level n := ⟨formsMap F.algHom n, F.indexHom, g⟩
  refine ⟨G, rfl, rfl, ModuleTuple.Hom.ext (constIncl_formsMap F.algHom n)
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => ?_⟩
  refine (constants_comp_maps G j x).trans ?_
  refine (hg j x).trans ?_
  change _ = ((crossing F.indexHom _ _).negOnePow : ℤ) •
    (Y.obj j).toBaseChange ((constIncl Y.alg.1).app n).hom ((F.maps j).toFun x)
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ e, e ∈ fibre (F.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
      F.indexHom e = some j := fun e he => by
    have he' : (F.indexHom e).bind some = some j := mem_fibre.1 he
    rwa [Option.bind_fun_some] at he'
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- The extension of a map of semifree tuples to a level of the forms. -/
noncomputable def tupleExtension (n : SimplexCategoryᵒᵖ) : X.level n ⟶ Y.level n :=
  Classical.choose (exists_tupleExtension F n)

lemma tupleExtension_algHom (n : SimplexCategoryᵒᵖ) :
    (tupleExtension F n).algHom = formsMap F.algHom n :=
  (Classical.choose_spec (exists_tupleExtension F n)).1

lemma tupleExtension_indexHom (n : SimplexCategoryᵒᵖ) :
    (tupleExtension F n).indexHom = F.indexHom :=
  (Classical.choose_spec (exists_tupleExtension F n)).2.1

/-- The extension commutes with the constants; that determines it. -/
@[reassoc]
lemma constants_tupleExtension (n : SimplexCategoryᵒᵖ) :
    X.constants n ≫ tupleExtension F n = F ≫ Y.constants n :=
  (Classical.choose_spec (exists_tupleExtension F n)).2.2

lemma formsMap_id (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (n : SimplexCategoryᵒᵖ) :
    formsMap (𝟙 R.1) n = 𝟙 ((tensorForms R.1).obj n) :=
  CommDGAlgCat.tensorMap_id

lemma formsMap_comp {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    (ψ : S.1 ⟶ T.1) (n : SimplexCategoryᵒᵖ) :
    formsMap (φ ≫ ψ) n = formsMap φ n ≫ formsMap ψ n := by
  show CommDGAlgCat.tensorMap (φ ≫ ψ) (𝟙 _) =
    CommDGAlgCat.tensorMap φ (𝟙 _) ≫ CommDGAlgCat.tensorMap ψ (𝟙 _)
  rw [← CommDGAlgCat.tensorMap_comp, Category.comp_id]

lemma tupleExtension_id (n : SimplexCategoryᵒᵖ) :
    tupleExtension (𝟙 X.toModuleTuple) n = 𝟙 (X.level n) :=
  hom_ext_constants ((tupleExtension_algHom _ n).trans (formsMap_id X.alg n))
    (tupleExtension_indexHom _ n)
    ((constants_tupleExtension _ n).trans ((Category.id_comp _).trans (Category.comp_id _).symm))

lemma tupleExtension_comp (G : Y.toModuleTuple ⟶ Z.toModuleTuple) (n : SimplexCategoryᵒᵖ) :
    tupleExtension (F ≫ G) n = tupleExtension F n ≫ tupleExtension G n := by
  refine hom_ext_constants ((tupleExtension_algHom (F ≫ G) n).trans ?_)
    ((tupleExtension_indexHom (F ≫ G) n).trans ?_)
    ((constants_tupleExtension (F ≫ G) n).trans ?_)
  · exact (formsMap_comp F.algHom G.algHom n).trans
      (congrArg₂ (· ≫ ·) (tupleExtension_algHom F n) (tupleExtension_algHom G n)).symm
  · exact (congrArg₂ (· ≫ ·) (tupleExtension_indexHom F n) (tupleExtension_indexHom G n)).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (F ≫ ·)
      (constants_tupleExtension G n).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ tupleExtension G n) (constants_tupleExtension F n).symm).trans
          (Category.assoc _ _ _))))

lemma tupleExtension_levelMap {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') :
    X.levelMap f ≫ tupleExtension F n' = tupleExtension F n ≫ Y.levelMap f := by
  refine hom_ext_constants ?_ ?_ ?_
  · exact ((congrArg ((tensorForms X.alg.1).map f ≫ ·) (tupleExtension_algHom F n')).trans
      (formsMap_naturality F.algHom f)).trans
        (congrArg (· ≫ (tensorForms Y.alg.1).map f) (tupleExtension_algHom F n)).symm
  · exact ((congrArg (𝟙 X.index ≫ ·) (tupleExtension_indexHom F n')).trans
      (Category.id_comp _)).trans ((congrArg (· ≫ 𝟙 Y.index)
        (tupleExtension_indexHom F n)).trans (Category.comp_id _)).symm
  · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ tupleExtension F n')
      (constants_levelMap f)).trans (constants_tupleExtension F n'))).trans
      (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.levelMap f)
        (constants_tupleExtension F n)).trans ((Category.assoc _ _ _).trans
          (congrArg (F ≫ ·) (constants_levelMap f))))).symm)

variable (k) in
/-- The functor that takes a semifree tuple to itself and a map, over any map of algebras, to its
extensions to the forms on all simplices. -/
noncomputable def tupleConstantForms : SemifreeTuples k ⥤ (moduleTuples k).Obj where
  obj X := X
  map {X _} F := ⟨{
      app := tupleExtension F.hom
      naturality := fun _ _ f => tupleExtension_levelMap F.hom f },
    fun n _ => (congrArg ((formsIncl X.alg.1).app n ≫ ·) (tupleExtension_algHom F.hom n)).trans
      (formsIncl_formsMap F.hom.algHom n)⟩
  map_id _ := Subtype.ext <| NatTrans.ext <| funext fun n => tupleExtension_id n
  map_comp F G := Subtype.ext <| NatTrans.ext <| funext fun n => tupleExtension_comp F.hom G.hom n

variable (k) in
/-- Semifree algebras with all maps of dg algebras between them. -/
abbrev SemifreeAlgebraMaps : Type (u + 1) :=
  InducedCategory (CommDGAlgCat.{u} k) (Subtype.val (p := fun R : CommDGAlgCat.{u} k => IsSemifree R))

variable (k) in
/-- The functor that extends a map of semifree algebras over the forms. -/
noncomputable def algebraConstantForms : SemifreeAlgebraMaps k ⥤ (semifreeAlgebras k).Obj where
  obj R := R
  map φ := algebraMapHom φ.hom
  map_id R := Subtype.ext <| NatTrans.ext <| funext fun n => formsMap_id R n
  map_comp φ ψ := Subtype.ext <| NatTrans.ext <| funext fun n => formsMap_comp φ.hom ψ.hom n

variable (k) in
/-- The algebra of a semifree tuple. -/
def SemifreeTuples.toAlgebra : SemifreeTuples k ⥤ SemifreeAlgebraMaps k where
  obj X := X.alg
  map F := InducedCategory.homMk F.hom.algHom

/-- The extension of maps of tuples lies over that of their maps of algebras. -/
theorem tupleConstantForms_toAlgebra :
    (nerveMap (tupleConstantForms k) ≫ CoherentNerve.ofNerve (moduleTuples k).Obj) ≫
      moduleFamilyToAlgebra k =
    nerveMap (SemifreeTuples.toAlgebra k ⋙ algebraConstantForms k) ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj := by
  ext d x
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext e σ
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  exact tupleExtension_algHom _ n

end DerivedGeometry
