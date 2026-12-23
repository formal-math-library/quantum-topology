import Canon.Lemmas.DerivedGeometry.DGModule.MappingEquiv
import Canon.Lemmas.DerivedGeometry.RanContractible.BaseChangeSection
import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientMaps
import Canon.Lemmas.InfinityCat.RelativeNerveArrows
import Mathlib.CategoryTheory.Category.ULift

/-!
# Maps between base changes as arrows between two sections

Along a family of semifree algebras the simplicial sets of maps between the base changes of two
complexes over the ground ring are strict arrows between the two base change sections, so their
relative nerve gives a cylinder in the family of modules.

## Main definitions

* `DerivedGeometry.RanContractible.semifreeFamily`: the family, in semifree algebras.
* `DerivedGeometry.RanContractible.mapDiagram`: the simplicial sets of maps.
* `DerivedGeometry.RanContractible.mapArrows`: the strict arrows.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory

noncomputable section

namespace DerivedGeometry.RanContractible

open DGModule (LevelHom levelMod levelHom mapSpace)

variable {k : Type u} [CommRing k] (V W : SemifreeModule (groundAlgebra k).obj)
  {J : Type (u + 1)} [Category.{u} J] (ι : J ⥤ CommDGAlgCat.{u} k)
  (hι : ∀ j, IsSemifree (ι.obj j))

/-- A family of semifree algebras, with values in their simplicial category. -/
def semifreeFamily : J ⥤ (semifreeAlgebras k).Obj where
  obj j := (⟨ι.obj j, hι j⟩ : {A : CommDGAlgCat.{u} k // IsSemifree A})
  map f := homOfMap (ι.map f)
  map_id j := (congrArg homOfMap (ι.map_id j)).trans homOfMap_id
  map_comp f g := (congrArg homOfMap (ι.map_comp f g)).trans (homOfMap_comp _ _)

/-- The simplicial sets of maps between the base changes, with morphisms lifted one universe. -/
def mapDiagram : ULiftHom.{u + 1} J ⥤ SSet.{u + 1} :=
  ULiftHom.down ⋙ (mapFamily V W ι).flip ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (forget AddCommGrpCat.{u}) ⋙
      SSet.uliftFunctor.{u + 1, u}

/-- The base changes of a complex along the family. -/
abbrev baseChangeFamily : ULiftHom.{u + 1} J ⥤ (moduleTuples k).Obj :=
  ULiftHom.down ⋙ semifreeFamily ι hι ⋙ CoherentNerve.underlying (baseChangeFunctor V)

/-- The maps between the base changes to one algebra, among the maps of tuples. -/
def tupleSimplices (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) :
    (mapSpace (coefficients V R.1) (coefficients W R.1) ⋙ forget AddCommGrpCat.{u} : SSet.{u}) ⟶
      sHom (C := (moduleTuples k).Obj) (coefficientTuple V R) (coefficientTuple W R) :=
  (mapSpaceIso (R := R) (coefficients V R.1) (coefficients W R.1)).inv ≫
    (semifreeModulesIncl R).map (coefficients V R.1) (coefficients W R.1)

/-- The algebra part of such a simplex is constant at the identity. -/
theorem tupleSimplices_algHom (R : {A : CommDGAlgCat.{u} k // IsSemifree A})
    {d : SimplexCategoryᵒᵖ} (g : LevelHom (coefficients V R.1) (coefficients W R.1) d)
    (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n) :
    (((tupleSimplices V W R).app d g).1.app n θ).algHom = 𝟙 _ :=
  ((((mapSpaceIso (R := R) (coefficients V R.1) (coefficients W R.1)).inv.app d g)).2 n θ).1

/-- The value of such a simplex. -/
theorem tupleSimplices_value (R : {A : CommDGAlgCat.{u} k // IsSemifree A})
    {d : SimplexCategoryᵒᵖ} (g : LevelHom (coefficients V R.1) (coefficients W R.1) d) :
    ((tupleSimplices V W R).app d g).1.app d (𝟙 d) = ofLevelHom g :=
  (ofLevelHom_toMapSimplex _).symm.trans (congrArg ofLevelHom
    (congr($((mapSpaceIso (R := R) (coefficients V R.1) (coefficients W R.1)).inv_hom_id_app d) g)))

variable {V W} in
/-- Pushing a map of base changes commutes with pushing elements. -/
theorem levelPush_changeMap {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}} (f : R.1 ⟶ S.1)
    {d : SimplexCategoryᵒᵖ} (g : LevelHom (coefficients V R.1) (coefficients W R.1) d)
    (x : (levelMod (coefficients V R.1) d).toDGModule.carrier) :
    (changeMap f g).toLinearMap (levelPush V ((tensorFormsHom f).app d) x) =
      levelPush W ((tensorFormsHom f).app d) (g.toLinearMap x) := by
  let σ := (tensorFormsHom f).app d
  suffices (changeMap f g).toLinearMap.toAddMonoidHom.comp (levelPush V σ) =
      (levelPush W σ).comp g.toLinearMap.toAddMonoidHom from DFunLike.congr_fun this x
  refine Finsupp.addHom_ext fun i a => ?_
  have hs : (show (levelMod (coefficients V R.1) d).toDGModule.carrier from Finsupp.single i a) =
      a • ((levelMod (coefficients V R.1) d).gen i).val :=
    ((Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single i) (mul_one a))).symm
  show (changeMap f g).toLinearMap (levelPush V σ
      (show (levelMod (coefficients V R.1) d).toDGModule.carrier from Finsupp.single i a)) =
    levelPush W σ (g.toLinearMap
      (show (levelMod (coefficients V R.1) d).toDGModule.carrier from Finsupp.single i a))
  rw [hs]
  refine (congrArg (changeMap f g).toLinearMap
    ((SemifreeModule.toBaseChange_smul _ σ.hom a _).trans
      (congrArg (σ.hom.toAlgHom a • ·) (levelPush_gen V σ i)))).trans ?_
  refine ((changeMap f g).toLinearMap.map_smul _ _).trans ?_
  refine Eq.trans ?_ (congrArg (levelPush W σ) (g.toLinearMap.map_smul a _)).symm
  exact (congrArg (σ.hom.toAlgHom a • ·) (changeMap_gen f g i)).trans
    (SemifreeModule.toBaseChange_smul _ σ.hom a _).symm

variable {V W} in
/-- The maps of tuples of a map of algebras commute with pushed maps of base changes. -/
theorem coefficientLevelHom_ofLevelHom {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    (f : R.1 ⟶ S.1) {d : SimplexCategoryᵒᵖ}
    (g : LevelHom (coefficients V R.1) (coefficients W R.1) d) :
    coefficientLevelHom (R := R) (S := S) V ((tensorFormsHom f).app d) ≫
        ofLevelHom (changeMap f g) =
      ofLevelHom g ≫ coefficientLevelHom (R := R) (S := S) W ((tensorFormsHom f).app d) := by
  refine ModuleTuple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    rfl fun a z => ?_
  show (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ =
    (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _
  refine congrArg₂ (fun (s : ℤ) w => s • w) rfl ?_
  exact levelPush_changeMap f g (z a).val

/-- The maps between the base changes to an algebra of the family, among the maps of tuples. -/
abbrev familySimplices (j : J) :
    (mapSpace (coefficients V (ι.obj j)) (coefficients W (ι.obj j)) ⋙ forget AddCommGrpCat.{u} :
        SSet.{u}) ⟶
      sHom (C := (moduleTuples k).Obj) (coefficientTuple V ⟨ι.obj j, hι j⟩)
        (coefficientTuple W ⟨ι.obj j, hι j⟩) :=
  tupleSimplices V W ⟨ι.obj j, hι j⟩

/-- **The maps between base changes are strict arrows between the two sections.** -/
def mapArrows : CoherentNerve.StrictArrows (baseChangeFamily V ι hι) (baseChangeFamily W ι hι)
    (mapDiagram V W ι) where
  app i := SSet.uliftFunctor.{u + 1, u}.map (familySimplices V W ι hι (ULiftHom.down.obj i))
  natural {i j} g d x := by
    let f := ι.map (ULiftHom.down.map g)
    let R : {A : CommDGAlgCat.{u} k // IsSemifree A} := ⟨ι.obj (ULiftHom.down.obj i), hι _⟩
    let S : {A : CommDGAlgCat.{u} k // IsSemifree A} := ⟨ι.obj (ULiftHom.down.obj j), hι _⟩
    let y : LevelHom (coefficients V R.1) (coefficients W R.1) d := x.down
    refine Subtype.ext (tupleSimplex_ext (Functor.functorHom_ext fun n θ => ?_) ?_)
    · show ((tensorFormsHom f).app n : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n) ≫
          (((tupleSimplices V W S).app d (changeMap f y)).1.app n θ).algHom =
        (((tupleSimplices V W R).app d y).1.app n θ).algHom ≫ (tensorFormsHom f).app n
      exact (congrArg ((tensorFormsHom f).app n ≫ ·)
        (tupleSimplices_algHom V W S (changeMap f y) n θ)).trans ((Category.comp_id _).trans
          ((Category.id_comp _).symm.trans
            (congrArg (· ≫ (tensorFormsHom f).app n) (tupleSimplices_algHom V W R y n θ)).symm))
    · show coefficientLevelHom (R := R) (S := S) V ((tensorFormsHom f).app d) ≫
          ((tupleSimplices V W S).app d (changeMap f y)).1.app d (𝟙 d) =
        ((tupleSimplices V W R).app d y).1.app d (𝟙 d) ≫
          coefficientLevelHom (R := R) (S := S) W ((tensorFormsHom f).app d)
      refine (congrArg (coefficientLevelHom V _ ≫ ·) (tupleSimplices_value V W S _)).trans
        (Eq.trans (coefficientLevelHom_ofLevelHom (R := R) (S := S) f y)
          (congrArg (· ≫ coefficientLevelHom W _) (tupleSimplices_value V W R y)).symm)

end DerivedGeometry.RanContractible
