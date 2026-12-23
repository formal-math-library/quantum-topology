import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.DerivedGeometry.DGModule.SemilinearMaps

/-!
# Semifree modules over varying semifree algebras as objects of the family of modules

A semifree algebra with a semifree module is a tuple with one position, and a semilinear map of
such pairs is a map of tuples; so pairs map functorially to the simplicial category of tuples.

## Main definitions

* `DerivedGeometry.SemifreePair k`: the category of pairs;
* `DerivedGeometry.SemifreePair.toTuples k`: the functor to semifree tuples.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- A semifree algebra with a semifree module over it. -/
structure SemifreePair where
  /-- The algebra. -/
  alg : {R : CommDGAlgCat.{u} k // IsSemifree R}
  /-- The module. -/
  module : SemifreeModule alg.1.obj

namespace SemifreePair

/-- The pair with the algebra forgotten to be semifree and commutative. -/
abbrev toSemifreeOver (X : SemifreePair k) : SemifreeOver.{u} k :=
  ⟨X.alg.1.obj, X.module⟩

noncomputable instance : Category.{u} (SemifreePair k) where
  Hom X Y := X.toSemifreeOver ⟶ Y.toSemifreeOver
  id X := 𝟙 X.toSemifreeOver
  comp f g := f ≫ g

/-- A pair as a tuple with one position. -/
abbrev tuple (X : SemifreePair k) : SemifreeTuple k :=
  ⟨X.alg, FinPtd.of 1, fun _ => X.module⟩

variable {X Y Z : SemifreePair k}

/-- The map of algebras of a map of pairs. -/
abbrev algMap (f : X ⟶ Y) : X.alg.1 ⟶ Y.alg.1 :=
  InducedCategory.homMk (DGModuleOver.Hom.algHom f)

/-- A map of pairs as a map of the operator category. -/
noncomputable def tupleHom (f : X ⟶ Y) : X.tuple.toModuleTuple ⟶ Y.tuple.toModuleTuple where
  algHom := algMap f
  indexHom := 𝟙 (FinPtd.of 1)
  maps a := MultilinearMap.ofSemilinear (algMap f).hom X.tuple.toModuleTuple.obj a
    (ModuleTuple.fibre_id a) Y.module.toDGModule
    (AddMonoidHom.mk' (DGModuleOver.Hom.apply f) (DGModuleOver.Hom.apply_add f))
    (fun h => DGModuleOver.Hom.apply_mem f h) (DGModuleOver.Hom.apply_smul f)
    (DGModuleOver.Hom.apply_d f)

theorem tupleHom_toFun (f : X ⟶ Y) (a : Fin 1)
    (x : ∀ b, (X.tuple.toModuleTuple.obj b).Homog) :
    ((tupleHom f).maps a).toFun x = DGModuleOver.Hom.apply f (x a).val := rfl

theorem tupleHom_id : tupleHom (𝟙 X) = 𝟙 X.tuple.toModuleTuple :=
  ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl

theorem tupleHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : tupleHom (f ≫ g) = tupleHom f ≫ tupleHom g := by
  refine ModuleTuple.Hom.ext rfl (Category.comp_id _).symm fun a x => ?_
  change DGModuleOver.Hom.apply g (DGModuleOver.Hom.apply f (x a).val) =
    ((crossing _ _ _).negOnePow : ℤ) • DGModuleOver.Hom.apply g (DGModuleOver.Hom.apply f (x a).val)
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro b - c - ⟨hbc, -⟩
  exact absurd hbc (not_lt.2 (le_of_eq (Subsingleton.elim (α := Fin 1) c b)))

variable (k) in
/-- The functor from pairs to semifree tuples. -/
noncomputable def toTuples : SemifreePair k ⥤ SemifreeTuples k where
  obj X := X.tuple
  map f := InducedCategory.homMk (tupleHom f)
  map_id _ := InducedCategory.hom_ext tupleHom_id
  map_comp f g := InducedCategory.hom_ext (tupleHom_comp f g)

end SemifreePair

end DerivedGeometry
