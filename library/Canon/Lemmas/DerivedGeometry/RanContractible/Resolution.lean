import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.RanContractible.Points

/-!
# A strictly functorial semifree resolution of ordinary algebras

Over a `ℚ`-algebra the semifree resolution of a commutative algebra in degree zero is a functor of
the algebra, with values in the simplicial category of semifree algebras; so it gives a map from
the nerve of ordinary algebras to the infinity-category of commutative dg algebras.

## Main definitions

* `CommDGAlgCat.ofAlgebraFunctor`: algebras in degree zero, as a functor.
* `DerivedGeometry.RanContractible.resolution`: the resolution, as a functor.
* `DerivedGeometry.RanContractible.augmentation`: the map to the algebra in degree zero, a
  surjection with acyclic kernel.
* `DerivedGeometry.RanContractible.resolutionPoints`: the map `nerve (Algebras k) ⟶ DGAlgebra k`.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace CommDGAlgCat

variable (k : Type u) [CommRing k]

/-- A map of algebras, with values in the cycles of degree zero of its target placed in degree
zero. -/
def toZeroCyclesOfAlgebra {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) : A →ₐ[k] zeroCycles (ofAlgebra k B) :=
  f.codRestrict _ fun _ => ⟨mem_degreeZeroDeg_zero _, rfl⟩

/-- Commutative algebras in degree zero, as a functor. -/
def ofAlgebraFunctor : CommAlgCat.{u} k ⥤ CommDGAlgCat.{u} k where
  obj A := ofAlgebra k A
  map f := ofZeroCyclesHom (toZeroCyclesOfAlgebra k f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

end CommDGAlgCat

namespace DerivedGeometry.RanContractible

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- An ordinary algebra, as a dg algebra in degree zero. -/
@[reducible] def discreteDG (A : Algebras k) : CommDGAlgCat.{u} k :=
  (CommDGAlgCat.ofAlgebraFunctor k).obj A.obj

omit [Algebra ℚ k] in
/-- An algebra in degree zero is connective. -/
theorem eq_zero_of_mem_discreteDG (A : Algebras k) (m : ℤ) (hm : m < 0)
    (a : (discreteDG A).obj.carrier) (ha : a ∈ (discreteDG A).obj.deg m) : a = 0 :=
  CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := A.obj) hm.ne ha

/-- The resolution of an algebra, as an object of the simplicial category of semifree algebras. -/
def resolutionObj (A : Algebras k) : (semifreeAlgebras k).Obj :=
  ⟨semifreeResolution (discreteDG A), isSemifree_semifreeResolution _⟩

/-- The map of resolutions of a map of algebras. -/
def resolutionHom {A B : Algebras k} (f : A ⟶ B) : resolutionObj A ⟶ resolutionObj B :=
  homOfMap (resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map f.hom))

/-- The map of resolutions preserves identities. -/
theorem resolutionHom_id (A : Algebras k) : resolutionHom (𝟙 A) = 𝟙 (resolutionObj A) := by
  have e : resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map (𝟙 A : A ⟶ A).hom) = 𝟙 _ :=
    (congrArg resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map_id A.obj)).trans
      (resolutionMap_id (discreteDG A))
  exact (congrArg (homOfMap (X := resolutionObj A) (Y := resolutionObj A)) e).trans homOfMap_id

/-- The map of resolutions preserves composition. -/
theorem resolutionHom_comp {A B C : Algebras k} (f : A ⟶ B) (g : B ⟶ C) :
    resolutionHom (f ≫ g) = resolutionHom f ≫ resolutionHom g := by
  have e : resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map (f ≫ g).hom) =
      resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map f.hom) ≫
        resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map g.hom) :=
    (congrArg resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map_comp f.hom g.hom)).trans
      (resolutionMap_comp _ _)
  exact (congrArg (homOfMap (X := resolutionObj A) (Y := resolutionObj C)) e).trans
    (homOfMap_comp (X := resolutionObj A) (Y := resolutionObj B) (Z := resolutionObj C) _ _)

variable (k) in
/-- The semifree resolution, as a functor to the simplicial category of semifree algebras. -/
def resolution : Algebras k ⥤ (semifreeAlgebras k).Obj where
  obj := resolutionObj
  map := resolutionHom
  map_id := resolutionHom_id
  map_comp := resolutionHom_comp

/-- The map from the resolution to the algebra. -/
def augmentation (A : Algebras k) : (resolutionObj A).1 ⟶ discreteDG A :=
  resolutionProj _

/-- The augmentations are natural. -/
theorem augmentation_naturality {A B : Algebras k} (f : A ⟶ B) :
    resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map f.hom) ≫ augmentation B =
      augmentation A ≫ (CommDGAlgCat.ofAlgebraFunctor k).map f.hom :=
  resolutionMap_proj _

/-- The augmentation is surjective. -/
theorem surjective_augmentation (A : Algebras k) :
    Function.Surjective (augmentation A).hom.toAlgHom :=
  surjective_resolutionProj _ (eq_zero_of_mem_discreteDG A)

/-- The kernel of the augmentation is acyclic. -/
theorem augmentation_exists_primitive (A : Algebras k) (a : (resolutionObj A).1.obj.carrier)
    (ha : (augmentation A).hom.toAlgHom a = 0)
    (hda : (resolutionObj A).1.obj.d a = 0) :
    ∃ c, (augmentation A).hom.toAlgHom c = 0 ∧ (resolutionObj A).1.obj.d c = a :=
  resolutionProj_exists_primitive _ a ha hda

variable (k) in
/-- The resolution, as a map from the nerve of ordinary algebras to the infinity-category of
commutative dg algebras. -/
def resolutionPoints : nerve (Algebras k) ⟶ DGAlgebra k :=
  nerveMap (resolution k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj

end DerivedGeometry.RanContractible

end
