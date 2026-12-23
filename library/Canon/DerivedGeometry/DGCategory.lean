import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityCat.ModuleExteriorProduct

/-!
# Complexes of vector spaces and DG categories

The infinity-category `Vect` of complexes over `k` is the fibre over the ground algebra of the
family of modules, with its tensor product.  A DG category is a presentable stable
infinity-category on which `Vect` acts, preserving colimits in each variable.

## Main definitions

* `DerivedGeometry.Vect k`, with `DerivedGeometry.vectProj k` to pointed finite sets.
* `DerivedGeometry.IsDGCategory k s r`: the module `(s, r)` over `Vect` is a DG category.
* `DerivedGeometry.IsDGCategoryByBaseChange R C`: `C` is the DG category of modules over `R`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The ground ring among the semifree algebras. -/
noncomputable abbrev groundSemifree : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩

/-- The symmetric monoidal infinity-category `Vect` of complexes of `k`-modules, given by its total
space over pointed finite sets: the fibre of the family of modules over the ground ring.  Its
objects are the finite tuples of complexes; the infinity-category of single complexes is
`InfinityCat.underlying (vectProj k)`, the fibre over the set with one point besides the base point.

See more: gaitsgory-rozenblyum-vol1 p.53
Convention: given with its tensor product, by the total space over pointed finite sets, the infinity-category being the fibre over one point; unbounded semifree complexes and their multilinear maps with values in polynomial forms are the model; `k` is any ring; if it contains ℚ, this is its derived category. -/
noncomputable abbrev Vect : SSet.{u + 1} :=
  Mod (algebraVertex (groundSemifree k))

/-- The map of `Vect` to pointed finite sets, which gives its tensor product.

See more: gaitsgory-rozenblyum-vol1 p.53 -/
noncomputable abbrev vectProj : (Vect k : SSet.{u + 1}) ⟶ InfinityCat.NFin.{u + 1} :=
  modProj (algebraVertex (groundSemifree k))

/-- The complex `k` in degree zero, as an object of `Vect`.

See more: gaitsgory-rozenblyum-vol1 p.53 -/
noncomputable abbrev vectUnit : (InfinityCat.underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌ :=
  unitObject (groundSemifree k)

/-- A module `(s, r)` over `Vect` *is a DG category*: it is a module in presentable
infinity-categories, so that the action preserves small colimits in each variable, and its
underlying infinity-category is stable.  The morphisms of DG categories are the colimit-preserving
linear functors.

See more: gaitsgory-rozenblyum-vol1 p.53
Convention: cocomplete means presentable, as always in the source (its p. 88, note 8); a module over `Vect` is a module over a commutative algebra, with that coherence; small means of the universe of `k`; the source's `k` is a field of characteristic zero. -/
def IsDGCategory {M : SSet.{u + 1}} (s : M ⟶ InfinityCat.NMarked.{u + 1} Unit)
    (r : M ⟶ (Vect k : SSet.{u + 1})) : Prop :=
  InfinityCat.IsPresentableCommutativeModule.{u} (vectProj k) s r ∧
    SSet.IsStableCategory (InfinityCat.fibre s (InfinityCat.NMarked.pt 0) : SSet.{u + 1})

variable {k}

/-- An object `T` of `DGAlgebra k` is the tensor product over `k` of the objects `R` and `S`.
Semifree algebras being free over `k`, it is then their derived tensor product.

See more: standard textbooks
Convention: up to isomorphism of dg algebras. -/
def IsTensorModel (R S T : (DGAlgebra k) _⦋0⦌) : Prop :=
  Nonempty ((algebraOf T).1 ≅ CommDGAlgCat.tensor (algebraOf R).1 (algebraOf S).1)

/-- An object `C` over the finite sets with a marked point and over `Vect` *is a DG category by base
change* from `k` to `R` if it is a DG category, namely that of the modules over `R`: it is
equivalent, over the two bases, to the modules over `R` on which `Vect` acts through a symmetric
monoidal functor `F : Vect ⟶ Mod_R` that is the transport of the family of modules along an edge
from the ground ring to `R`.  A complex `V` acts on a module `M` by `F V ⊗_R M`, where `F V` is the
base change of `V`.  The source introduces this DG category, for an algebra `A`, as `A-mod`.  Here
`k` is any commutative ring, where the source has a field of characteristic zero.

See more: gaitsgory-rozenblyum-vol1 p.53
Convention: the DG category `A-mod` of the source's p. 178, for commutative `A`; base change is determined up to equivalence; the edge from the ground ring is not chosen, the condition asks that one exists, and so for the functor; DG categories are given by total spaces over marked finite sets and `Vect`; `k` is any commutative ring, where the source has a field of characteristic zero. -/
def IsDGCategoryByBaseChange (R : (DGAlgebra k) _⦋0⦌)
    (C : Over (InfinityCat.NMarked.{u + 1} Unit ⊗ (Vect k : SSet.{u + 1}))) : Prop :=
  IsDGCategory k (C.hom ≫ fst _ _) (C.hom ≫ snd _ _) ∧
    ∃ (e : SSet.Edge (algebraVertex (groundSemifree k)) R) (F : (Vect k : SSet.{u + 1}) ⟶ Mod R)
        (G : C.left ⟶ InfinityCat.functorModule (modProj R) F),
      InfinityCat.IsAssociatedFunctor (moduleFamilyToAlgebra k) e F ∧
        InfinityCat.IsSymMonFunctor (vectProj k) (modProj R) F ∧
          InfinityCat.IsEquivalenceOver C.hom
            (lift (InfinityCat.functorModule.toBase (modProj R) F)
              (InfinityCat.functorModule.toAlgebra (modProj R) F)) G

end DerivedGeometry
