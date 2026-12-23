import Canon.HigherCat.NFold
import Canon.HigherFusion.Condensation.Proofs.Fibration.MapsOver
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The enriched category of a family of diagrams over a base

A family of (n+1)-uple simplicial spaces over a base `B` is a category enriched in n-uple
simplicial spaces: a morphism from `E` to `E'` at the index `k` and the degree `l` is a map over
`B` from the product of `E` with the simplices of shape `(0, k)` and `Δ[l]` to `E'`.  Composition
uses the diagonal of that product, so it is strictly associative and unital.

## Main definitions

* `HigherFusion.Condensation.levelShape`: the shape of the morphisms at an index and a degree.
* `HigherFusion.Condensation.mapsAlong x y`: the maps over the base out of a product.
* `HigherFusion.Condensation.FamilyOver P`: the enriched category of the family `P`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift toUnit)

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)}

/-- The index with first entry the point and later entries `k`. -/
abbrev zeroFirst (n : ℕ) : MultiSimplex n ⥤ MultiSimplex (n + 1) :=
  Prod.sectR ⦋0⦌ (MultiSimplex n) ⋙ consFunctor n

/-- The shape of the morphisms at an index `k` and a degree `l`: the simplices of shape `(0, k)`
times the simplex of dimension `l`. -/
def levelShape (n : ℕ) : MultiSimplex n × SimplexCategory ⥤ MultiSimplicialSpace.{u} (n + 1) :=
  (CategoryTheory.Prod.fst _ _ ⋙ zeroFirst n ⋙ opOp _ ⋙ coyoneda ⋙
      (Functor.whiskeringRight _ _ _).obj
        (uliftFunctor.{u, 0} ⋙ Functor.const SimplexCategoryᵒᵖ)) ⊗
    (CategoryTheory.Prod.snd _ _ ⋙ SSet.stdSimplex.{u} ⋙ Functor.const (MultiSimplex (n + 1))ᵒᵖ)

/-- The maps over the base from the product of `x` with a diagram to `y`, as a functor of that
diagram. -/
def mapsAlong (x y : Over B) : (MultiSimplicialSpace.{u} (n + 1))ᵒᵖ ⥤ Type u where
  obj X := {f : x.left ⊗ X.unop ⟶ y.left // f ≫ y.hom = fst _ _ ≫ x.hom}
  map φ := ↾fun f => ⟨(x.left ◁ φ.unop) ≫ f.1, by simp [f.2]⟩
  map_id X := by
    ext f
    simp
  map_comp φ ψ := by
    ext f
    simp

/-- The maps over the base from the products of `x` with the shapes, at all indices and degrees. -/
def mapsAlongLevels (x y : Over B) : NUpleSimplicialSpace.{u} n :=
  Functor.curry.obj ((prodOpEquiv (MultiSimplex n)).inverse ⋙ (levelShape n).op ⋙ mapsAlong x y)

/-- The identities. -/
def mapsAlongLevels.id (x : Over B) : 𝟙_ (NUpleSimplicialSpace.{u} n) ⟶ mapsAlongLevels x x where
  app k :=
    { app := fun l => ↾fun _ => ⟨fst _ _, rfl⟩
      naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun _ =>
        Subtype.ext (CartesianMonoidalCategory.whiskerLeft_fst _ _).symm }
  naturality k k' φ := by
    ext l u
    exact Subtype.ext (CartesianMonoidalCategory.whiskerLeft_fst _ _).symm

/-- Composition, along the diagonal of the shapes. -/
def mapsAlongLevels.comp (x y z : Over B) :
    mapsAlongLevels x y ⊗ mapsAlongLevels y z ⟶ mapsAlongLevels x z where
  app k :=
    { app := fun l => ↾fun f => ⟨lift f.1.1 (snd _ _) ≫ f.2.1, by
        rw [Category.assoc, f.2.2, CartesianMonoidalCategory.lift_fst_assoc, f.1.2]⟩
      naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun ⟨f, g⟩ => Subtype.ext (by
        change lift (_ ◁ _ ≫ f.1) (snd _ _) ≫ _ ◁ _ ≫ g.1 =
          _ ◁ _ ≫ lift f.1 (snd _ _) ≫ g.1
        simp [← Category.assoc]) }
  naturality k k' φ := by
    ext l ⟨f, g⟩
    refine Subtype.ext ?_
    change lift (_ ◁ _ ≫ f.1) (snd _ _) ≫ _ ◁ _ ≫ g.1 = _ ◁ _ ≫ lift f.1 (snd _ _) ≫ g.1
    simp [← Category.assoc]

/-- The indices of a family, as the objects of its enriched category. -/
def FamilyOver {ι : Type u} (_ : ι → Over B) : Type u := ι

namespace FamilyOver

variable {ι : Type u} {P : ι → Over B}

/-- A family over the base is enriched in n-uple simplicial spaces by maps over the base. -/
instance enrichedCategory : EnrichedCategory (NUpleSimplicialSpace.{u} n) (FamilyOver P) where
  Hom x y := mapsAlongLevels (P x) (P y)
  id x := mapsAlongLevels.id (P x)
  comp x y z := mapsAlongLevels.comp (P x) (P y) (P z)
  id_comp x y := by
    ext k l f
    refine Subtype.ext ?_
    change lift (fst _ _) (snd _ _) ≫ f.1 = f.1
    simp
  comp_id x y := by
    ext k l f
    refine Subtype.ext ?_
    change lift f.1 (snd _ _) ≫ fst _ _ = f.1
    simp
  assoc w x y z := by
    ext k l ⟨f, g, h⟩
    refine Subtype.ext ?_
    change lift (lift f.1 (snd _ _) ≫ g.1) (snd _ _) ≫ h.1 =
      lift f.1 (snd _ _) ≫ lift g.1 (snd _ _) ≫ h.1
    simp [← Category.assoc]

end FamilyOver

end HigherFusion.Condensation
