import Canon.CategoryTheory.Omega.Basic.InftyCat
import Canon.HigherCat.ZeroTruncated
import Canon.InfinityCat.Localization

/-!
# The ∞-category of ∞-categories

`∞Cat` is the localization of the category of small ∞-categories at the levelwise weak equivalences.
The morphisms between two objects form a functor to `∞Cat` from the ∞-categories with two chosen
objects.

## Main definitions

* `SSet.InfinityCatModel`: the ∞-category `∞Cat` with the functor `Mor`.
* `SSet.InfinityCatModel.obj`, `SSet.InfinityCatModel.mor`: the space of objects of an ∞-category,
  and the ∞-category of morphisms between two of them.
* `SSet.InfinityCatModel.susp`: the categorical suspension.
* `SSet.InfinityCatModel.IsStrict`, `SSet.InfinityCatModel.IsUnivalent`: strict and univalent
  ∞-categories.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  ComplementaryLemmas

namespace SSet

/-- The ∞-category `∞Cat` of small ∞-categories, univalence not required, with the functor `Mor`
that takes an ∞-category with two chosen objects to its ∞-category of morphisms from the first to
the second.

See more: standard textbooks
See more: gepner-heine-street-roberts p.14
Convention: `∞Cat` is the localization of the category of towers of n-fold Segal spaces at the levelwise weak equivalences, and `∞Cat_{∂D¹/}` that of towers with two chosen objects; the first is taken with the towers themselves as objects, which fixes it up to equivalence like any other. -/
structure InfinityCatModel where
  /-- The ∞-category `∞Cat`. -/
  cat : SSet.{u + 1}
  /-- Every tower is an object of `∞Cat`, and every functor of towers a morphism. -/
  ofInftyCat : nerve InftyCat.{u} ⟶ cat
  /-- `∞Cat` is the localization at the levelwise weak equivalences. -/
  isLocalization : InfinityCat.IsLocalization ofInftyCat {e | InftyCat.weakEquivalences e.hom}
  /-- The objects of `∞Cat` are the towers. -/
  bijective : Function.Bijective (ofInftyCat.app (op ⦋0⦌))
  /-- The ∞-category `∞Cat_{∂D¹/}` of ∞-categories with two chosen objects. -/
  bipointed : SSet.{u + 1}
  /-- Every tower with two chosen objects is an object of `∞Cat_{∂D¹/}`. -/
  ofBipointed : nerve Bipointed.{u} ⟶ bipointed
  /-- `∞Cat_{∂D¹/}` is the localization at the levelwise weak equivalences. -/
  isLocalization_bipointed :
    InfinityCat.IsLocalization ofBipointed {e | Bipointed.weakEquivalences e.hom}
  /-- The functor `Mor : ∞Cat_{∂D¹/} → ∞Cat`. -/
  morFunctor : bipointed ⟶ cat
  /-- On towers, `Mor` is the tower of spaces of arrows. -/
  ofBipointed_morFunctor : ofBipointed ≫ morFunctor = nerveMap Bipointed.mor ≫ ofInftyCat

namespace InfinityCatModel

variable (M : InfinityCatModel.{u})

instance quasicategory_cat : M.cat.Quasicategory := M.isLocalization.1

/-- A tower as an object of `∞Cat`. -/
def ofTower (A : InftyCat.{u}) : M.cat _⦋0⦌ := M.ofInftyCat.app _ (nerveEquiv.symm A)

/-- The tower that an object of `∞Cat` is. -/
noncomputable def tower (C : M.cat _⦋0⦌) : InftyCat.{u} :=
  nerveEquiv ((Equiv.ofBijective _ M.bijective).symm C)

/-- The space of objects of an ∞-category. -/
noncomputable def obj (C : M.cat _⦋0⦌) : SSet.{u} := (M.tower C).objects

/-- The ∞-category of morphisms `Mor_C(x, y)`. -/
noncomputable def mor (C : M.cat _⦋0⦌) (x y : (M.obj C) _⦋0⦌) : M.cat _⦋0⦌ :=
  M.ofTower ((M.tower C).mor x y)

/-- The source and the target of the arrows of an ∞-category, as a map of spaces. -/
noncomputable def evalEnds (C : M.cat _⦋0⦌) : ((M.tower C).stage 1).obj (op fun _ => ⦋1⦌) ⟶
    ((M.tower C).stage 1).obj (op (zeroIndex 1)) ⊗ ((M.tower C).stage 1).obj (op (zeroIndex 1)) :=
  let vertex (i : Fin 2) : zeroIndex 1 ⟶ fun _ => ⦋1⦌ := fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  lift (((M.tower C).stage 1).map (vertex 0).op) (((M.tower C).stage 1).map (vertex 1).op)

/-- The ∞-category with one object and no morphisms but the identities. -/
noncomputable def point : M.cat _⦋0⦌ :=
  have := kanComplex_stdSimplex_zero.{u}
  M.ofTower (InftyCat.ofSpace Δ[0])

/-- The categorical suspension `S(A)`: two objects `0` and `1`, with `A` the morphisms from `0` to
`1` and no other morphisms but the identities. -/
noncomputable def susp (A : M.cat _⦋0⦌) : M.cat _⦋0⦌ := M.ofTower (M.tower A).susp

/-- The walking arrow `D¹`: two objects and one morphism from the first to the second. -/
noncomputable def arrow : M.cat _⦋0⦌ := M.susp M.point

/-- `C` is `n`-strict: its objects form a set, and so do its morphisms up to dimension `n`. -/
def IsNStrict : ℕ → M.cat _⦋0⦌ → Prop
  | 0, C => IsHomotopicallyDiscrete (M.obj C)
  | n + 1, C => IsHomotopicallyDiscrete (M.obj C) ∧ ∀ x y, IsNStrict n (M.mor C x y)

/-- `C` is strict: its objects form a set, and so do its morphisms of every dimension. -/
def IsStrict (C : M.cat _⦋0⦌) : Prop := ∀ n, M.IsNStrict n C

/-- `C` is univalent: in every dimension the invertible cells are the identities. -/
def IsUnivalent (C : M.cat _⦋0⦌) : Prop := (M.tower C).IsUnivalent

end InfinityCatModel

end SSet
