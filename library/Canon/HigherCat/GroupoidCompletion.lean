import Canon.HigherCat.HomSpace
import Canon.HigherCat.InftyCategory
import Canon.HigherCat.Pointed
import Canon.Lemmas.HigherCat.Pointed

/-!
# The ∞-groupoid completion of a pointed higher category

An ∞-groupoid is an `(∞, n)`-category that does not depend on the multi-index: an essentially
constant one, such as the constant n-uple simplicial space on a Kan complex. A pointed
`(∞, n)`-category has an ∞-groupoid completion, the pointed ∞-groupoid that is initial among
those it maps to, in the homotopical sense.

## Main definitions

* `HigherCat.restrictPointed η x Y y`: restriction along `η` between spaces of pointed maps.
* `HigherCat.IsGroupoidCompletion x η`: the map `η` exhibits its target as the ∞-groupoid
  completion of its source pointed at `x`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- A map carries the constant map at an object to the constant map at its image. -/
theorem constAt_comp_eq (A : NUpleSimplicialSpace.{u} n) {B C : NUpleSimplicialSpace.{u} n}
    (η : B ⟶ C) (x : B.Obj) :
    A.constAt x ≫ η = A.constAt (objMap η x) := by
  ext m : 2
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact congrArg (fun t => t.app (op ⦋0⦌) x) (η.naturality (toZero m.unop).op)

/-- Restriction along `η : C ⟶ D` of pointed maps into `Y` pointed at `y`: from the space of maps
out of `D` pointed at the image of `x` to that of maps out of `C` pointed at `x`. -/
noncomputable def restrictPointed {C D : NUpleSimplicialSpace.{u} n} (η : C ⟶ D) (x : C.Obj)
    (Y : NUpleSimplicialSpace.{u} n) (y : Y.Obj) :
    pointedMapSpace ((NUpleSimplicialSpace.const n Δ[0]).constAt
        (objMap η x)) Y y ⟶
      pointedMapSpace ((NUpleSimplicialSpace.const n Δ[0]).constAt x) Y y :=
  pointedMapSpace.map (𝟙 _) η ((constAt_comp_eq _ η x).trans (Category.id_comp _).symm) Y y

/-- The map `η` from the `(∞, n)`-category `C`, pointed at its object `x`, to the ∞-groupoid `B`,
an essentially constant `(∞, n)`-category pointed at the image of `x`, **exhibits `B` as the
∞-groupoid completion** of `C`: for every space `Y` with a point `y`, restriction along `η` from
the space of pointed maps `B → Y` to the space of pointed functors from `C` to `Y`, a space
regarded as an `(∞, n)`-category, is a weak homotopy equivalence. So `B`, whose space is its
space of objects, is with `η` the value at `C` of the left adjoint of the inclusion of pointed
spaces in pointed `(∞, n)`-categories, with its unit.

See more: ayala-francis-cobordism-hypothesis p.29
See more: ayala-francis-cobordism-hypothesis p.29
Convention: n is the source's n + k; (∞,n)-categories are complete n-fold Segal spaces, ∞-groupoids those equivalent to constant diagrams on Kan complexes; the unit being strictly natural, its target is any such diagram; the left adjoint is characterised by spaces of homotopy coherent pointed maps. -/
def IsGroupoidCompletion {C B : NUpleSimplicialSpace.{u} n} (x : C.Obj) (η : C ⟶ B) : Prop :=
  IsInftyNCategory C ∧ IsInftyNCategory B ∧ IsEssentiallyConstant B ∧
    ∀ (Y : SSet.{u}) (y : Y _⦋0⦌), SSet.KanComplex Y →
      IsWeakEquivalence (restrictPointed η x (NUpleSimplicialSpace.const n Y) y)

end HigherCat
