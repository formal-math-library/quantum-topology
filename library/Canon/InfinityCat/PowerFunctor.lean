import Canon.InfinityCat.Colimit
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Powers of an object of an ∞-category

A power functor of an object `c` of an ∞-category `C` is a functor from the opposite of the
category of finite sets to `C` that takes the point to `c` and exhibits the value at an
`n`-element set as the product of `n` copies of `c`, the projections being the images of the
points of the set.  Restricted along `[k] ↦ {0, …, k}` it is a simplicial object of `C`.

## Main definitions

* `InfinityCat.IsPowerFunctor c F`: `F` is a power functor of `c`.
* `InfinityCat.simplicialPower F`: the simplicial object of `C` obtained from `F`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory

namespace InfinityCat

variable {C : SSet.{u}}

/-- The point `i` of the finite set with `n` elements. -/
def point (n : ℕ) (i : ULift.{u} (Fin n)) :
    FintypeCat.Skeleton.mk.{u} 1 ⟶ FintypeCat.Skeleton.mk n := fun _ ↦ i

/-- In the category of finite sets, the set with `n` elements under the family of its `n`
points. -/
def pointsCofan (n : ℕ) :
    Cofan fun _ : ULift.{u} (Fin n) ↦ FintypeCat.Skeleton.mk.{u} 1 :=
  Cofan.mk (FintypeCat.Skeleton.mk n) (point n)

/-- The cocone in `C.op` made by the images under `F` of the `n` points of the `n`-element set:
a cone in `C` with vertex the value of `F` at that set, read in the opposite. -/
def pointsCocone (F : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ C) (n : ℕ) :
    nerve (Discrete (ULift.{u} (Fin n))) ⊗ Δ[1] ⟶ C.op :=
  nerveCocone (pointsCofan n) ≫ nerveReverse _ ≫ opFunctor.map F

/-- A functor `F` from the nerve of the opposite of the category of finite sets to an
∞-category `C` is a power functor of the object `c` when its value at the point is equivalent to
`c` and, for every finite set `I`, the images of the points of `I` exhibit `F I` as the product
of `I` copies of this value in `C`.

See more: gaitsgory-rozenblyum-vol1 p.148
See more: gaitsgory-rozenblyum-vol1 p.148
Convention: `Fin` is Mathlib's skeleton of finite sets, one object for each cardinality; a product in `C` is a coproduct in the opposite `C.op`, that is a colimit cocone over a discrete diagram; `C` may be any simplicial set, the source's ∞-categories being the quasicategories. -/
def IsPowerFunctor (c : C _⦋0⦌) (F : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ C) : Prop :=
  (∃ e : Edge (F.app (op ⦋0⦌) (nerveEquiv.symm (op (FintypeCat.Skeleton.mk 1)))) c,
      IsInvertibleEdge e) ∧
    ∀ n : ℕ, IsColimitCocone (pointsCocone F n)
      (opObjEquiv.symm (F.app (op ⦋0⦌) (nerveEquiv.symm (op (FintypeCat.Skeleton.mk n)))))

/-- The functor `Δ → Fin` sending `[k]` to the set of its `k + 1` elements. -/
def simplexToFin : SimplexCategory ⥤ FintypeCat.Skeleton.{u} where
  obj a := FintypeCat.Skeleton.mk (a.len + 1)
  map f := fun i ↦ ⟨f.toOrderHom i.down⟩

/-- The simplicial object of an ∞-category `C` associated to a functor `F` out of the opposite
of the category of finite sets, such as the power functor of an object `c`: the composite of
`F` with the opposite of the functor `[k] ↦ {0, …, k}` from the simplex category.  For a power
functor of `c` its value at `[k]` is the product of `k + 1` copies of `c`. -/
def simplicialPower (F : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ C) :
    nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ C :=
  nerveMap (AsSmall.down ⋙ simplexToFin.op) ≫ F

end InfinityCat
