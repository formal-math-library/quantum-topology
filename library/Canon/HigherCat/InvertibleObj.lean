/-
Invertible objects of a symmetric monoidal n-uple simplicial space.
-/
import Canon.TensorCat.TC.Presentation

/-!
# Invertible objects of a symmetric monoidal higher category

In the model of `Canon.HigherCat`, a symmetric monoidal higher category is a functor `A` from
Segal's category `Γ` to n-uple simplicial spaces; its objects are the objects of `A⟨1⟩`, the
monoidal product is read off `A⟨2⟩` and the unit object off `A⟨0⟩`.

* `HigherCat.IsInvertibleObj A x`: the object `x` has an inverse for the monoidal product, up
  to equivalence of objects.

For an object of a monoidal category the notion is `TensorCat.IsInvertible`; the tests compare
the two on the discrete monoidal category of a commutative monoid.
-/

namespace HigherCat

open CategoryTheory NUpleSimplicialSpace TensorCat

universe u

variable {n : ℕ}

/-- An object `x` of a symmetric monoidal n-uple simplicial space `A` is invertible when it has
an inverse for the monoidal product: there are an object `y` of `A⟨1⟩`, an object `p` of
`A⟨2⟩` whose images under the two Segal morphisms are equivalent to `x` and to `y`, and an
object `e` of `A⟨0⟩`, such that the image of `p` under the morphism `⟨2⟩ ⟶ ⟨1⟩` that sends
`1` and `2` to `1`, a monoidal product of `x` and `y`, is equivalent to the image of `e` under
the morphism `⟨0⟩ ⟶ ⟨1⟩`, a unit object. Equivalence is that of objects of `A⟨1⟩`.

See more: haugseng-higher-morita p.6
Convention: `A` may be any functor from `Γ`, the notion being meant for symmetric monoidal ones; the inverse is asked on one side only, the exchange of the two factors being a morphism of `Γ`. -/
def IsInvertibleObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (x : (A.obj (1 : ℕ)).Obj) :
    Prop :=
  ∃ (y : (A.obj (1 : ℕ)).Obj) (p : (A.obj (2 : ℕ)).Obj) (e : (A.obj (0 : ℕ)).Obj),
    IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map (SegalGamma.segalMorphism 2 0)) p) x ∧
      IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map (SegalGamma.segalMorphism 2 1)) p) y ∧
        IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map foldMorphism) p)
          (objMap (A.map unitMorphism) e)

end HigherCat
