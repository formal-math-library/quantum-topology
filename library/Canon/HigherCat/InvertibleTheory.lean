import Canon.HigherCat.Adjoints
import Canon.HigherCat.InvertibleObj
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.SegalSpace

/-!
# Invertible field theories

A field theory is a symmetric monoidal functor `Z` from a bordism category to a symmetric
monoidal higher category.  It is invertible when all its values are invertible: the value at
every object is an invertible object for the monoidal product, and the value at every morphism,
of every dimension, is an invertible morphism.

In the model of `Canon.HigherCat` the source and the target are functors `A`, `B` from Segal's
category `Γ` to n-uple simplicial spaces and `Z` is an object of `symmMonoidalFun A B`.  The
`j`-morphisms of `B⟨1⟩` are the arrows of the simplicial space `B⟨1⟩_{1, …, 1, •, 0, …, 0}`, in
which the `j`-th index varies, and a `j`-morphism is invertible when it is an invertible arrow
of that simplicial space.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.cellLine j X`: the simplicial space of `j`-morphisms of `X`.
* `HigherCat.symmMonoidalFun.IsInvertibleTheory Z`: the symmetric monoidal functor `Z` is
  invertible.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

variable {n : ℕ}

/-- The simplicial space of `j`-morphisms of an n-uple simplicial space `X`, in which they are
composed: its level `a` is `X_{1, …, 1, a, 0, …, 0}` with `j - 1` entries `1` in front.  Its
arrows, the points of the level `1`, are the `j`-morphisms of `X`, and its objects are the
`(j - 1)`-morphisms. -/
def NUpleSimplicialSpace.cellLine (j : ℕ) (X : NUpleSimplicialSpace.{u} n) :
    SimplicialObject SSet.{u} :=
  X.cells j ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)

/-- The symmetric monoidal functor `Z` from `A` to `B`, an object of `symmMonoidalFun A B`, is
**invertible**: all its values are invertible.

* The value of `Z` at every object `x` of `A⟨1⟩` is an invertible object of `B`, one with an
  inverse for the monoidal product (`HigherCat.IsInvertibleObj`).
* For every `j` with `1 ≤ j ≤ n`, the value of `Z` at every `j`-morphism `f` of `A⟨1⟩`, a
  point of the level `(1, …, 1, 0, …, 0)` with `j` entries `1`, is an invertible `j`-morphism
  of `B⟨1⟩`: an invertible arrow (`HigherCat.IsInvertible`) of the simplicial space
  `B⟨1⟩_{1, …, 1, •, 0, …, 0}` in which the `j`-morphisms are composed.

For a bordism category `A` these are the invertible field theories with values in `B`.

See more: schommer-pries-invertible-tft p.7
See more: freed-cobordism-hypothesis p.29
See more: schommer-pries-invertible-tft p.7
See more: freed-cobordism-hypothesis p.29
Convention: (∞,n)-categories are n-uple simplicial spaces and symmetric monoidal ones functors from Γ; the source may be any such functor A, the passage's case being a bordism category with a tangential structure; a j-morphism is invertible as an arrow of the simplicial space of j-morphisms, up to paths in its levels. -/
def symmMonoidalFun.IsInvertibleTheory {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun A B).Obj) : Prop :=
  (∀ x : (A.obj (1 : ℕ)).Obj,
      IsInvertibleObj B
        ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj B)
          (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) x).app (op ⦋0⦌) Z)) ∧
    ∀ j : ℕ, 0 < j → j ≤ n → ∀ f : ((((A.obj (1 : ℕ)).cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌,
      IsInvertible ((B.obj (1 : ℕ)).cellLine j)
        ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj B)
          (((1 : ℕ), op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌))) : SegalGamma × _) f).app
          (op ⦋0⦌) Z)

end HigherCat
