/-
The pullback of a path fibration along a cocycle.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The pullback of a path fibration along a cocycle

An `(n + 1)`-cocycle `c` of a simplicial set `X` with values in `A` is a map from `X` to the
Eilenberg–MacLane space `K(A, n + 1)`, whose simplices are the cocycles of the standard simplices.
The path fibration over it consists of the `n`-cochains of the standard simplices, and sends a
cochain to its coboundary.

* `SSet.cocyclePullback c`: the pullback of the path fibration along `c`.
* `SSet.cocyclePullback.lift`: the map to it from a simplicial set over `X` on which `c` becomes a
  coboundary.
-/

open CategoryTheory Simplicial

universe t u

namespace SSet

variable {X : SSet.{max u t}} {A : Type t} [AddCommGroup A] {n : ℕ}

/-- A simplex of `X` with an `n`-cochain of the standard simplex whose coboundary is the pullback of
`c`. -/
@[ext]
structure CocyclePullbackSimplex (c : X _⦋n + 1⦌ → A) (m : SimplexCategoryᵒᵖ) :
    Type (max u t) where
  /-- The simplex of `X`. -/
  base : X.obj m
  /-- The cochain. -/
  cochain : (⦋n⦌ ⟶ m.unop) → A
  /-- Its coboundary is the pullback of `c`. -/
  coboundary_cochain (f : ⦋n + 1⦌ ⟶ m.unop) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cochain (SimplexCategory.δ i ≫ f) = c (X.map f.op base)

/-- The pullback of the path fibration over `K(A, n + 1)` along `c`. -/
def cocyclePullback (c : X _⦋n + 1⦌ → A) : SSet.{max u t} where
  obj := CocyclePullbackSimplex.{t, u} c
  map g := ↾fun x =>
    { base := X.map g x.base
      cochain f := x.cochain (f ≫ g.unop)
      coboundary_cochain f := by simpa using x.coboundary_cochain (f ≫ g.unop) }

namespace cocyclePullback

/-- The projection to `X`. -/
def fst (c : X _⦋n + 1⦌ → A) : cocyclePullback.{t, u} c ⟶ X where
  app _ := ↾CocyclePullbackSimplex.base
  naturality _ _ _ := rfl

/-- A simplicial set over `X` maps to the pullback when `c` becomes the coboundary of `u` on it. -/
def lift {Y : SSet.{max u t}} {c : X _⦋n + 1⦌ → A} (p : Y ⟶ X) (u : Y _⦋n⦌ → A)
    (h : ∀ y, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • u (Y.δ i y) = c (p.app _ y)) :
    Y ⟶ cocyclePullback.{t, u} c where
  app m := ↾fun y =>
    { base := p.app m y
      cochain f := u (Y.map f.op y)
      coboundary_cochain f := by
        have e : p.app _ (Y.map f.op y) = X.map f.op (p.app m y) :=
          NatTrans.naturality_apply p f.op y
        refine Eq.trans ?_ ((h (Y.map f.op y)).trans (congrArg c e))
        simp [SimplicialObject.δ] }
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun y => CocyclePullbackSimplex.ext
    (NatTrans.naturality_apply p g y)
    (funext fun f => congrArg u (Functor.map_comp_apply Y g f.op y).symm)

end cocyclePullback

end SSet
