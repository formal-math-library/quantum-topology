/-
The projection from the pullback of a symmetric monoidal infinity-category along the cut functor.
-/
import Canon.InfinityCat.DeltaCut
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# The pullback along the cut functor, with its projection

A symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` gives an infinity-category with `n`
compatible tensor products: the pullback of `q` along the nerve of the cut functor from the
opposite of `Δⁿ` to pointed finite sets.  The projection from the pullback to `V` carries the
objects and algebras of the pullback to objects and algebras of `q`; this file names a
pullback together with its projection.

## Main definition

* `InfinityCat.IsCutPullback q p t`: the map `t` exhibits `p` as the pullback of `q` along the
  nerve of the cut functor.
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

variable {n : ℕ} {C V : SSet.{u}}

/-- The map `t : C ⟶ V` *exhibits* `p : C ⟶ N((Δⁿ)ᵒᵖ)` *as the pullback of* `q : V ⟶ N(Fin_*)`
*along the cut functor*: the square with `t` above, `p` on the left, `q` on the right and,
below, the nerve of the cut functor, which sends an object of `Δⁿ` to the pointed set of its
cells, commutes and is a pullback square of simplicial sets.  For a symmetric monoidal
infinity-category `q`, the map `p` is then the infinity-category with `n` compatible tensor
products that comes from `q`, and `t` sends an object of `p` over `I` to an object of `q` over
the pointed set of the cells of `I`; nothing is asked of `q` here.

See more: haugseng-higher-morita p.83 ; haugseng-higher-morita p.86
Convention: any simplicial set with maps p and t that form a pullback square will do, so that no pullback is chosen; any two are isomorphic by one isomorphism compatible with both maps. -/
def IsCutPullback (q : V ⟶ NFin.{u}) (p : C ⟶ NDelta.{u} n) (t : C ⟶ V) : Prop :=
  IsPullback t p q (NDelta.cut.{u} n)

end InfinityCat
