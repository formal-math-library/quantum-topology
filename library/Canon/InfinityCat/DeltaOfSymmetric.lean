/-
Infinity-categories with n compatible tensor products that come from a symmetric monoidal one.
-/
import Canon.InfinityCat.DeltaCut
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Tensor products coming from a symmetric monoidal structure

A symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` gives an infinity-category with `n`
compatible tensor products: the pullback of `q` along the nerve of the cut functor from the
opposite of `Δⁿ` to pointed finite sets.
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

variable {n : ℕ} {C V : SSet.{u}}

/-- A map `p : C ⟶ N((Δⁿ)ᵒᵖ)` *comes from* a map `q : V ⟶ N(Fin_*)` if it is a pullback of `q`
along the nerve of the cut functor, which sends an object of `Δⁿ` to the pointed set of its
cells.  For a symmetric monoidal infinity-category `q`, such a `p` is the infinity-category
with `n` compatible tensor products that comes from `q`; nothing is asked of `q` here.  The
fibre of `p` over `I` is the fibre of `q` over the pointed set of the cells of `I`.

Convention: a predicate on maps to the base, satisfied by every pullback of q along the nerve of the cut functor, so that no pullback is chosen; any two such maps are isomorphic over the base.

See more: haugseng-higher-morita p.83 ; haugseng-higher-morita p.86 -/
def IsDeltaOfSymmetric (q : V ⟶ NFin.{u}) (p : C ⟶ NDelta.{u} n) : Prop :=
  ∃ t : C ⟶ V, IsPullback t p q (NDelta.cut.{u} n)

end InfinityCat
