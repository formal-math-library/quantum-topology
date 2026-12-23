import Canon.InfinityCat.SymmetricMonoidal

/-!
# Colours of an ∞-operad

An ∞-operad `p : O ⟶ N(Fin_*)` is the ∞-categorical form of a coloured operad. Its underlying
∞-category is the fibre of `p` over the pointed set `{*, 1}`, and the objects of this fibre are
the colours of the ∞-operad.

## Main definitions

* `InfinityCat.Color`: the type of colours of a map to `N(Fin_*)`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {O : SSet.{u}}

/-- A *colour* of an ∞-operad `p : O ⟶ N(Fin_*)` is an object of its underlying ∞-category, the
fibre of `p` over the pointed set `{*, 1}`: a vertex of `O` that `p` sends to the vertex
`{*, 1}`. The type of colours is defined for every map `p` to `N(Fin_*)`, whether it is an
∞-operad or not.

See more: ayala-francis-tanaka-stratified p.11
See more: ayala-francis-tanaka-stratified p.11 -/
def Color (p : O ⟶ NFin.{u}) : Type u :=
  (underlying p : SSet.{u}) _⦋0⦌

end InfinityCat
