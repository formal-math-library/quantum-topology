import Canon.InfinityCat.CoCartesian

/-!
# `p`-coCartesian morphisms

For an inner fibration `p : C ⟶ D` of simplicial sets and a morphism `f : c₁ ⟶ c₂` of `C`,
restriction along the source of `f` and composition with `p` give a map
`C_{f/} ⟶ C_{c₁/} ×_{D_{p c₁/}} D_{p f/}` of slices, and `f` is called `p`-coCartesian when
this map is a trivial Kan fibration.  A lifting problem for it against a boundary inclusion
`∂Δ[n] ⟶ Δ[n]` is, by the adjunction between joins and slices, a horn `Λ[n + 2, 0] ⟶ C`
whose initial edge is `f` together with a simplex `Δ[n + 2] ⟶ D` under it, and a solution is
a filler of the horn over that simplex (Lurie, Higher Topos Theory, Remark 2.4.1.4).  We take
this horn-filling condition, `InfinityCat.IsCoCartesianEdge`, as the definition; slices and
the comparison of the two forms are not part of this file.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A morphism `f` of `C`, that is an edge, is *`p`-coCartesian* for a map `p : C ⟶ D` of
simplicial sets if `p` is an inner fibration and `f` is a `p`-coCartesian edge: every horn
`Λ[n + 2, 0] ⟶ C` whose edge from the vertex `0` to the vertex `1` is `f`, lying over a
simplex `Δ[n + 2] ⟶ D`, has a filler over that simplex.  The source asks that the map
`C_{f/} ⟶ C_{c₁/} ×_{D_{p c₁/}} D_{p f/}` be a trivial Kan fibration; the horn-filling form
used here is the one of Lurie, Higher Topos Theory, Remark 2.4.1.4, and it is equivalent to
that of the source for all simplicial sets.  The source takes `C` and `D` to be ∞-categories; here
they are arbitrary simplicial sets.  For a map which is not an inner fibration no morphism is
`p`-coCartesian.

See more: groth-short-course p.49
See more: lurie-classification-tft-cobordism-hypothesis p.63 -/
def IsCoCartesianMorphism {C D : SSet.{u}} (p : C ⟶ D) (f : C _⦋1⦌) : Prop :=
  InnerFibration p ∧ IsCoCartesianEdge p f

end InfinityCat
