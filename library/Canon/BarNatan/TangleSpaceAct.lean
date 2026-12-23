/-
The action of planar arc diagrams on the spaces of tangle diagrams and of tangles.
-/
import Canon.BarNatan.TangleComposite
import Canon.BarNatan.TangleSpace
import Canon.Lemmas.BarNatan.TangleActUnoriented
import Canon.Lemmas.BarNatan.TangleComposite

/-!
# The action of planar arc diagrams on the spaces of tangle diagrams and of tangles

A planar arc diagram with `d` holes determines a map on tangle diagrams: diagrams, one for every
hole, with as many ends as the hole has arc ends on its boundary, are placed into the holes, base
point on base point, and the arcs of the planar arc diagram join their ends.  The same insertion
on tangles gives a map on tangles, and an oriented planar arc diagram determines in this way maps
on oriented tangle diagrams and on oriented tangles.  This file defines the four maps as one
operation on the spaces `BarNatan.TangleSpace`.

## Main definitions

* `BarNatan.TangleSpace.actPlain`, `BarNatan.TangleSpace.actOriented`: the maps that a planar arc
  diagram without directions and an oriented planar arc diagram determine.
* `BarNatan.TangleSpace.act`: the map that a planar arc diagram, without directions or oriented,
  determines on the spaces of tangle diagrams (`moves = false`) and of tangles (`moves = true`).

## Implementation notes

A point of a space is drawn by diagrams, and a planar arc diagram has records; the values of
`BarNatan.TangleSpace.act` are drawn by a result of placing chosen diagrams into the holes of a
chosen record: for oriented diagrams by the composite
record `BarNatan.OrientedPlanarArcCode.composite` with a chosen numbering, and for diagrams
without directions by a record chosen among the results
(`BarNatan.PlanarArcCode.IsPlacement`).  That the point obtained does not depend on what is
chosen is proved in
`Canon.Lemmas.BarNatan.TangleSpaceAct`.
-/

namespace BarNatan

namespace TangleSpace

variable {d : ℕ}

/-- The map that a planar arc diagram `D` without directions determines on the spaces of tangle
diagrams (`moves = false`) and of tangles (`moves = true`): the point drawn by a tangle diagram
that is a result of placing diagrams of the given points into the holes of a record of `D`
(`BarNatan.PlanarArcCode.IsPlacement`). -/
noncomputable def actPlain (moves : Bool) {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcDiagram (Fin d) ks k) (x : ∀ i, TangleSpace moves (Sum.inl (ks i))) :
    TangleSpace moves (Sum.inl k) :=
  mk moves
    (Classical.choose (PlanarArcCode.exists_isPlacement (Quot.out D) fun i => Quot.out (x i)))

/-- The map that an oriented planar arc diagram `D` determines on the spaces of oriented tangle
diagrams (`moves = false`) and of oriented tangles (`moves = true`): the point drawn by the
composite record (`BarNatan.OrientedPlanarArcCode.composite`) of diagrams of the given points in
a record of `D`, for a numbering of its regions and of its closed curves. -/
noncomputable def actOriented (moves : Bool) {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcDiagram (Fin d) ss s)
    (x : ∀ i, TangleSpace moves (Sum.inr (ss i))) : TangleSpace moves (Sum.inr s) :=
  mkOriented moves ((Quot.out D).composite (fun i => Quot.out (x i))
    (Classical.choose (Classical.choose_spec
      (OrientedPlanarArcCode.exists_isRegionGluing (Quot.out D) fun i => Quot.out (x i))))
    (Fintype.equivFin _).symm
    (Classical.choose_spec (Classical.choose_spec
      (OrientedPlanarArcCode.exists_isRegionGluing (Quot.out D) fun i => Quot.out (x i)))))

/-- The action of the planar arc diagrams on the spaces of tangle diagrams and of tangles.  Let
`D` be a planar arc diagram with `d` holes.

If `D` is without directions, with `ks i` arc ends on the boundary of the hole `i` and `k` arc
ends on the output circle, it determines a map from the product of the spaces `T⁰(ks i)` of
tangle diagrams to the space `T⁰(k)`: it takes tangle diagrams, one for every hole, and places
the `i`-th of them into the hole `i`, base point on base point, its ends joined to the arcs of
`D` that meet the boundary of the hole; the result is a tangle diagram in the output disk.  The
same insertion on tangles is a map from the product of the spaces `T(ks i)` to `T(k)`.

If `D` is oriented, and the strings `ss i` and `s` of in and out symbols are read on its circles,
the same insertion is a map from the product of the spaces `T⁰(ss i)` of oriented tangle diagrams
to `T⁰(s)`, and on oriented tangles a map from the product of the spaces `T(ss i)` to `T(s)`.

See more: bar-natan-tangles-cobordisms p.22
See more: bar-natan-tangles-cobordisms p.23
See more: bar-natan-tangles-cobordisms p.22
See more: bar-natan-tangles-cobordisms p.23
Convention: one function gives the four maps: `moves = false` is the map on diagrams and `moves = true` the map on tangles; `Sum.inl` carries a diagram without directions with its numbers of arc ends, `Sum.inr` an oriented diagram with its strings; the value does not depend on the choices made. -/
noncomputable def act (moves : Bool) :
    (D : (Σ (ks : Fin d → ℕ) (k : ℕ), PlanarArcDiagram (Fin d) ks k) ⊕
      (Σ (ss : Fin d → List Bool) (s : List Bool), OrientedPlanarArcDiagram (Fin d) ss s)) →
    (∀ i, TangleSpace moves (D.elim (fun D => Sum.inl (D.1 i)) fun D => Sum.inr (D.1 i))) →
    TangleSpace moves (D.elim (fun D => Sum.inl D.2.1) fun D => Sum.inr D.2.1)
  | .inl D, x => actPlain moves D.2.2 x
  | .inr D, x => actOriented moves D.2.2 x

end TangleSpace

end BarNatan
