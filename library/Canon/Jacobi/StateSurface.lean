/-
State surfaces of closed Jacobi diagrams.
-/
import Canon.Jacobi.TangleDiagram
import Canon.Combinatorics.RibbonGraph
import Canon.Lemmas.Jacobi.BandEndPerm

/-!
# State surfaces of closed Jacobi diagrams

A state of a closed Jacobi diagram marks each trivalent vertex with `+` or `-`. The state surface
of the diagram in a state is an oriented surface made of discs and bands: the Wilson loop bounds
a disc, every trivalent vertex is replaced by a small disc and every edge by a band, and the three
bands at a vertex are glued to its disc in the cyclic order of the vertex if it is marked `+` and
in the opposite order if it is marked `-`. Changing the marking of one vertex amounts to cutting
two of its bands, exchanging the loose ends and gluing them back.

A surface made of discs and bands is recorded by its ribbon graph, with a vertex for every disc
and an edge for every band: the half-edges are the ends of the bands, and the cyclic order at a
vertex is the order in which the band ends are met on the boundary of the disc.

## Main definitions

* `Jacobi.TangleDiagram.stateSurface`: the state surface of a closed diagram in a state.
-/

namespace Jacobi

namespace TangleDiagram

/-- The state surface `Σ_s(D)` of a closed Jacobi diagram `D` in the state `s`, which marks each
trivalent vertex `v` with `s v = 1` (the marking `+`) or `s v = -1` (the marking `-`). It is the
oriented surface with a disc for the Wilson loop, a small disc for every trivalent vertex, and a
band for every edge of the graph, the legs included. The three bands at a vertex marked `+` are
glued to the disc of the vertex so that they follow each other in the cyclic order of the vertex,
and at a vertex marked `-` in the opposite cyclic order. The bands of the legs are glued to the
disc of the Wilson loop at the points where the legs meet the loop, in their order along the
loop.

The surface is given by its ribbon graph. The vertices are `none` for the disc of the Wilson
loop and `some v` for the disc of the trivalent vertex `v`; the half-edges are the half-edges of
`D`, the ends of the bands, and the edges are the edges of `D`.

See more: cdm-vassiliev-book p.412
See more: cdm-vassiliev-book p.413
See more: cdm-vassiliev-book p.412
See more: cdm-vassiliev-book p.204
Convention: the surface is given by its ribbon graph (`Combinatorics.RibbonGraph`), oriented so that the bands at a vertex marked `+` follow the cyclic order of the vertex in the positive sense; the disc of the Wilson loop lies on the side of the loop away from the graph, so in the positive sense its boundary is run against the loop, and a diagram drawn in the plane inside its counterclockwise Wilson loop, with counterclockwise vertices all marked `+`, has a surface without twists; the Wilson loop of `D` is presented cut at a point, and the surface does not depend on the cut. -/
def stateSurface (D : TangleDiagram Unit) (s : D.V → ℤˣ) :
    Combinatorics.RibbonGraph (Option D.V) (HalfEdge D.V D.L) where
  vert := Sum.elim (fun x => some x.1) fun _ => none
  flip := D.graph.pair
  flip_flip := D.graph.pair_pair
  flip_ne := D.graph.pair_ne
  next := Equiv.sumCongr (Equiv.prodShear (Equiv.refl D.V) fun v => finRotate 3 ^ (s v : ℤ))
    (D.legs ()).formPerm⁻¹
  vert_next := by rintro (⟨v, k⟩ | l) <;> rfl
  exists_pow_next_eq := by
    rintro (⟨v, k⟩ | l) (⟨v', k'⟩ | l') hh
    · obtain rfl : v = v' := Option.some.inj hh
      exact ((Equiv.Perm.SameCycle.prodShear (g := fun v => finRotate 3 ^ (s v : ℤ)) (a := v)
        (Equiv.Perm.sameCycle_finRotate_zpow_units (s v) k k')).sumCongr_inl
          _).exists_nat_pow_eq
    · exact absurd hh (by simp)
    · exact absurd hh (by simp)
    · have hmem : ∀ x : D.L, x ∈ D.legs () := fun x => by
        obtain ⟨u, hu⟩ := D.legs_cover x
        exact hu
      exact ((Equiv.Perm.sameCycle_inv.mpr
        (Equiv.Perm.sameCycle_formPerm (D.legs_nodup ()) (hmem l) (hmem l'))).sumCongr_inr
          _).exists_nat_pow_eq

end TangleDiagram

end Jacobi
