import Mathlib.Data.ZMod.Basic

/-!
# Vortices of a `ℤ₂` gauge field on the honeycomb lattice

The vertices of the honeycomb lattice fall into an even and an odd sublattice, and every link
joins an even vertex to an odd one. A `ℤ₂` gauge field gives each link a sign `u_{jk} = ±1`,
antisymmetric under exchange of the two ends. The flux `w_p` of the field through a hexagon `p`
is the product of the six signs on the sides of `p`, each side read from its even end to its odd
end, and the hexagon carries a vortex when `w_p = -1`.

## Coordinates

As in `Canon.Honeycomb.Model`, the lattice is drawn with one kind of link (the `z`-links)
vertical. The `z`-links are indexed by `ZMod L × ZMod (2 * L)`: for `L = 0` this is `ℤ × ℤ`, the
honeycomb lattice in the plane, and for `L ≥ 2` it is the lattice on a torus. The lower end
`(j, 0)` of the `z`-link `j` is an even vertex and its upper end `(j, 1)` an odd vertex. From
the odd vertex `(j, 1)` a second link goes up and to the right, to the even vertex
`(j + (1, 1), 0)`, and a third one up and to the left, to the even vertex `(j + (0, 1), 0)`.
-/

namespace Honeycomb

/-- The links of the honeycomb lattice: `IsLink L e o` says that the even vertex `(e, 0)` and the
odd vertex `(o, 1)` are the two ends of a link. The three links at the odd vertex `(o, 1)` lead to
the even vertices `(o, 0)`, `(o + (1, 1), 0)` and `(o + (0, 1), 0)`. -/
def IsLink (L : ℕ) (e o : ZMod L × ZMod (2 * L)) : Prop :=
  e = o ∨ e = o + (1, 1) ∨ e = o + (0, 1)

/-- A `ℤ₂` gauge field on the honeycomb lattice: a sign `u_{jk} = ±1` for the ordered pair of the
ends `j`, `k` of each link, with `u_{kj} = -u_{jk}` for the even end `j` and the odd end `k` of the
link. The signs that `u` gives to pairs of vertices that are not the two ends of a link carry no
meaning. -/
def GaugeField (L : ℕ) : Type :=
  {u : (ZMod L × ZMod (2 * L)) × Fin 2 → (ZMod L × ZMod (2 * L)) × Fin 2 → ℤˣ //
    ∀ e o, IsLink L e o → u (o, 1) (e, 0) = -u (e, 0) (o, 1)}

namespace GaugeField

variable {L : ℕ}

/-- The sign `u_{jk}` that a gauge field gives to the ordered pair of vertices `j`, `k`. -/
def sign (u : GaugeField L) (j k : (ZMod L × ZMod (2 * L)) × Fin 2) : ℤˣ :=
  u.1 j k

/-- The flux `w_p = ∏ u_{jk}` of a gauge field through the hexagon `p`: the product of the signs
of the six sides of the hexagon, each side read from its even end `j` to its odd end `k`. The
hexagon is named by the `z`-link `p` on its left; going round it from that link, its sides join
`(p, 0)` to `(p, 1)`, `(p + (1, 1), 0)` to `(p, 1)`, `(p + (1, 1), 0)` to `(p + (1, 0), 1)`,
`(p + (1, 0), 0)` to `(p + (1, 0), 1)`, `(p + (1, 0), 0)` to `(p - (0, 1), 1)`, and `(p, 0)` to
`(p - (0, 1), 1)`. -/
def flux (u : GaugeField L) (p : ZMod L × ZMod (2 * L)) : ℤˣ :=
  u.sign (p, 0) (p, 1) * u.sign (p + (1, 1), 0) (p, 1) *
    u.sign (p + (1, 1), 0) (p + (1, 0), 1) * u.sign (p + (1, 0), 0) (p + (1, 0), 1) *
    u.sign (p + (1, 0), 0) (p - (0, 1), 1) * u.sign (p, 0) (p - (0, 1), 1)

/-- A vortex of a `ℤ₂` gauge field on the honeycomb lattice: the hexagon `p` carries a vortex of
the gauge field `u` when the flux `w_p` of the field through `p`, the product of the signs
`u_{jk}` of the six sides of `p` read from the even end `j` to the odd end `k`, is `-1`. The
other value of the flux is `1`, and then the hexagon carries no vortex.

See more: kitaev-anyons p.13
See more: kitaev-anyons p.14
Convention: for `L = 1`, where the lattice degenerates, every flux is `1` and there are no vortices; the `z`-links are indexed by `ZMod L × ZMod (2 * L)` (the plane for `L = 0`, a torus for `L ≥ 2`), with even vertices `(j, 0)`, odd vertices `(j, 1)`; a hexagon is named by the `z`-link on its left. -/
def HasVortex (u : GaugeField L) (p : ZMod L × ZMod (2 * L)) : Prop :=
  u.flux p = -1

end GaugeField

end Honeycomb
