/-
The Dijkgraaf–Witten state sum of a triangulation with ordered vertices.
-/
import Canon.Triangulation.Simplex
import Mathlib.Analysis.Complex.Circle
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Dijkgraaf–Witten state sum

Let `T` be a triangulation with ordered vertices, `G` a group and `ω` a function of three
elements of `G` with values in the circle group (a `3`-cocycle in the applications).

* `TriangulationB.FlatColouring T G`: the flat `G`-colourings of `T`, which give an element
  `g_ab` of `G` to every edge `a < b` so that `g_ab * g_bc = g_ac` on every triangle `a < b < c`.
* `TriangulationB.dijkgraafWitten T o ω`: the state sum
  `|G| ^ (-v) * ∑_g ∏_Δ ω (g₀₁, g₁₂, g₂₃) ^ ε(Δ)` over the flat colourings `g`, the product
  being over the tetrahedra `Δ` with vertices `0 < 1 < 2 < 3` and `ε(Δ) = ±1` the sign of `Δ`
  for the orientation `o`.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- The flat `G`-colourings of the triangulation `T`: the assignments of an element `g_ab` of the
group `G` to every edge of `T`, the edge with vertices `a < b` being directed from `a` to `b`,
such that `g_ab * g_bc = g_ac` on every triangle with vertices `a < b < c`.  These are the flat
`G`-connections on the triangulation, the states of the Dijkgraaf–Witten model. -/
def FlatColouring (T : TriangulationB X) (G : Type*) [Group G] : Type _ :=
  {g : T.Simplex 1 → G // ∀ s : T.Simplex 2,
    g (s.edge 0 1 (by decide)) * g (s.edge 1 2 (by decide)) = g (s.edge 0 2 (by decide))}

/-- A flat colouring is used as a function on the edges. -/
instance FlatColouring.instCoeFun (T : TriangulationB X) (G : Type*) [Group G] :
    CoeFun (T.FlatColouring G) fun _ => T.Simplex 1 → G :=
  ⟨Subtype.val⟩

/-- The **Dijkgraaf–Witten state sum** of the triangulation `T` with `v` ordered vertices,
oriented by `o`, for a function `ω` of three elements of the group `G` with values in the circle
group:
`Z = |G| ^ (-v) * ∑_g ∏_Δ ω (g₀₁, g₁₂, g₂₃) ^ ε(Δ)`,
where `g` runs over the flat `G`-colourings of `T`, `Δ` runs over the tetrahedra of `T`, the
colours `g₀₁, g₁₂, g₂₃` are those of the edges joining consecutive vertices of `Δ` in increasing
order, and `ε(Δ) = ±1` is the sign of `Δ` for the orientation.  The value is a complex number.
The order of the vertices is that of their numbering `0, …, v - 1` in `T`.  For an infinite group
`G` the factor `|G| ^ (-v)` is read as `0 ^ v`, so the value is `0` as soon as the triangulation
has a vertex.

See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology (1990), Section 6
Convention: normalised by `|G| ^ (-v)` for `v` vertices; a tetrahedron with vertices `0 < 1 < 2 < 3` has weight `ω (g₀₁, g₁₂, g₂₃)` if its sign is `1`, the inverse if `-1`; defined for every function `ω`, a cocycle in the source, and for infinite groups, outside the source, with `1 / |G|` read as `0`. -/
noncomputable def dijkgraafWitten (T : TriangulationB X) (o : T.Orientation 3) {G : Type*}
    [Group G] (ω : G → G → G → Circle) : ℂ :=
  ((Nat.card G : ℂ)⁻¹) ^ T.numVertices *
    ∑ᶠ g : T.FlatColouring G,
      ((∏ᶠ s : T.Simplex 3,
        ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide))) (g (s.edge 2 3 (by decide))) ^
          ((o.sign s : ℤˣ) : ℤ) : Circle) : ℂ)

end TriangulationB
