/-
The Dijkgraaf–Witten invariant as a state sum of 6j-symbols on a triangulation.
-/
import Canon.Triangulation.Simplex
import Mathlib.Analysis.Complex.Circle
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Dijkgraaf–Witten invariant as a state sum of 6j-symbols

Let `T` be a triangulation with ordered vertices, oriented by signs of its tetrahedra, `G` a
finite group and `α` a function of three elements of `G` with values in the circle group (a
`3`-cocycle in the applications).

* `TriangulationB.dijkgraafWittenInvariant.symbol α ε`: the 6j-symbol of a tetrahedron of sign
  `ε` with vertices `0 < 1 < 2 < 3`, as a function of the colours `g₁, g₂, g₃, g₁₂, g₂₃, g₁₂₃` of
  its edges `01, 12, 23, 02, 13, 03`: it is `α (g₁, g₂, g₃) ^ ε` when `g₁₂ = g₁ g₂`,
  `g₂₃ = g₂ g₃` and `g₁₂₃ = g₁ g₂ g₃`, and `0` otherwise.
* `TriangulationB.dijkgraafWittenInvariant T o α`: the state sum of Turaev–Viro type
  `|G| ^ (-v) * ∑_φ ∏_σ W(σ; φ)` over all the colourings `φ` of the edges of `T` by elements of
  `G`, the product being over the tetrahedra `σ` and `W(σ; φ)` the symbol of `σ` at the colours
  of its edges.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

open Classical in
/-- The Dijkgraaf–Witten 6j-symbol of a tetrahedron of sign `ε = ±1` with vertices
`0 < 1 < 2 < 3`, for a function `α` of three elements of the group `G` with values in the circle
group, at the colours `g₁`, `g₂`, `g₃`, `g₁₂`, `g₂₃`, `g₁₂₃` of the edges `01`, `12`, `23`, `02`,
`13`, `03`: the complex number `α (g₁, g₂, g₃) ^ ε` when `g₁₂ = g₁ * g₂`, `g₂₃ = g₂ * g₃` and
`g₁₂₃ = g₁ * g₂ * g₃`, and `0` otherwise. -/
noncomputable def dijkgraafWittenInvariant.symbol {G : Type*} [Group G] (α : G → G → G → Circle)
    (ε : ℤˣ) (g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ : G) : ℂ :=
  if g₁₂ = g₁ * g₂ ∧ g₂₃ = g₂ * g₃ ∧ g₁₂₃ = g₁ * g₂ * g₃ then
    ((α g₁ g₂ g₃ ^ (ε : ℤ) : Circle) : ℂ)
  else 0

/-- The **Dijkgraaf–Witten invariant** of the triangulation `T` with `v` ordered vertices,
oriented by `o`, for a finite group `G` and a function `α` of three elements of `G` with values
in the circle group: the state sum of Turaev–Viro type
`Z = |G| ^ (-v) * ∑_φ ∏_σ W(σ; φ)`
of the Dijkgraaf–Witten 6j-symbols of `α`, every element of `G` being a label of weight `1`.
Here `φ` runs over all the maps from the edges of `T` to `G`, `σ` runs over the tetrahedra of
`T`, and `W(σ; φ)` is the symbol of `σ` at the colours that `φ` gives to its six edges: for `σ`
with vertices `0 < 1 < 2 < 3` and the colours `g₁`, `g₂`, `g₃`, `g₁₂`, `g₂₃`, `g₁₂₃` on the edges
`01`, `12`, `23`, `02`, `13`, `03`, it is `α (g₁, g₂, g₃) ^ ε(σ)` when `g₁₂ = g₁ * g₂`,
`g₂₃ = g₂ * g₃` and `g₁₂₃ = g₁ * g₂ * g₃`, and `0` otherwise, where `ε(σ) = ±1` is the sign of
`σ` for the orientation, `1` when the vertex order of `σ` agrees with it.  The edges are directed
from the smaller vertex to the larger one, the order of the vertices being that of their
numbering `0, …, v - 1` in `T`.  The value is a complex number.

See more: ohtsuki-problems-invariants p.138
See more: ohtsuki-problems-invariants p.138
Convention: normalised by `|G| ^ (-v)` for `v` vertices, every label having weight `1`; the symbol of a tetrahedron is `0` unless its colours are flat; defined for every function `α`, a cocycle in the source, and every oriented triangulation, of a closed `3`-manifold in the source. -/
noncomputable def dijkgraafWittenInvariant (T : TriangulationB X) (o : T.Orientation 3)
    {G : Type*} [Group G] [Finite G] (α : G → G → G → Circle) : ℂ :=
  ((Nat.card G : ℂ)⁻¹) ^ T.numVertices *
    ∑ᶠ φ : T.Simplex 1 → G, ∏ᶠ s : T.Simplex 3,
      dijkgraafWittenInvariant.symbol α (o.sign s)
        (φ (s.edge 0 1 (by decide))) (φ (s.edge 1 2 (by decide))) (φ (s.edge 2 3 (by decide)))
        (φ (s.edge 0 2 (by decide))) (φ (s.edge 1 3 (by decide))) (φ (s.edge 0 3 (by decide)))

end TriangulationB
