import Canon.Lemmas.CobordismProgram.StrictLifts.FrameSpace

/-!
# The frame replacement of a map to `BO(d)`

The tangential structures of Galatius, Madsen, Tillmann and Weiss are Serre fibrations over
`BO(d)`, and another map `θ : B → BO(d)` has to be replaced by one first. A functorial choice are
the isomorphisms from the planes that `θ` gives to arbitrary planes of `ℝ^∞`.

## Main definitions

* `ComparisonTheorems.CobordismCategory.FrameReplacement θ`: the space of these isomorphisms.
* `ComparisonTheorems.CobordismCategory.frameReplacement θ`: its map to `BO(d)`.
-/

noncomputable section

namespace ComparisonTheorems.CobordismCategory

open CobordismProgram

variable {d : ℕ} {B : Type} [TopologicalSpace B] (θ : C(B, TopCat.infiniteGrassmannian d))

/-- The **space of the frame replacement** of a map `θ : B → BO(d)`. Its points are the triples
`(b, V, L)` of a point `b` of `B`, a plane `V` in `BO(d)` and a linear isomorphism `L` from the
plane `θ b` to `V`; they vary continuously when `b`, `V` and the matrix of `L` do, with `L`
extended to `ℝ^∞` by the orthogonal projection to `θ b`.

With `Y` the space of frames of the planes `θ b`, on which `O(d)` acts, the points correspond to
those of the space `EO(d) ×_{O(d)} Y` over `BO(d)` of the source: the class of an orthonormal frame
of `V` and a frame of `θ b` is the isomorphism that takes the second frame to the first.

See more: gmtw-homotopy-type-cobordism p.19
Convention: the source replaces a map to BO(d) by a Serre fibration and leaves the choice open; this one is functorial, and its strict lifts are the bundle maps to θ^*γ_d. -/
def FrameReplacement : TopCat.{0} :=
  TopCat.of (Topological.FrameSpace θ)

/-- The **frame replacement** of a map `θ : B → BO(d)`: the map `(b, V, L) ↦ V` to `BO(d)` from
the space of the isomorphisms `L : θ b ≃ V`. It is a Serre fibration, and `b ↦ (b, θ b, id)` is a
homotopy equivalence from `B` over `BO(d)`.

See more: gmtw-homotopy-type-cobordism p.19 -/
def frameReplacement : C(FrameReplacement θ, TopCat.infiniteGrassmannian d) :=
  Topological.frames θ

end ComparisonTheorems.CobordismCategory
