/-
The Grassmannian bundle of the tangent planes of a manifold.
-/
import Canon.Geometry.Manifold.EmbeddedSubmanifold.Space

/-!
# The Grassmannian bundle `Gr_d(TM)`

Over a manifold `M`, with boundary and corners allowed, there is a fibre bundle `Gr_d(TM)` whose
fibre over a point `m` is the Grassmannian `Gr_d(T_m M)` of the linear subspaces of dimension
`d` of the tangent space `T_m M`.

## Main definitions

* `Manifold.grassmannianBundle.Space I M d`: the total space, the space
  `Manifold.TangentGrassmannian I M d` of the pairs `(m, P)` of a point `m` of `M` and a linear
  subspace `P` of dimension `d` of `T_m M`, a quotient of the space of the `d`-frames tangent to
  `M`.
* `Manifold.grassmannianBundle I M d`: the bundle `Gr_d(TM)`, given by its projection
  `(m, P) ↦ m` onto `M`.
-/

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The total space of the Grassmannian bundle `Gr_d(TM)`: the pairs `(m, P)` of a point `m`
of `M` and a linear subspace `P` of dimension `d` of the tangent space `T_m M`. -/
def grassmannianBundle.Space (d : ℕ) : Type _ :=
  TangentGrassmannian I M d

/-- The topology of the total space is the quotient topology of the space of the `d`-frames
tangent to `M` at one point, a subspace of `M × (TM)^d`, by the map that sends a frame to the
subspace that it spans. -/
noncomputable instance grassmannianBundle.topologicalSpace [IsManifold I 1 M] (d : ℕ) :
    TopologicalSpace (grassmannianBundle.Space I M d) :=
  tangentGrassmannianTopology I d

/-- The **Grassmannian bundle** `Gr_d(TM)` of a manifold `M`, given by its projection
`Gr_d(TM) → M`, `(m, P) ↦ m`.  The total space `Manifold.grassmannianBundle.Space I M d`
consists of the pairs `(m, P)` of a point `m` of `M` and a linear subspace `P` of dimension `d`
of the tangent space `T_m M`, so that the fibre over `m` is the Grassmannian `Gr_d(T_m M)` of
all the linear subspaces of dimension `d` of `T_m M`.  The topology of the total space is the
quotient topology of the space of the `d`-frames tangent to `M` at one point, a subspace of
`M × (TM)^d`, by the map that sends a frame to the subspace that it spans.

See more: schommer-pries-invertible-tft p.20
Convention: the bundle is its continuous projection onto `M`; `M` is a manifold modelled on `I`, so with boundary and corners allowed, and it need only be of class `C^1`, which is what the topology of the tangent bundle uses; when `d` exceeds the dimension of `M` the total space is empty. -/
def grassmannianBundle [IsManifold I 1 M] (d : ℕ) : C(grassmannianBundle.Space I M d, M) :=
  ⟨fun P => P.1.1, continuous_def.2 fun _ hU =>
    isOpen_coinduced.2 (isOpen_induced (hU.preimage continuous_fst))⟩

end Manifold
