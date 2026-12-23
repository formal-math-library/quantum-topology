/-
The surgery manifold of a framed link in the 3-sphere.
-/
import Canon.Kirby.Surgery

/-!
# The surgery manifold of a framed link

A framed link `L` with components `L_1, …, L_m` in the 3-sphere `S³ = ∂B⁴` has a trace `W_L`: the
4-ball with `m` handles `D² × D²`, where the part `∂D² × D²` of the `i`-th handle is glued to a
closed tubular neighbourhood of `L_i` and the circle `∂D² × {1}` goes to a parallel of `L_i` that
links it as many times as its framing says.  The surgery manifold of `L` is the boundary
`M_L = ∂W_L` of the trace, a closed connected oriented 3-manifold.

## Main definition

* `Kirby.IsSurgeryManifold L M o`: the oriented manifold `(M, o)` is the surgery manifold `M_L` of
  the framed link `L`.  The relation is the same as `Kirby.IsSurgery`.
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The oriented manifold `(M, o)` is the surgery manifold `M_L` of the framed link `L` in the
3-sphere `S³ = ∂B⁴`: the boundary `∂W_L` of the trace `W_L` of the surgery along `L`.

The closed tubular neighbourhoods of the components `L_i` are the solid tori of a tube `T` of the
link, chosen so that the parallel `t ↦ T i (t, 1)` of the `i`-th solid torus has linking number
with `L_i` equal to the framing of `L_i`.  The trace `Kirby.Trace` is made from the 4-ball `B⁴` and
one handle `D² × D²` for each component; the part `∂D² × D²` of the `i`-th handle is glued to the
`i`-th solid torus by the map `(a, b) ↦ T i (arg a, b)`, under which the circle `∂D² × {1}` goes to
that parallel.  The boundary `Trace.surgeredSphere` of the trace consists of the points of the
sphere outside the open tube and of the parts `D² × ∂D²` of the handles.

The relation asks that `M` be a smooth (`C^∞`) manifold, and it asks for a homeomorphism `h` of `M`
onto this boundary and for a map `g` of the sphere into `M` with the following properties: `h (g x)` is the point `x` of the boundary for
every point `x` of the sphere outside the open tube, and outside the closed tube the map `g` is
smooth and carries the orientation of the sphere as the boundary of the 4-ball to the
orientation `o`.

See more: lyubashenko-invariants-mcg p.51
See more: lyubashenko-invariants-mcg p.52
See more: lyubashenko-invariants-mcg p.51
See more: lyubashenko-invariants-mcg p.52
Convention: as for `Kirby.IsSurgery`, a relation, not a construction: `(M, o)` is any oriented smooth manifold identified with the boundary of the trace, smoothly and with the orientation of the sphere away from the handles; the link is smooth, with integer framings. -/
def IsSurgeryManifold (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) : Prop :=
  IsManifold I ∞ M ∧
  ∃ T : Knot.Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
    ∃ (h : M ≃ₜ Trace.surgeredSphere (attachingMap T))
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      (∀ x, x ∉ T.openTube →
        (h (g x) : Trace (attachingMap T)) =
          Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩) ∧
      ContMDiffOn (𝓡 3) I ∞ g T.closedTubeᶜ ∧
      ∀ x, x ∉ T.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x

end Kirby
