/-
The 3-manifold obtained by surgery on a framed link in the 3-sphere, as the boundary of the trace.
-/
import Canon.Kirby.Trace
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Manifold.Orientation.Sphere

/-!
# Surgery on a framed link in the 3-sphere

A framed link `L` in the 3-sphere `S³ = ∂B⁴` determines a 4-manifold `W_L`, the 4-ball with a
2-handle attached along a tubular neighbourhood of each component, the attaching map being chosen
according to the framing.  Its boundary `M_L = ∂W_L` is the closed oriented 3-manifold obtained by
surgery on `L`.

## Main definitions

* `Kirby.attachingMap T i`: the attaching map `S¹ × D² → S³` of the `i`-th handle given by a tube
  `T` of the link.
* `Kirby.IsSurgery L M o`: the oriented 3-manifold `(M, o)` is the result `M_L` of surgery on the
  framed link `L`.  This is a relation between a framed link and an oriented manifold, not a
  construction.
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

variable {n : ℕ}

/-- The attaching map of the `i`-th handle given by a tube `T` of a link in the 3-sphere: the
map `S¹ × D² → S³` that sends `(a, b)` to `T i (arg a, b)`, the point of the `i`-th solid torus of
the tube with circle coordinate `a` and disc coordinate `b`. -/
noncomputable def attachingMap {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : Knot.Tube L) (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The oriented manifold `(M, o)` is the result of surgery on the framed link `L` in the
3-sphere: it is the boundary `M_L = ∂W_L` of the 4-manifold `W_L` obtained from the 4-ball by
attaching a 2-handle `D² × D²` along a tubular neighbourhood of each component of `L`.

In detail, `M` is a smooth (`C^∞`) manifold, and there is a tube `T` of the link with the
following properties.  For each component,
the parallel `t ↦ T i (t, 1)` of the tube has linking number with that component equal to its
framing.  The `i`-th handle is attached by the map `(a, b) ↦ T i (arg a, b)` of `∂D² × D²`, so that
the circle `∂D² × {1}` goes to that parallel.  And `M` is homeomorphic to the boundary of the
resulting space `Kirby.Trace`, by a homeomorphism `h` which respects smooth structures and
orientations on the part of the boundary that comes from the sphere: the map `g` that sends a
point `x` of the sphere outside the open tube to the point of `M` corresponding to `x` is smooth
outside the closed tube, and there it carries the orientation of the sphere as the boundary of
the 4-ball to the orientation `o`.

See more: lyubashenko-invariants-mcg p.51
See more: lyubashenko-invariants-mcg p.52
See more: habiro-unified-wrt p.34
Convention: links in `S³ = ∂B⁴`, as in Lyubashenko §7.1 (in other 3-manifolds: `Manifold3.IsDehnSurgery`). A relation: `M` is any smooth (C^∞) manifold homeomorphic to the boundary of the trace, smoothly and preserving orientation off the handles; existence, uniqueness are not part of it. -/
def IsSurgery (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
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
