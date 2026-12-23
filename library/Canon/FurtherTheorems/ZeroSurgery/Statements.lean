/-
The zero surgery on a knot in the 3-sphere fibres over the circle exactly for fibred knots:
statement.
-/
import Canon.Knot.Fibred
import Canon.Knot.Framing
import Canon.Manifold3.CappedSurface
import Canon.Manifold3.FibredOverCircle
import Canon.Topology.FiberBundle.Classical
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Zero surgery detects fibred knots

Let `K` be a knot in the 3-sphere and `W` the `0`-surgery on `K`, the Dehn filling of the exterior
of `K` along its longitude.  By a theorem of Gabai `W` is fibred over the circle only if `K` is
fibred; the converse is easy.  The fibre of `W` is then the fibre of `K`, a Seifert surface of
least genus, capped off by a meridian disc of the new solid torus.

* `FurtherTheorems.ZeroSurgery.isFibred_iff_isFibredOverCircle`: both assertions.
-/

open Metric
open scoped Manifold

universe u

namespace FurtherTheorems.ZeroSurgery

open Knot

/-- **Fibredness is detected by the `0`-surgery** (Gabai).  Let `K` be a knot in the 3-sphere and
let `W` be a `0`-surgery on `K`: the space obtained from the 3-sphere by Dehn surgery with
coefficient `0/1` along a zero-framed tubular neighbourhood `T` of `K`.  Then `K` is fibred if and
only if `W` is fibred over the circle.

In that case the fibre of `W` is a capped-off Seifert surface.  Some Seifert surface `F` of least
genus can be capped off in `W`: it meets the solid torus of `T` in an annulus between `K` and the
longitude, and the part of `F` in the exterior of `K` together with a meridian disc of the new
solid torus is a closed surface `S` in `W`.  For every such `F` and `S`, the surface `F` is a
fibre surface of `K`, the surface `S` is one of the fibres of a locally trivial bundle from `W` to
the circle, and every bundle from `W` to the circle whose fibre is a compact connected surface
has a fibre homeomorphic to `S`.

Catalogue: qt-thm-w-part-gabai-property-r-1

See more: ni-null-homotopic-property-r p.1
Convention: fibrations over the circle are locally trivial bundles of topological spaces with compact connected fibres. -/
theorem isFibred_iff_isFibredOverCircle
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (W : Type u) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) :
    (IsFibred K ↔ Manifold3.IsFibredOverCircle W) ∧
      (Manifold3.IsFibredOverCircle W →
        (∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
          IsSeifertSurface K F ∧ Surface.IsOfType F (genus K) 1 0 ∧
            Manifold3.IsCappedOff T F S) ∧
        ∀ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
          IsSeifertSurface K F → Surface.IsOfType F (genus K) 1 0 →
          Manifold3.IsCappedOff T F S →
            IsFibreSurface K F ∧
              (∃ (p : C(W, Circle)) (z : Circle), Bundle.IsFiberBundle S p ∧ p ⁻¹' {z} = S) ∧
                ∀ (p : C(W, Circle)) (Φ : Type u) [TopologicalSpace Φ] [CompactSpace Φ]
                  [ConnectedSpace Φ], TopManifold.IsTopologicalManifold 2 Φ →
                    Bundle.IsFiberBundle Φ p → Nonempty (Φ ≃ₜ S)) :=
  sorry

end FurtherTheorems.ZeroSurgery
