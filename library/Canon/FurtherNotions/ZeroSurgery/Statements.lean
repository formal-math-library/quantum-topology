/-
The zero surgery on a knot in the 3-sphere fibres over the circle exactly for fibred knots: the
fibres, statement.
-/
import Canon.Knot.Fibred
import Canon.Knot.Framing
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Manifold3.CappedSurface
import Canon.Topology.FiberBundle.Classical

/-!
# The fibres of the zero surgery on a fibred knot

Let `K` be a knot in the 3-sphere.  A fibration of the exterior of `K` over the circle extends over
the solid torus that the `0`-surgery glues in, and so the surgered manifold fibres over the circle,
each fibre of the knot being capped off by a meridian disc.  By a theorem of Gabai every fibration
of the surgered manifold arises in this way, up to homeomorphism of the fibres.
-/

open Metric
open scoped Manifold

universe u

namespace ComparisonTheorems.ZeroSurgery

open Knot

/-- **The `0`-surgery on a knot fibres over the circle exactly when the knot is fibred** (Gabai).
Let `K` be a knot in the 3-sphere, and let `W` be the `0`-surgery on `K`: the Dehn surgery with
coefficient `0/1` along a tubular neighbourhood `T` of `K` whose parallel is the longitude of `K`.

1. Let `F` be a fibre surface of `K` that meets the solid torus of `T` in an annulus between `K` and
   the longitude, so that its part in the exterior of `K` is bounded by the longitude.  Let `S` be
   the surface `F` capped off: the closed surface in `W` that this part forms with a meridian disc
   of the new solid torus.  Then `W` is the total space of a locally trivial bundle over the circle
   of which `S` is a fibre.  If `K` is fibred, it has such an `F` and `S`.
2. If `W` is the total space of a locally trivial bundle over the circle, with any space as fibre,
   then `K` is fibred.
3. In that case let `Φ` be the fibre of such a bundle, up to homeomorphism.  If `Φ` is connected,
   it is a closed orientable surface whose genus is the genus of `K`, and it is homeomorphic to `S`
   for every `F` and `S` as in 1.
4. If `K` is the unknot, then it has a disc as a fibre surface, and `W` is homeomorphic to
   `S¹ × S²`.

Catalogue: qt-thm-w-std-gabai-zero-surgery-fibres
Convention: a tame knot is a smoothly embedded circle.
First proved or stated (we believe): Gabai (1987), Foliations and the topology of 3-manifolds. III. -/
theorem isFiberBundle_cappedOff
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (W : Type u) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) :
    ((IsFibred K → ∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
        IsFibreSurface K F ∧ Manifold3.IsCappedOff T F S) ∧
      ∀ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
        IsFibreSurface K F → Manifold3.IsCappedOff T F S →
          ∃ (p : C(W, Circle)) (z : Circle), Bundle.IsFiberBundle S p ∧ p ⁻¹' {z} = S) ∧
    (∀ (p : C(W, Circle)) (Φ : Type u) [TopologicalSpace Φ], Bundle.IsFiberBundle Φ p →
      IsFibred K ∧ (ConnectedSpace Φ → Surface.IsOfType Φ (genus K) 0 0 ∧
        ∀ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
          IsFibreSurface K F → Manifold3.IsCappedOff T F S → Nonempty (Φ ≃ₜ S))) ∧
    (K.IsotopicB unknot.toSphere →
      (∃ F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsFibreSurface K F ∧ Surface.IsOfType F 0 1 0) ∧
      Nonempty (W ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  sorry

end ComparisonTheorems.ZeroSurgery
