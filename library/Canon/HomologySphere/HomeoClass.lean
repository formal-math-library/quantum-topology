/-
The set of integral homology 3-spheres up to orientation-preserving homeomorphism.
-/
import Canon.Bordism.Basic
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.HomologySphere

/-!
# The set of integral homology spheres

The set `𝓜` has the oriented integral homology 3-spheres as elements, two of them being the same
element when an orientation-preserving homeomorphism carries one onto the other.  The invariants
of integral homology spheres, such as the invariant of Casson or the unified invariant of
Witten, Reshetikhin and Turaev, are functions on this set.

## Main definitions

* `HomologySphere.HomeoClass`: the set `𝓜`.
* `HomologySphere.HomeoClass.mk M h`: the element of `𝓜` given by the integral homology
  sphere `M`.

## Implementation notes

The homeomorphisms need not be differentiable, and they preserve orientation in the sense of
`Manifold.Orientation.HomeomorphPreserves`.  The set of classes under orientation-preserving
diffeomorphisms is `Manifold3.HomologySphereClass`; it maps onto `𝓜`, and the map is a bijection
by the theorem of Moise that homeomorphic smooth 3-manifolds are diffeomorphic, which is not
proved here.
-/

open scoped Manifold ContDiff

namespace HomologySphere

/-- The set `𝓜` of integral homology spheres: its elements are the integral homology 3-spheres,
closed oriented 3-manifolds with the integral homology of the 3-sphere, two of them being
identified exactly when there is an orientation-preserving homeomorphism from one onto the other.
So `𝓜` is the set of classes of integral homology spheres under orientation-preserving
homeomorphism.

See more: habiro-unified-wrt p.60
See more: meilhan-borromean-casson p.2
See more: habiro-unified-wrt p.1; habiro-unified-wrt p.60
Convention: an integral homology sphere is a smooth closed oriented 3-manifold, connected and with trivial first integral homology group (`Manifold3.IsIntegralHomologySphere`), which for closed oriented 3-manifolds is the homology of the 3-sphere by Poincaré duality; the homeomorphisms need not be smooth. -/
def HomeoClass : Type 1 :=
  Quot fun M N : {M : BordismB.ClosedOrientedManifold 3 //
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier} =>
    ∃ f : M.1.carrier ≃ₜ N.1.carrier, M.1.orientation.HomeomorphPreserves N.1.orientation f

/-- The element of the set `𝓜` of integral homology spheres given by the integral homology
sphere `M`: its class under orientation-preserving homeomorphism. -/
def HomeoClass.mk (M : BordismB.ClosedOrientedManifold 3)
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) : HomeoClass :=
  Quot.mk _ ⟨M, h⟩

end HomologySphere
