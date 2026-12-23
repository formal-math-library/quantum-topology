/-
Semisimple field theories of dimension four on manifolds with universal covers that are not spin.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Bordism.PartitionFunction
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Manifold.Signature
import Canon.FurtherTheorems.NonspinCover

/-!
# Semisimple theories on 4-manifolds with universal covers that are not spin

* `FurtherTheorems.NonspinCover.partitionFunction_eq`: on closed 4-manifolds whose universal covers
  have no spin structure, a semisimple four-dimensional theory is invariant under orientation
  preserving homotopy equivalences, and it sees only the Euler characteristic, the signature, the
  fundamental group and the image of the fundamental class in the homology of that group.
-/

open AlgebraicTopology BordismB CategoryTheory ContinuousMap MonoidalCategory
open scoped Manifold

universe u

namespace FurtherTheorems.NonspinCover

/-- **Semisimple four-dimensional theories are homotopy invariants of manifolds whose universal
covers are not spin.**  Let `Z` be a semisimple oriented field theory of dimension four over an
algebraically closed field, and let `M` and `N` be closed oriented 4-manifolds whose universal
covers have no spin structure.  If there is an orientation preserving homotopy equivalence of `M`
and `N`, then `Z(M) = Z(N)`.  More precisely, for connected `M` the value `Z(M)` depends only on the
Euler characteristic, the signature, the fundamental group and the image `c_*[M]` of the fundamental
class in `H₄(π₁(M); ℤ)` under a classifying map `c` of the universal cover: if `M` and `N` have the
same Euler characteristic and the same signature, and classifying maps `c` and `d` of their
universal covers to any one space `K` of type `K(π₁(M), 1)` satisfy `c_*[M] = d_*[N]`, then
`Z(M) = Z(N)`.

Convention: a closed 4-manifold is a bordism from the empty 3-manifold to itself, and its value is the partition function; it may have several components, and then the universal cover of none of them has a spin structure.

Catalogue: qt-thm-w-part-reutter-semisimple-tft-stable-1 -/
theorem partitionFunction_eq (k : Type u) [Field k] [IsAlgClosed k]
    (Z : TQFT 3 (ModuleCat.{u} k)) (hZ : Z.IsSemisimple)
    (M N : BordismB (𝟙_ (ClosedOrientedManifold 3)) (𝟙_ (ClosedOrientedManifold 3)))
    (hM : ∀ x : M.carrier, ¬ HasSpinUniversalCover (𝓡∂ 4) x)
    (hN : ∀ x : N.carrier, ¬ HasSpinUniversalCover (𝓡∂ 4) x) :
    ((∃ h : M.carrier ≃ₕ N.carrier, IsOrientationPreserving M N h) →
      Z.partitionFunction M = Z.partitionFunction N) ∧
    ∀ (K : Type) [TopologicalSpace K] (c : C(M.carrier, K)) (d : C(N.carrier, K)),
      IsClassifyingMap c → IsClassifyingMap d →
      eulerCharacteristic M.carrier = eulerCharacteristic N.carrier →
      (∀ s, Manifold.IsSignature 1 M.orientation s ↔ Manifold.IsSignature 1 N.orientation s) →
      SameImageClass M N c d → Z.partitionFunction M = Z.partitionFunction N :=
  sorry

end FurtherTheorems.NonspinCover
