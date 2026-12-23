/-
Semisimple field theories of dimension four on simply connected closed manifolds.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Bordism.PartitionFunction
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Bordism.SemisimpleLocalOperators.SphereAlgebra
import Canon.Manifold.HomologyIntersectionForm
import Canon.Manifold.Signature
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Semisimple theories see only `χ` and `σ` on simply connected 4-manifolds

* `BordismB.TQFT.partitionFunction_eq_of_eulerCharacteristic_eq_of_signature_eq`: a semisimple
  four-dimensional theory has the same value on two simply connected
  closed manifolds with the same Euler characteristic, signature and parity of the intersection
  form, and the condition on the parity cannot be left out.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe u

namespace BordismB

namespace TQFT

/-- **Semisimple four-dimensional theories see only `χ` and `σ` on simply connected manifolds.**
Let `Z` be an oriented field theory of dimension four over an algebraically closed field `k`, and
let `M` and `N` be simply connected closed oriented smooth 4-manifolds with the same Euler
characteristic and the same signature, whose intersection forms are both even or both odd.  Then
`Z(M) = Z(N)` if the algebras `Z(S³)` and `Z(S² × S¹)` are semisimple, the product of the latter
being `S²` times the pair of pants and its unit `S² × D²`, and `k` has characteristic zero; and for
every `k` if `Z` is semisimple with the fusion algebra, whose unit is `D³ × S¹`, in place of this
algebra.  In characteristic zero the first condition implies the second, by
`BordismB.TQFT.HasSemisimpleSphereAlgebra.hasSemisimpleFusionAlgebra`.  The condition on the parity
cannot be left out: over some algebraically closed field of characteristic zero a theory for which
all three algebras are semisimple takes different values on two simply connected manifolds with the
same Euler characteristic and signature.

Convention: in characteristic `p` the algebra of `S²` times surfaces alone is not known to suffice, so the paper's fusion algebra (p. 7) is asked there, with the product of the ball minus two balls times the circle; a closed 4-manifold is a bordism from the empty 3-manifold to itself, its value the partition function; a form is even when all values Q(x, x) are even.

Catalogue: qt-thm-w-semisimple-4d-tfts-see-only-and-on-simply-connec
First proved or stated (we believe): Reutter (2020), Semisimple 4-dimensional topological field theories cannot detect exotic smooth structure. -/
theorem partitionFunction_eq_of_eulerCharacteristic_eq_of_signature_eq :
    (∀ (k : Type u) [Field k] [IsAlgClosed k] (Z : TQFT 3 (ModuleCat.{u} k)),
      CharZero k ∧ Z.HasSemisimpleLocalOperators ∧ Z.HasSemisimpleSphereAlgebra ∨
        Z.IsSemisimple →
      ∀ (M N : BordismB (𝟙_ (ClosedOrientedManifold 3)) (𝟙_ (ClosedOrientedManifold 3)))
        [SimplyConnectedSpace M.carrier] [SimplyConnectedSpace N.carrier],
        eulerCharacteristic M.carrier = eulerCharacteristic N.carrier →
        (∀ s, Manifold.IsSignature 1 M.orientation s ↔ Manifold.IsSignature 1 N.orientation s) →
        (∀ P Q, Manifold.IsHomologyIntersectionForm M.orientation (k := 2) P →
          Manifold.IsHomologyIntersectionForm N.orientation (k := 2) Q →
            ((∀ x, Even (P x x)) ↔ ∀ y, Even (Q y y))) →
        Z.partitionFunction M = Z.partitionFunction N) ∧
      ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k)
        (Z : TQFT 3 (ModuleCat.{u} k))
        (M N : BordismB (𝟙_ (ClosedOrientedManifold 3)) (𝟙_ (ClosedOrientedManifold 3))),
        Z.IsSemisimple ∧ Z.HasSemisimpleSphereAlgebra ∧
        SimplyConnectedSpace M.carrier ∧ SimplyConnectedSpace N.carrier ∧
        eulerCharacteristic M.carrier = eulerCharacteristic N.carrier ∧
        (∀ s, Manifold.IsSignature 1 M.orientation s ↔ Manifold.IsSignature 1 N.orientation s) ∧
        Z.partitionFunction M ≠ Z.partitionFunction N :=
  sorry

end TQFT

end BordismB
