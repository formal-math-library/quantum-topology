/-
Semisimple field theories see only Euler characteristic, signature and parity.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.PartOne
import Canon.Bordism.SemisimpleLocalOperators.Proofs.PartTwo
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SphereFusion
import Canon.Bordism.SemisimpleLocalOperators.Statements
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Main

/-!
# Semisimple theories see only `χ`, `σ` and the parity

* `BordismB.TQFT.partitionFunction_eq_of_eulerCharacteristic_eq_of_signature_eq_proved`.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe u

namespace BordismB.TQFT

/-- **Semisimple four-dimensional theories see only `χ`, `σ` and the parity on simply connected
manifolds, and the parity is needed.**

Route: Wall's stable classification is `HandleCalculus.Wall.isPlanesStable_of_simplyConnected`
with `HandleCalculus.Wall.IsSpherePair.isStablyDiffeomorphic`; stable invariance of semisimple
theories is `BordismB.TQFT.map_eq_of_isStablyDiffeomorphic_of_hasSemisimpleFusionAlgebra`, used in
`BordismB.TQFT.partitionFunction_eq_of_planesStable`.  Departures: Donaldson's theorem, by which the
source gets isomorphic forms from `χ`, `σ` and the parity, is not used: padded with planes, the two
manifolds are sums of equally many planes with the sphere
(`HandleCalculus.Wall.isStablyDiffeomorphic_of_eulerChar_eq_of_signature_eq`).  The theory showing
that the parity is needed is not the one summing over spin structures but the finite homotopy theory
of the fibre of the square `K(ℤ/2, 2) → K(ℤ/2, 4)` (`HandleCalculus.SquareFree.exists_target`),
semisimple as it is unitary with positive forms (`BordismB.TQFT.IsPositiveUnitary.isSemisimple`); it
separates `S² × S²` from the sum of the two projective planes by
`BordismB.HandleCalculus.SquareFree.not_exists_extension`. -/
theorem partitionFunction_eq_of_eulerCharacteristic_eq_of_signature_eq_proved :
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
  ⟨fun _ _ _ Z h M N _ _ hχ hσ hpar =>
    have hZ : Z.IsSemisimple := h.elim
      (fun h => have := h.1; ⟨h.2.1, h.2.2.hasSemisimpleFusionAlgebra⟩) id
    partitionFunction_eq_of_planesStable hZ M N hχ hσ hpar
      (fun _ _ => HandleCalculus.Wall.isPlanesStable_of_simplyConnected)
      fun _ _ _ _ _ h => h.isStablyDiffeomorphic,
    exists_semisimple_partitionFunction_ne⟩

end BordismB.TQFT
