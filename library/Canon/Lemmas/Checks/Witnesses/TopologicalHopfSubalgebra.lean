/-
Topologically free subalgebras of a topological Hopf algebra that are topological Hopf subalgebras.
-/
import Canon.Lemmas.Hadic.HopfSubalgebra

/-!
# Topological Hopf subalgebras as topological Hopf algebras

Let `A` be a topologically free topological Hopf algebra over `k⟦X⟧`. A topologically free
subalgebra `B` of `A` is a topological Hopf subalgebra exactly when it carries the structure of a
topological Hopf algebra for which the inclusion of `B` in `A` is a map of Hopf algebras.

## Main results

* `Checks.TopologicalHopfSubalgebra.isTopologicalHopfSubalgebra_iff`
-/

open PowerSeries

namespace Checks.TopologicalHopfSubalgebra

open Hadic

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- **Topological Hopf subalgebras**: a topologically free subalgebra `B` of a topologically free
topological Hopf algebra `A` is a topological Hopf subalgebra exactly when it is a topological Hopf
algebra with a coproduct and an antipode that are those of `A` on the elements of `B`. -/
theorem isTopologicalHopfSubalgebra_iff [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (hA : IsTopologicallyFree k A) {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}
    {S : A →ₗ[k⟦X⟧] A} (h : IsAntipode k Δ ε S) (B : Subalgebra k⟦X⟧ A)
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (hB : IsTopologicallyFree k B) :
    IsTopologicalHopfSubalgebra k Δ S B ↔
      ∃ (Δ' : B →ₐ[k⟦X⟧] completedTensor k B B) (S' : B →ₗ[k⟦X⟧] B),
        IsAntipode k Δ' (ε.comp B.val) S' ∧
          (∀ x, completedTensorMap k B.val B.val (Δ' x) = Δ x) ∧ ∀ x, (S' x : A) = S x :=
  (Hadic.isTopologicalHopfSubalgebra_iff hA h B).trans
    ⟨fun ⟨_, _, hS⟩ => hS, fun hS => ⟨hB, inferInstance, hS⟩⟩

end Checks.TopologicalHopfSubalgebra
