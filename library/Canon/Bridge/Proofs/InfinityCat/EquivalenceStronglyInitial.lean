import Canon.InfinityCat.StronglyInitial
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts

/-!
# Equivalences reflect strongly initial objects

An equivalence of quasicategories has homotopy lifts, so a boundary that extends after it
extends before it.

## Main results

* `InfinityCat.isStronglyInitial_of_isEquivalence`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- An equivalence reflects strongly initial objects. -/
theorem isStronglyInitial_of_isEquivalence {A B : SSet.{u}} {P : A ⟶ B} (hP : IsEquivalence P)
    {a : A _⦋0⦌} (h : IsStronglyInitial (P.app _ a)) : IsStronglyInitial a := fun n σ hσ => by
  have := hP.1
  have := hP.2.1
  obtain ⟨τ, hτ⟩ := h n (σ ≫ P) (congrArg (fun y => P.app _ y) hσ)
  obtain ⟨z, -, -, hz, -⟩ :=
    ((isEquivalence_iff_isCategoricalEquivalence P).1 hP).hasHomotopyLifts ∂Δ[n + 1].ι σ τ
      (Homotopy.ofCylinder (fst _ _ ≫ σ ≫ P) (by rw [ι₀_fst_assoc])
        (by rw [ι₁_fst_assoc, hτ]))
      (fun x => SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' ((σ ≫ P).app _ _))
        (congrArg ((σ ≫ P).app _) (Edge.id_edge x).symm)
        (SSet.isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_σ x) (σ ≫ P)))
  exact ⟨z, hz⟩

end InfinityCat
