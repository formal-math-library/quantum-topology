/-
Inclusions on fundamental groups.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.GroupoidEquiv
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat

/-!
# Inclusions on fundamental groups

An inclusion that is onto on fundamental groupoids is onto on fundamental groups, and discs
retreating into a subset make it injective there.

## Main results

* `FarFloer.FibredDetection.IsGroupoidOnto.surjective_map`
* `FarFloer.FibredDetection.injective_map_inclusion_of_discsRetreat`
-/

noncomputable section

open Set Topology Function Canon
open scoped unitInterval

namespace FarFloer.FibredDetection

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- An inclusion that is onto on fundamental groupoids is onto on fundamental groups. -/
theorem IsGroupoidOnto.surjective_map (h : IsGroupoidOnto A B) (x : A) :
    Surjective (FundamentalGroup.map (ContinuousMap.inclusion h.subset) x) := by
  intro g
  induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
  obtain ⟨q, hq, _, _, hom⟩ := h.onto x.2 x.2 (p.map continuous_subtype_val) fun t => (p t).2
  exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)),
    Path.Homotopic.Quotient.eq.2
      (Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl) hom.symm)⟩

/-- Discs retreating into a subset make its inclusion injective on fundamental groups. -/
theorem injective_map_inclusion_of_discsRetreat (hr : Chartwise.DiscsRetreat B A) (hAB : A ⊆ B)
    (x : A) : Injective (FundamentalGroup.map (ContinuousMap.inclusion hAB) x) := by
  by_contra hf
  obtain ⟨γ, -, hγ, hnull⟩ := exists_circleMap_of_not_injective _ hf
  exact hγ (hr.nullhomotopic γ _ (fun _ => rfl) hnull)

end FarFloer.FibredDetection

end
