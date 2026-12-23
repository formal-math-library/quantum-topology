import Canon.FockGoncharov.DonaldsonThomas.Proofs.Tropical
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Existence

/-!
# The geometric form from the runs of rotation, Weyl group and duality

On an admissible surface there is an ideal triangulation without self-folded faces.  In the seed
of each one where the composite of the rotation, the longest element at the punctures and duality
is a run, there is a cluster Donaldson–Thomas transformation, and every one is that composite.

## Main statements

* `GarsideBaxter.DonaldsonThomas.clusterDT_eq_dual_weyl_rotation_of_isSystemRun`: the theorem.
-/

open Cluster Surface FockGoncharov

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

/-- **The geometric form**, given the runs. -/
theorem clusterDT_eq_dual_weyl_rotation_of_isSystemRun {M : Type*} [TopologicalSpace M] {g b : ℕ}
    (hM : Surface.IsOfType M g b 0) (P : Finset M) (hP : P.Nonempty)
    (hboundary : ∀ x ∈ TopManifold.boundary 2 M,
      ∃ p ∈ P, p ∈ connectedComponentIn (TopManifold.boundary 2 M) x)
    (hadm : 3 ≤ g + P.card ∨
      (g = 0 ∧ b = 2 ∧ P.card = 2 ∧ (P : Set M) ⊆ TopManifold.boundary 2 M))
    (hpunctures : b = 0 → 2 ≤ P.card) {m : ℕ} (hm : 2 ≤ m)
    (hrun : ∀ (F E : Type) [Fintype F] (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E),
      (∀ f, Function.Injective (T.side f)) →
      IsSystemRun T T fun _ _ (L L' : FramedLocalSystem _ m P) =>
        ∃ L₁ L₂, IsRotationImage T L L₁ ∧ IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧
          IsDualSystem L₂ L') :
    (∃ (F E : Type) (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E),
      ∀ f, Function.Injective (T.side f)) ∧
    ∀ (F E : Type) [Fintype F] (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E),
      (∀ f, Function.Injective (T.side f)) →
      Cluster.HasClusterDTTransformation (Cluster.mTriangulationExchange T m) ∧
      ∀ ks π, Cluster.IsClusterDTSequence (Cluster.mTriangulationExchange T m) ks π →
        GarsideBaxter.IsBirationallyEqual (Obj := fun K _ => FramedLocalSystem K m P)
          (fun _ _ L L' => L.IsIsomorphic L') (fun _ _ L x => HasInnerCoordinates T L x)
          (fun _ _ L L' => ∃ L₁ L₂, IsRotationImage T L L₁ ∧
            IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧ IsDualSystem L₂ L')
          fun _ _ x i =>
            Cluster.xMutationRun (Cluster.mTriangulationExchange T m) ks x (π i) := by
  have := hM.compactSpace
  have := hM.t2Space
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isOfType hM
  exact ⟨exists_idealTriangulation_injective_side hM P hP hboundary hadm hpunctures,
    fun F E _ T hT => exists_isClusterDTSequence_of_isSystemRun (by omega) hT (hrun F E T hT)⟩

end GarsideBaxter.DonaldsonThomas
