import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.FibreColimits
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.FreeObject
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Segal
import Canon.Lemmas.InfinityCat.GoodDeltaFibres
import Canon.Lemmas.InfinityCat.RelativeColimitTransports

/-!
# The bimodules between two algebras are good

The bimodules between two algebras in a good infinity-category with `m + 1` compatible tensor
products have small sifted colimits, which the transports preserve.  So they form a good
infinity-category with `m` compatible tensor products, if they form a coCartesian fibration.

## Main results

* `Checks.MoritaMapping.isGoodDeltaMonoidal_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C : SSet.{u + 1}} {p : C ⟶ NDelta.{u + 1} (m + 1)}
  {A B : NDelta.{u + 1} (m + 1) ⟶ C}

/-- **The bimodules between two algebras in a good infinity-category are good**, if they form a
coCartesian fibration. -/
theorem isGoodDeltaMonoidal_proj (hp : IsGoodDeltaMonoidal.{u} (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u + 1} (m + 1))) p A)
    (hB : IsDeltaAlg (𝟙 (NDelta.{u + 1} (m + 1))) p B)
    (h : IsCoCartesianFibration (deltaBimodules.proj p A B)) :
    IsGoodDeltaMonoidal.{u} m (deltaBimodules.proj p A B) := by
  have : Quasicategory (NDelta.{u + 1} m) := inferInstanceAs (Quasicategory (nerve _))
  have hpc := hp.1.isCoCartesianFibration
  have hT := ((isGoodDeltaMonoidal_iff_transports (Nat.succ_ne_zero m)).1 hp).2
  have hδ := isDeltaMonoidal_proj hp.1 hA hB h
  have key := fun (K : SSet.{u + 1}) (hK : ∀ k, Small.{u} (K.obj k)) (hs : IsSifted K) =>
    hasColimits_and_preserves_of_isInitialOver h fun w => by
      obtain ⟨z, hz, hi, -⟩ := exists_isInitialOver_proj hpc hA.1 hB.1 hs (hT K hK hs).1
        (fun f => by
          obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hpc f
          exact ⟨F, hF, (hT K hK hs).2 f F hF⟩) w
      exact ⟨z, hz, hi⟩
  obtain rfl | hm := eq_or_ne m 0
  · exact ⟨hδ, fun σ => (σ 0).elim0, fun _ =>
      ⟨nonempty_deltaUnderlying_proj hp.1 hA hB, fun K hK hs => (key K hK hs).1 _⟩⟩
  · exact (isGoodDeltaMonoidal_iff_transports hm).2 ⟨hδ, key⟩

end Checks.MoritaMapping

end
