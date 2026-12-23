import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.FibreValue
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.FreeBimodules
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.NerveCones
import Canon.Lemmas.InfinityCat.GoodDeltaFibres
import Canon.Lemmas.InfinityCat.Monadicity.Proofs.FreeGenerate
import Canon.Lemmas.InfinityCat.Proofs.LiftsOfFibreColimits
import Canon.Lemmas.InfinityCat.RelativeAdjoint.UnitOverBase

/-!
# CoCartesian lifts of bimodules

The free bimodules have coCartesian lifts, and every bimodule is a colimit of a simplicial object of
free ones.  So all bimodules have coCartesian lifts.

## Main results

* `Checks.MoritaMapping.isCoCartesianFibration_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C : SSet.{u + 1}} {p : C ⟶ NDelta.{u + 1} (m + 1)}
  {A B : NDelta.{u + 1} (m + 1) ⟶ C}

/-- **The bimodules between two algebras in a good infinity-category form a coCartesian
fibration.** -/
theorem isCoCartesianFibration_proj (hp : IsGoodDeltaMonoidal.{u} (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u + 1} (m + 1))) p A)
    (hB : IsDeltaAlg (𝟙 (NDelta.{u + 1} (m + 1))) p B) :
    IsCoCartesianFibration (deltaBimodules.proj p A B) := by
  have hpc := hp.1.isCoCartesianFibration
  have := hpc.1
  have : Quasicategory (NDelta.{u + 1} m) := inferInstanceAs (Quasicategory (nerve _))
  have hr := innerFibration_proj (p := p) hA.1 hB.1
  have hv := isCoCartesianFibration_middlePart hpc
  have := hv.1
  have hV := quasicategory_of_innerFibration (middlePart.proj p)
  have hD := quasicategory_of_innerFibration (deltaBimodules.proj p A B)
  obtain ⟨F, hF⟩ := exists_isRelativeLeftAdjoint_bimoduleValue hp.1 hA hB hV hD
  refine ⟨hr, fun x a ha => ?_⟩
  have := quasicategory_fibre (deltaBimodules.proj p A B) ((NDelta.{u + 1} m).δ 1 a)
  have := quasicategory_fibre (middlePart.proj p) ((NDelta.{u + 1} m).δ 1 a)
  obtain ⟨adj⟩ := hF.nonempty_adjunction_fibre ((NDelta.{u + 1} m).δ 1 a)
  have hs := isSifted_nDelta.{u} 1
  have hT := ((isGoodDeltaMonoidal_iff_transports (Nat.succ_ne_zero m)).1 hp).2 _
    (small_nDelta 1) hs
  obtain ⟨hcD, hcp⟩ := hasColimits_and_preserves_bimoduleValue hpc hA.1 hB.1 hs hT.1 (fun f => by
    obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hpc f
    exact ⟨G, hG, hT.2 f G hG⟩) ((NDelta.{u + 1} m).δ 1 a)
  refine adj.forall_mem_of_free (isConservative_fibreMap_bimoduleValue hp.1 hA hB _) hcD hcp
    (P := {y | ∃ e : (deltaBimodules p A B : SSet.{u + 1}) _⦋1⦌,
      (deltaBimodules p A B : SSet.{u + 1}).δ 1 e = y.1 ∧ (deltaBimodules.proj p A B).app _ e = a ∧
        IsCoCartesianEdge (deltaBimodules.proj p A B) e}) (fun v => ?_)
    (fun c y hc hl => hc.exists_isCoCartesianEdge (fun J E => by
      obtain ⟨G, hG, hGc, -⟩ := exists_isColimitOver_proj_of_isGoodDeltaMonoidal hp hA.1 hB.1
        (small_nDelta 1) hs E
      exact ⟨G, hG, hGc⟩) hl)
    ⟨x, (vertex_mem_fibre_iff _ _ _).2 ha.symm⟩
  obtain ⟨e, he, hea, hec⟩ := hv.2 v.1 a ((vertex_mem_fibre_iff _ _ _).1 v.2).symm
  refine ⟨F.hom.app _ e, ?_, ?_, hF.isCoCartesianEdge_map hec⟩
  · exact (δ_naturality_apply F.hom 1 e).symm.trans (congrArg (F.hom.app _) he)
  · exact (congrArg (fun φ => φ.app _ e) hF.2.1).trans hea

end Checks.MoritaMapping

end
