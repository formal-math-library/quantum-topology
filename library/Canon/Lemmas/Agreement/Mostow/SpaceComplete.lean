import Canon.Lemmas.Hyperbolic.PathDistanceTopology

/-!
# Hyperbolic space is complete for the distance of its paths

* `RefAgreement.Mostow.completeSpace_selfStructure`
-/

open Set Filter Topology Hyperbolic Hyperbolic.HalfSpaceModel
open scoped ENNReal

noncomputable section

namespace RefAgreement.Mostow

/-- Hyperbolic space is complete for the distance given by the lengths of its paths. -/
theorem completeSpace_selfStructure (n : ℕ) :
    CompleteSpace (Space.selfStructure (n + 1)).Metrized := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
  let v : ℕ → HalfSpaceModel n := u
  have hv : CauchySeq v := by
    rw [EMetric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun j hj k hk => lt_of_le_of_lt (edist_le_pathEDist_ofLocalHomeomorph (d := n + 1)
      (Homeomorph.refl (Space (n + 1))).isLocalHomeomorph (v j) (v k)) (hN j hj k hk)⟩
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hv
  let q : (Space.selfStructure (n + 1)).Metrized := p
  refine ⟨q, le_trans hp (le_of_eq ?_)⟩
  exact ((Space.selfStructure (n + 1)).nhds_metrized_eq p).symm

end RefAgreement.Mostow

end
