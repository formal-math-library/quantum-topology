/-
The signed differential of a balanced diagram through weights on its capped diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquare
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.DataPartners
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.EndDirections
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.WeightedSquare
import Canon.Sutured.Floer.Proofs.DetectionModTwo

/-!
# Reduction modulo two and square zero of balanced diagrams

The signed counts of a balanced diagram are weighted counts of its capped diagram.  When the half
lines of discs at the broken pairs of based diagrams run in the directions their signs prescribe,
the pairs of orbits upstairs cancel, hence for generic paths the differential of a balanced
diagram squares to zero and reduces to the one modulo two.

## Main results

* `FarFloer.Signs.hasReductionModTwo_of_tamedWeights`: balanced diagrams, from the directions.
* `FarFloer.Signs.hasReductionModTwo_of_hasTamedWeights`: balanced diagrams, from the weights
  alone, every based diagram having the directions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FarFloer.Based

noncomputable section

namespace FarFloer.Signs

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Reduction modulo two and square zero** of the signed counts of the admissible diagrams of
`γ`, from their weights and the directions of the half lines on based diagrams. -/
theorem hasReductionModTwo_of_tamedWeights (hw : HasTamedWeights γ)
    (hend : ∀ B : BasedDiagram, B.IsAdmissible → HasEndDirections B) :
    Sutured.HasReductionModTwo γ := by
  intro D _ hD T or
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · refine SurfaceFloerData.holdsForGenericPath_of_forall fun J => ⟨fun x y => ?_, fun v => ?_⟩
    · have h := D.not_isCounted_of_size_eq_zero hs x y
      simp [CoherentOrientation.signedCount, diskCount, h]
      exact (finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => h φ hφ.2).symm
    · have h : or.signedDifferential J.1 D.IsCounted univ = 0 := Finsupp.lhom_ext fun x a => by
        simp [CoherentOrientation.signedDifferential,
          show ∀ x y : D.Generator, or.signedCount J.1 x y (D.IsCounted x y) = 0 from fun x y =>
            finsum_eq_zero_of_forall_eq_zero fun φ =>
              if_neg (D.not_isCounted_of_size_eq_zero hs x y φ)]
      rw [h, LinearMap.zero_apply]
  obtain ⟨õ, -, hõ⟩ := exists_tamed_extension hs or
  obtain ⟨K, hK, hV, hout⟩ := D.exists_compact_inner T
  obtain ⟨C⟩ := D.exists_capping hK
  obtain ⟨o', r, hmul, hread⟩ := hw D C hs hD hK õ
  have hB := isAdmissible_cappedDiagram C hs hD
  refine holdsForGenericPath_signedReduction_of_weighted C hs hK hV hout hD or
    Orientation.two_lt_four Orientation.four_ne_top
    (fun A => ⟨_, o', r, fun L hL => isTamedPath_based A.toNearlySymmetricData hL,
      hread T or hV hout hõ, hmul⟩) fun A 𝒥 h𝒥 o₁ L hL hLr x v χ => ?_
  obtain ⟨N, e, Tg⟩ := A.exists_isStripTarget
  exact finsum_hatOrbitPairs_eq_zero A Tg h𝒥 o₁ Orientation.two_lt_four Orientation.four_ne_top
    hL hLr x v χ (hend _ hB A 4 L Orientation.two_lt_four Orientation.four_ne_top hL hLr N e Tg 𝒥
      h𝒥 o₁ x v χ)

/-- **Reduction modulo two and square zero** of the signed counts of the admissible diagrams of
`γ`, from their weights alone. -/
theorem hasReductionModTwo_of_hasTamedWeights (hw : HasTamedWeights γ) :
    Sutured.HasReductionModTwo γ :=
  hasReductionModTwo_of_tamedWeights hw fun B _ => hasEndDirections B

end FarFloer.Signs

end
