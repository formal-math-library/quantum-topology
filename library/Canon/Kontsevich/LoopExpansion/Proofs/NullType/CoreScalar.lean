import Canon.Kontsevich.LoopExpansion.Proofs.NullType.CoreTransfer
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.LeadingConstant
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SplitValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaRename

/-!
# The scalar of the cores

If the linking matrix of the cores has non-zero determinant, the coefficient of the empty graph
that the cores contribute to the value of a split link is not zero.

## Main results

* `SkeinStructure.NullType.emptyCoefficient_ne_zero`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Jacobi Canon.FiniteType Canon.FiniteType.LMO

namespace SkeinStructure.NullType

/-- The unit 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- In degree zero `ι_n` of a series sees the chords `n` to a circle only. -/
theorem trivalentWeight_component_zero_iotaSeries {n k : ℕ}
    (J : ∀ d, FramedChordSpace ℂ (Skeleton.circles k) d) :
    trivalentWeight ℂ (TruncatedTrivalentAlgebra.component ℂ n 0 (iotaSeries n J)) =
      emptyCoefficient ℂ (TrivalentSpace.ofTrivalent (iotaChord ℂ n k (n * k) (J (n * k)))) := by
  rw [iotaSeries]
  show trivalentWeight ℂ ((if 0 ≤ n then TrivalentSpace.degreeProj ℂ 0 else 0) _) = _
  rw [if_pos n.zero_le, map_sum, map_sum, Finset.sum_eq_single (n * k)]
  · exact (emptyCoefficient_ofTrivalent _).symm
  · intro d _ hd
    rw [← emptyCoefficient_ofTrivalent, emptyCoefficient_iotaChord_eq_zero hd]
  · exact fun h => absurd (Finset.mem_range.2 (by omega)) h

/-- **The scalar of the cores is not zero.** -/
theorem emptyCoefficient_ne_zero {m : ℕ} (n : ℕ) {L : Knot.IntFramedLink (𝓡 3) S3 (m + 1)}
    (hdet : (coreMatrix L).det ≠ 0) {A : Canon.SpatialFramedLink}
    (a : Fin m ≃ Fin A.numComponents)
    (hA : (L.toLink.sublink ⟨Fin.succ, Fin.succ_injective m⟩).IsotopicB
      (Knot.IntFramedLink.ofPeriodOne A a).toSphere.toLink)
    (hAf : ∀ j, L.framing j.succ = A.framingNumber (a j)) {G : Canon.SpatialFramedLink}
    (hG : G.IsIsotopic A) {J : ∀ d, FramedChordSpace ℂ (Skeleton.circles G.numComponents) d}
    (hJ : G.IsModifiedKontsevichIntegral J) (e : Fin G.numComponents ≃ Fin m) :
    emptyCoefficient ℂ (TrivalentSpace.ofTrivalent
      (iotaChord ℂ n m (n * m) (FramedChordSpace.mapCircles e (J (n * m))))) ≠ 0 := by
  rw [det_coreMatrix_eq hA hAf] at hdet
  rw [← trivalentWeight_component_zero_iotaSeries fun d => FramedChordSpace.mapCircles e (J d),
    iotaSeries_mapCircles]
  exact trivalentWeight_component_zero_ne_zero hdet ⟨G, J, hG, hJ, rfl⟩

end SkeinStructure.NullType

end
