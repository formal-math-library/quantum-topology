import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SurgeryFormula
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.Scalar

/-!
# From the values of links to the integrals of knots

If framed links of the sphere indexed by finite sets have as values non-zero multiples of the
modified integrals of knots, and their values have alternating sums deep in the Euler filtration,
then so do the final framed integrals of the knots.

## Main results

* `SkeinStructure.NullType.sum_finalFramedIntegral_mem_eulerFiltration`
-/

noncomputable section

open scoped Manifold
open Metric Jacobi
open SkeinStructure.LoopExpansion (eulerFiltration)

namespace SkeinStructure.NullType

/-- The modified integral of a Morse knot with framing zero begins with the empty diagram. -/
theorem modifiedIntegral_knot_apply_zero
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    (LMO.modifiedIntegral ⟨K, 0⟩ 0 : ChordDiagram.Space ℂ 1) = 1 := by
  rw [modifiedIntegral_knot hK, ChordDiagram.Space.Completed.mul_apply_zero,
    Kontsevich.finalFramedIntegral_apply_zero, Kontsevich.finalFramedIntegral_apply_zero, one_mul]

/-- **From values to final framed integrals.**  The scalars of the surgery formula, equal to the
values in degree zero, do not depend on the set and cancel. -/
theorem sum_finalFramedIntegral_mem_eulerFiltration {ι : Type*} {k m : ℕ}
    (hm : m + 1 = k + 2)
    {L : Finset ι →
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    {K : Finset ι → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ J, (K J).IsMorse)
    (hformula : ∀ n J, ∃ c : ℂ, c ≠ 0 ∧
      ∀ d ≤ n, ∀ v, IsSphereValue (seriesValue (keptMap k n d)) (L J) 0 v →
        v (d + n * m) =
          c • ofChordSpace ℂ (LMO.modifiedIntegral ⟨K J, 0⟩ d : ChordDiagram.Space ℂ 1))
    (hwin : ∀ n d, ∀ v : Finset ι → ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle),
      (∀ J, IsSphereValue (seriesValue (keptMap k n d)) (L J) 0 (v J)) →
        ∀ (U : Finset ι) q, ∑ J ∈ U.powerset, (-1 : ℂ) ^ J.card • v J q ∈
          eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) U.card)
    (U : Finset ι) (d : ℕ) :
    ∑ J ∈ U.powerset, (-1 : ℤ) ^ J.card •
      ofChordSpace ℂ (Kontsevich.finalFramedIntegral (K J) 0 d : ChordDiagram.Space ℂ 1) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) U.card := by
  refine sum_ofChordSpace_finalFramedIntegral_mem hK one_ne_zero (fun V e => ?_) U d
  choose c hc hval using hformula e
  have hsum : ∀ e' ≤ e, ∀ W : Finset ι, ∑ J ∈ W.powerset, (-1 : ℤ) ^ J.card • c J •
      ofChordSpace ℂ (LMO.modifiedIntegral ⟨K J, 0⟩ e' : ChordDiagram.Space ℂ 1) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) W.card := fun e' he' W => by
    choose v hv using fun J =>
      exists_isSphereValue (F := seriesValue (keptMap k e e')) (L J) 0 hm
    have h := hwin e e' v hv W (e' + e * m)
    simp only [hval _ e' he' _ (hv _)] at h
    simpa [← Int.cast_smul_eq_zsmul ℂ] using h
  simp only [one_smul]
  refine alternating_mem_eulerFiltration_of_scalar (hc ∅) (fun W => ?_) (hsum e le_rfl) V
  simpa only [modifiedIntegral_knot_apply_zero (hK _), ofChordSpace_one] using
    hsum 0 (Nat.zero_le e) W

end SkeinStructure.NullType

end
