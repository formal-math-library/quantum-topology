/-
Null type: reduction to the integrals of the knots.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.ConnectedSum
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullMove.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullMove.Wheeling

/-!
# Reduction of the null-type property

The normalised integral differs from the final framed one by the inverse integral of the hump, a
group-like series of Euler degree at least zero.  So the alternating sums of loop parts of the
logarithm vanish as soon as those of the final framed integrals lie deep enough.

## Main results

* `SkeinStructure.LoopExpansion.sum_loopPart_openLogIntegral_eq_zero`
-/

open scoped Manifold
open Jacobi Jacobi.TangleSpace

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich

/-- The inverse of the final framed integral of the hump has Euler degree at least zero. -/
theorem ofChordSpace_inverse_hump_mem_eulerFiltration (d : ℕ) :
    ofChordSpace ℂ (Ring.inverse (finalFramedIntegral hump 0) d : ChordDiagram.Space ℂ 1) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) 0 := by
  set G := finalFramedIntegral hump 0 with hGdef
  have h0 : (G 0 : ChordDiagram.Space ℂ 1) = 1 := finalFramedIntegral_apply_zero hump 0
  have hG : ChordDiagram.Space.Completed.IsComulSquare G :=
    isComulSquare_finalFramedIntegral Invariance.isMorse_hump 0
  have hG1 : (G 1 : ChordDiagram.Space ℂ 1) = 0 := by
    rw [hGdef, finalFramedIntegral_apply_one]
    simp
  clear_value G
  refine ofChordSpace_mem_eulerFiltration_zero (G := Ring.inverse G)
    (ChordDiagram.Space.Completed.ringInverse_apply_zero h0) (hG.ringInverse h0) ?_ d
  rw [ChordDiagram.Space.Completed.ringInverse_apply_one h0, hG1]
  simp

/-- **Reduction of the null-type property.**  If the alternating sums of the final framed integrals
of knots indexed by the subsets of a set with `2 n + 1` elements have Euler degree at least the
number of elements, then the parts with `n + 1` loops of the logarithms have alternating sum
zero. -/
theorem sum_loopPart_openLogIntegral_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hι : Fintype.card ι = 2 * n + 1)
    (k : Finset ι → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hM : ∀ J, (k J).IsMorse) (hk : ∀ (U : Finset ι) (d : ℕ), ∑ J ∈ U.powerset,
      (-1 : ℤ) ^ J.card •
        ofChordSpace ℂ (finalFramedIntegral (k J) 0 d : ChordDiagram.Space ℂ 1) ∈
        eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) U.card) :
    ∑ I : Finset ι, (-1 : ℂ) ^ I.card • loopPart ℂ (n + 1) (openLogIntegral (k I)) = 0 := by
  simp only [fun J => openLogIntegral_eq_wheelingEquiv_symm (k J) (hM J)]
  have hH := ofChordSpace_inverse_hump_mem_eulerFiltration
  generalize Ring.inverse (finalFramedIntegral hump 0) = H at hH ⊢
  generalize hf : (fun J => finalFramedIntegral (k J) 0) = f
  have hk' : ∀ (U : Finset ι) (d : ℕ), ∑ J ∈ U.powerset,
      (-1 : ℤ) ^ J.card • ofChordSpace ℂ (f J d : ChordDiagram.Space ℂ 1) ∈
        eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) U.card := by
    subst hf
    exact hk
  simp only [congrFun hf]
  refine sum_loopPart_wheelingEquiv_symm_log_eq_zero hι
    (fun J => ofCompletedChordSpace ℂ (f J * H)) fun U d => ?_
  simp only [ofCompletedChordSpace_mul, GradedCompletion.component_mul,
    component_ofCompletedChordSpace, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun x _ => ?_
  simp only [← smul_mul_assoc, ← Finset.sum_mul]
  have h := mul_mem_eulerFiltration (p := U.card) (q := 0) (hk' U x.1) (hH x.2)
  rw [Nat.add_zero] at h
  exact h

end SkeinStructure.LoopExpansion

end
