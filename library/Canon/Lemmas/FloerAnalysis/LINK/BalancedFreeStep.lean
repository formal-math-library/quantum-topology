/-
Free stabilisations of balanced diagrams.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeDiscPeriodic
import Canon.Lemmas.FloerAnalysis.LINK.Balanced

/-!
# Free stabilisations keep balance

At a free stabilisation at the further point of a pair the new pair goes to the component of that
pair.  A periodic domain of the new diagram gives one of the old with the same values at the other
marked points; at the split point its value is the sum at the two new further points less the
value at the new basepoint, so the sums over each component agree.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsBalanced.of_isFreeStep`: free steps keep balanced diagrams.
-/

open Set Function Metric Topology Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {P : LinkPointed k} {Q : LinkPointed (k + 1)} {comp : Fin k → Fin r} {i : Fin k}

/-- **Free stabilisations keep balance**, at a further point that belongs to one pair only. -/
theorem IsBalanced.of_isFreeStep (hP : P.IsBalanced comp) (hi : ∀ j, j ≠ i → P.z j ≠ P.z i)
    (hQ : P.IsFreeStep i Q) : Q.IsBalanced (Fin.snoc comp (comp i)) := by
  obtain ⟨ψ, O, h, e, he, hw, hw₀, hz, hzi, hz₀⟩ := hQ
  have hK : ∀ y ∈ P.marks, y ≠ P.z i → y ∉ ψ '' closedBall (0 : ℂ) 2 := by
    rintro y hy hne ⟨x, hx, rfl⟩
    refine h.notMem hx ?_
    rcases hy with hy | hy
    · exact Or.inl (Or.inr (P.range_w ▸ hy))
    · exact Or.inr ⟨hy, hne⟩
  have hwz : ∀ j, P.w j ≠ P.z i := fun j hj => h.notMem (mem_closedBall_self zero_le_two)
    (Or.inl (Or.inr (P.range_w ▸ (h.centre ▸ hj ▸ mem_range_self j))))
  have hold : ∀ y ∈ P.marks, y ≠ P.z i →
      y ∉ circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper := by
    intro y hy hne
    have hnew : ∀ c : ℂ, ‖c‖ = 1 / 2 → y ∉ range (BP.discCircle ψ c) := fun c hc hyc => by
      rw [BP.range_discCircle] at hyc
      exact hK y hy hne (image_mono (BP.ball_half_subset hc).2.1 hyc)
    rw [BP.PairData.circleSet_lower, BP.PairData.circleSet_upper]
    rintro ((hy' | hy') | (hy' | hy'))
    · exact hnew (-(1 / 2)) (by simp) hy'
    · exact hP.notMem_of_mem_marks hy (Or.inl hy')
    · exact hnew (1 / 2) (by simp) hy'
    · exact hP.notMem_of_mem_marks hy (Or.inr hy')
  have hnear : ∀ x : ℂ, x ∈ closedBall (0 : ℂ) 2 → ‖x - ((-(1 / 2) : ℝ) : ℂ)‖ ≠ 1 →
      ‖x - ((1 / 2 : ℝ) : ℂ)‖ ≠ 1 →
      ψ x ∉ circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper := fun x hx h1 h2 h' =>
    h'.elim (fun hl => h1 ((h.mem_lower_iff hx).1 hl)) fun hu => h2 ((h.mem_upper_iff hx).1 hu)
  set A : Set P.D.Surface := {ψ 0, ψ 1, ψ (-1)} ∪ {y | y ∈ P.marks ∧ y ≠ P.z i} with hA
  have hAoff : ∀ y ∈ A, y ∉ circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper := by
    rintro y ((rfl | rfl | rfl) | ⟨hy, hne⟩)
    · exact hnear 0 (by simp) (by norm_num) (by norm_num)
    · exact hnear 1 (by simp) (by norm_num) (by norm_num)
    · exact hnear (-1) (by simp) (by norm_num) (by norm_num)
    · exact hold y hy hne
  have hc := carriesDomains_of_isPointedDiffeomorphism hAoff he
  refine ⟨?_, fun j => ?_, fun φ₂ hφ₂ c => ?_⟩
  · have hs : h.stabilised.IsSpanned := fun γ => windingSpan_mono
      (union_subset_union (h.range_lower ▸ subset_insert _ _) (h.range_upper ▸ subset_insert _ _))
      (hP.isSpanned γ)
    exact PointedDiagram.IsMove.isSpanned (D := h.stabilised) (z := (∅ : Set P.D.Surface))
      (.inl ⟨e, he, rfl⟩) hs
  · induction j using Fin.lastCases with
    | last => exact hz₀ ▸ hc.1 _ (Or.inl (by simp))
    | cast j =>
      rcases eq_or_ne j i with rfl | hj
      · exact hzi ▸ hc.1 _ (Or.inl (by simp))
      · exact hz j hj ▸ hc.1 _ (Or.inr ⟨Or.inr (mem_range_self j), hi j hj⟩)
  obtain ⟨φ', hφ', hval⟩ := hc.2 φ₂ hφ₂
  obtain ⟨φ, hφ, hout, hsum⟩ := h.exists_isSplit_of_stabilised hφ'
  have hvw : ∀ j, φ (P.w j) = φ₂ (Q.w j.castSucc) := fun j => by
    rw [← hw j, hout _ (hK _ (Or.inl (mem_range_self j)) (hwz j))]
    exact hval _ (Or.inr ⟨Or.inl (mem_range_self j), hwz j⟩)
  have hvz : ∀ j, j ≠ i → φ (P.z j) = φ₂ (Q.z j.castSucc) := fun j hj => by
    rw [← hz j hj, hout _ (hK _ (Or.inr (mem_range_self j)) (hi j hj))]
    exact hval _ (Or.inr ⟨Or.inr (mem_range_self j), hi j hj⟩)
  have hsplit : φ (P.z i) + φ₂ (Q.w (Fin.last k)) =
      φ₂ (Q.z i.castSucc) + φ₂ (Q.z (Fin.last k)) := by
    rw [← hw₀, ← hzi, ← hz₀, ← hval _ (Or.inl (by simp)), ← hval _ (Or.inl (by simp)),
      ← hval _ (Or.inl (by simp))]
    exact hsum
  have hold' := hP.sum_eq_zero φ hφ c
  rw [Finset.sum_filter] at hold' ⊢
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hold' ⊢
  have herase : ∑ j ∈ Finset.univ.erase i,
      (if comp j = c then φ₂ (Q.z j.castSucc) - φ₂ (Q.w j.castSucc) else 0) =
      ∑ j ∈ Finset.univ.erase i, (if comp j = c then φ (P.z j) - φ (P.w j) else 0) :=
    Finset.sum_congr rfl fun j hj => by rw [hvw j, hvz j (Finset.ne_of_mem_erase hj)]
  rw [herase, ← hvw i]
  split_ifs at hold' ⊢ <;> linarith

end FloerAnalysis.Link.LinkPointed

end
