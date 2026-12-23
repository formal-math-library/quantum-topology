import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Induction
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SaddleFlip

/-!
# Throwing away a ball cut off at a saddle

The potentials of the two components of a level after a saddle give values which split it, so when
one component bounds a ball of a single sign the other has the regions of the level before the
saddle.

* `Canon.Ends.saddleDiscard`: the case of the induction.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  [FiniteDimensional ℝ E] (K₀ : SimplicialComplex ℝ E) (v : E)

/-- A ball cut off by a saddle can be thrown away. -/
theorem saddleDiscard : SaddleDiscard K₀ v := by
  intro hK₀ K P pos u h r₁ r₂ B₁ B₂ hs hconn _ _ hT hsame h₂ _ hχ hcell
  have h' := h.changedSign hs.ne_vertex hs.notMem_baseSet
  have hne := h'.ne_zero
  refine (hs.sameRegions hK₀ h hconn h₂ (fun s hs' w hw ↦ ?_) (fun s hs' w hw ↦ ?_)
    (fun a b he ↦ ?_) (fun a b he ha hb ↦ ?_) (hT.isConnected_levelSurface h').1 hcell hχ).2
  · unfold signedBy
    split_ifs <;> simp
  · have h0 := hne s hs' w hw
    have hp := hT.pos_iff s hs' w hw
    unfold signedBy
    rcases h0.lt_or_gt with hlt | hgt
    · have hiff : B₁ w ↔ B₂ w := not_not.1 (mt hp.2 hlt.not_gt)
      rw [abs_of_neg hlt]
      by_cases hB : B₂ w <;> simp [hiff, hB, hlt, hlt.le]
    · have hiff : ¬ (B₁ w ↔ B₂ w) := hp.1 hgt
      rw [abs_of_pos hgt]
      by_cases hB : B₂ w <;>
        simp [show B₁ w ↔ ¬ B₂ w by tauto, hB, hgt, hgt.le]
  · obtain ⟨q, hq, hsub⟩ := hK₀.exists_topFace h.subdivision h.finite he
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
    rw [signedBy_pos (hne _ he a (by simp)), signedBy_pos (hne _ he b (by simp)),
      signedBy_pos (hne _ he a (by simp)), signedBy_pos (hne _ he b (by simp))]
    rcases hT.const_or q hq with hc | hc
    · have := hc a hsub.1 b hsub.2
      tauto
    · have := hc a hsub.1 b hsub.2
      tauto
  · rw [signedBy_pos (hne _ he a (by simp))] at ha
    rw [signedBy_pos (hne _ he b (by simp))] at hb
    exact hsame _ he a (by simp) b (by simp) ha hb

end Canon.Ends
