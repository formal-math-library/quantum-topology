/-
Sums along the side exist and respect equivalence.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumGlued
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamOrientable

/-!
# Sums along the side exist

The glued manifold of a sum is orientable, and its parametrisation fixes one of the orientations.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_isTensor`: every two cobordisms have a sum.
* `FiniteTypeFoundations.Cobordism.IsTensor.equivalent`: sums of equivalent cobordisms are
  equivalent.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g f h k : ℕ}

/-- Sums of equivalent cobordisms are equivalent. -/
theorem IsTensor.equivalent {M M' : Cobordism g f} {N N' : Cobordism h k}
    {P P' : Cobordism (g + h) (f + k)} (hP : IsTensor M N P) (hP' : IsTensor M' N' P')
    (hM : Equivalent M M') (hN : Equivalent N N') : Equivalent P P' := by
  obtain ⟨a, ha, -⟩ := hM
  obtain ⟨b, hb, -⟩ := hN
  obtain ⟨F, hF⟩ := hP.exists_homeomorph hP' a ha b hb
  exact equivalent_of_homeomorph F hF

/-- **Every two cobordisms have a sum along the side.** -/
theorem exists_isTensor (M : Cobordism g f) (N : Cobordism h k) :
    ∃ P, IsTensor M N P := by
  obtain ⟨P, _, i, j, m, hP, hX, hc, hconn, hm, hr, hmeet, mL, mR⟩ := exists_sumGlued M N
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation hX hm hr (hP.nonempty_orientation ⟨M.orientation⟩ ⟨N.orientation⟩)
  refine ⟨⟨P, hX, hc, hconn, o, m, hm, hr, ho⟩, i, j, hP.isClosedEmbedding_left.isEmbedding,
    hP.isClosedEmbedding_right.isEmbedding, hP.range_union, hmeet,
    fun x => mL (Sum.inl x), fun x => mR (Sum.inl x), fun x => mL (Sum.inr (Sum.inr x)),
    fun x => mR (Sum.inr (Sum.inr x)), fun p q h0 h1 h2 => ?_, fun p q h0 h1 h2 => ?_⟩
  · have hq : q ∈ cutSide (1 : ℝ) := by
      rcases max_choice |(q : Space) 0| |(q : Space) 1| with e | e
      · rw [q.2.1] at e
        rcases (abs_eq zero_le_one).1 e.symm with e | e
        · by_contra hq
          simp only [cutSide, mem_ofPred_eq, not_or] at hq
          have hlt := ((le_max_right _ _).trans q.2.1.le).lt_of_ne hq.2
          have hl := strictMono_sideLeftCoord (g := g) (f := f) (h := h) (k := k) q.2.2
            (by norm_num : (-1 : ℝ) < 1)
          have hr := strictMono_sideRightCoord (g := g) (f := f) (h := h) (k := k) q.2.2
            (by norm_num : (-1 : ℝ) < 1)
          simp only [sideLeftCoord_neg_one, sideRightCoord_one, ← sideLeftCoord_one_eq] at hl hr
          rw [e] at h0
          exact (max_lt (by rw [h0]; exact abs_lt.2 ⟨hl, hr⟩) (by rwa [h1])).ne p.2.1
        · exact Or.inl e
      · exact Or.inr (e.symm.trans q.2.1)
    have hp : p = sideSumLeft g f h k ⟨q, hq⟩ := Subtype.ext (space_ext h0 h1 h2)
    rw [hp]
    exact mL (Sum.inr (Sum.inl ⟨q, hq⟩))
  · have hq : q ∈ cutSide (-1 : ℝ) := by
      rcases max_choice |(q : Space) 0| |(q : Space) 1| with e | e
      · rw [q.2.1] at e
        rcases (abs_eq zero_le_one).1 e.symm with e | e
        · exact Or.inl (e.trans (neg_neg 1).symm)
        · by_contra hq
          simp only [cutSide, mem_ofPred_eq, not_or] at hq
          have hlt := ((le_max_right _ _).trans q.2.1.le).lt_of_ne hq.2
          have hl := strictMono_sideLeftCoord (g := g) (f := f) (h := h) (k := k) q.2.2
            (by norm_num : (-1 : ℝ) < 1)
          have hr := strictMono_sideRightCoord (g := g) (f := f) (h := h) (k := k) q.2.2
            (by norm_num : (-1 : ℝ) < 1)
          simp only [sideLeftCoord_neg_one, sideRightCoord_one, ← sideLeftCoord_one_eq] at hl hr
          rw [e, ← sideLeftCoord_one_eq] at h0
          exact (max_lt (by rw [h0]; exact abs_lt.2 ⟨hl, hr⟩) (by rwa [h1])).ne p.2.1
      · exact Or.inr (e.symm.trans q.2.1)
    have hp : p = sideSumRight g f h k ⟨q, hq⟩ := Subtype.ext (space_ext h0 h1 h2)
    rw [hp]
    exact mR (Sum.inr (Sum.inl ⟨q, hq⟩))

end FiniteTypeFoundations.Cobordism

end
