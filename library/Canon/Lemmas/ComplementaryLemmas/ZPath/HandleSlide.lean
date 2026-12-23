/-
Parallel transport across a handle slide is not the identity.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.HandleSlide.Signs
import Canon.Lemmas.ComplementaryLemmas.ZPath.Sign

/-!
# A handle slide

Over the line we look at a family of functions on the plane with two saddles, `(0, 0)` and `(1, 0)`.
Over `0` a trajectory runs from the first to the second. So parallel transport from `-1` to `1`
sends the first saddle to itself plus or minus the second.

## Main results

* `ComplementaryLemmas.ZPath.HandleSlide.count_slide`: the Z-paths from the first saddle to the second.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.HandleSlide

theorem count_slide (d : IISignData f ξ α) :
    (Bundle.ZPath.count 𝓘(ℝ) f ξ h η α d ⟨-1, ![0, 0]⟩ ⟨1, ![1, 0]⟩).natAbs = 1 := by
  have hz : IsIIPoint f ξ α 0 ![1 / 2, 0] (locus 0) (locus 1) 1 :=
    isIIPoint_iff.2 ⟨rfl, by norm_num, rfl, rfl, rfl, rfl⟩
  have hσ (σ : PathSegment Tot) (hσ : IsLink ξ ![0, 0] ![1, 0] σ) :
      d.sign σ = (d.coorientation _ _ _ _ _ hz).sign (d.orientation 0) := by
    have hy := (isFlowLine_iff hσ.1 hσ.2.1 (by rw [hσ.2.2.1]; simp) (by rw [hσ.2.2.2]; simp)).2
    have hc : ContinuousOn (fun T ↦ (σ.toFun T).2 0) (Icc σ.lo σ.hi) :=
      ((continuous_apply 0).comp continuous_snd).comp_continuousOn hσ.1.1.1.2.1
    have e0 : (σ.toFun σ.lo).2 0 = 0 := congrArg (fun z : Tot ↦ z.2 0) hσ.2.2.1
    have e1 : (σ.toFun σ.hi).2 0 = 1 := congrArg (fun z : Tot ↦ z.2 0) hσ.2.2.2
    obtain ⟨T, hT, hT2⟩ := intermediate_value_Icc hσ.2.1.le hc
      (show (1 / 2 : ℝ) ∈ Icc _ _ from ⟨e0.trans_le (by norm_num), e1.ge.trans' (by norm_num)⟩)
    refine d.sign_eq σ hσ.1 T hT 0 _ _ _ _ hz ?_
    rw [hy T hT]
    simp only at hT2
    rw [hT2]
    rfl
  have he := sign_iiCoorientation (d.coorientation _ _ _ _ _ hz) (d.orientation 0)
  rw [isSlide.count_eq (by simp) (by simp) rfl d he hσ, if_neg fun h ↦ zero_ne_one (congrFun h 0),
    if_pos ⟨rfl, rfl⟩]
  rcases he with h | h <;> rw [h] <;> rfl

end ComplementaryLemmas.ZPath.HandleSlide
