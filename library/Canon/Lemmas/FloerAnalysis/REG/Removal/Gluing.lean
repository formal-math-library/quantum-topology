/-
A map of the plane that is smooth up to a line from both sides, and across it off one point.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Smoothness across a line

A map that is smooth on an open set of the plane off a point and smooth on each of the two closed
halves of the set cut by the vertical line through the point is smooth at the point: the
derivatives from the two sides agree on the line off the point, so at it as well.

## Main results

* `FloerAnalysis.contDiffOn_of_halves`.
-/

open Set Filter
open scoped ContDiff Topology

namespace FloerAnalysis

/-- A map smooth on an open set off the point `c` and on both closed halves of the set is smooth
on the set. -/
theorem contDiffOn_of_halves {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q) {c : ℝ × ℝ} (hc : c ∈ Q) {f : ℝ × ℝ → Y}
    (h : ContDiffOn ℝ ∞ f (Q \ {c}))
    (hR : ContDiffOn ℝ ∞ f (Q ∩ Ici c.1 ×ˢ univ))
    (hL : ContDiffOn ℝ ∞ f (Q ∩ Iic c.1 ×ˢ univ)) : ContDiffOn ℝ ∞ f Q := by
  refine contDiffOn_infty.2 fun n => ?_
  have hQc : IsOpen (Q \ {c}) := hQ.sdiff isClosed_singleton
  have hcR : c ∈ Q ∩ Ici c.1 ×ˢ univ := ⟨hc, self_mem_Ici, mem_univ _⟩
  have hcL : c ∈ Q ∩ Iic c.1 ×ˢ univ := ⟨hc, self_mem_Iic, mem_univ _⟩
  have hcover : Q ⊆ Q ∩ Ici c.1 ×ˢ univ ∪ Q ∩ Iic c.1 ×ˢ univ := fun z hz =>
    (le_total c.1 z.1).imp (fun h => ⟨hz, h, mem_univ _⟩) fun h => ⟨hz, h, mem_univ _⟩
  have huR : UniqueDiffOn ℝ (Q ∩ Ici c.1 ×ˢ univ) := by
    rw [inter_comm]
    exact ((uniqueDiffOn_Ici c.1).prod uniqueDiffOn_univ).inter hQ
  have huL : UniqueDiffOn ℝ (Q ∩ Iic c.1 ×ˢ univ) := by
    rw [inter_comm]
    exact ((uniqueDiffOn_Iic c.1).prod uniqueDiffOn_univ).inter hQ
  induction n generalizing Y with
  | zero =>
    refine contDiffOn_zero.2 fun z hz => ?_
    rcases eq_or_ne z c with rfl | hne
    · exact ((hR.continuousOn z hcR).union (hL.continuousOn z hcL)).mono hcover
    · exact (h.continuousOn.continuousAt (hQc.mem_nhds ⟨hz, hne⟩)).continuousWithinAt
  | succ n ih =>
    have hdR := (hR.differentiableOn (by simp) c hcR).hasFDerivWithinAt
    have hdL := (hL.differentiableOn (by simp) c hcL).hasFDerivWithinAt
    set R := Q ∩ Ici c.1 ×ˢ (univ : Set ℝ)
    set L := Q ∩ Iic c.1 ×ˢ (univ : Set ℝ)
    have hline : Tendsto (fun t => (c.1, c.2 + t)) (𝓝[≠] (0 : ℝ))
        (𝓝[(R ∩ L) \ {c}] c) := by
      have hγ : Tendsto (fun t => (c.1, c.2 + t)) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have hg : Continuous fun t : ℝ => (c.1, c.2 + t) := by fun_prop
        simpa using hg.tendsto 0
      refine tendsto_nhdsWithin_iff.2 ⟨hγ, ?_⟩
      filter_upwards [hγ.eventually (hQ.mem_nhds hc), self_mem_nhdsWithin] with t ht ht0
      exact ⟨⟨⟨ht, self_mem_Ici, mem_univ _⟩, ht, self_mem_Iic, mem_univ _⟩,
        fun he => ht0 (by simpa using congrArg Prod.snd he)⟩
    have hmem : ∀ᶠ z in 𝓝[(R ∩ L) \ {c}] c, z ∈ (R ∩ L) \ {c} := self_mem_nhdsWithin
    have heq : fderivWithin ℝ f R c = fderivWithin ℝ f L c := by
      have hlim : ∀ s : Set (ℝ × ℝ), ContDiffOn ℝ ∞ f s → UniqueDiffOn ℝ s → c ∈ s →
          R ∩ L ⊆ s → Tendsto (fun t => fderiv ℝ f (c.1, c.2 + t)) (𝓝[≠] (0 : ℝ))
            (𝓝 (fderivWithin ℝ f s c)) := fun s hs hu hcs hsub => by
        refine ((((hs.continuousOn_fderivWithin hu (by simp) c hcs).mono
          (sdiff_subset.trans hsub)).tendsto).comp hline).congr' ?_
        filter_upwards [hline.eventually hmem] with t ht
        exact ((h.differentiableOn (by simp) _ ⟨ht.1.1.1, ht.2⟩).differentiableAt
          (hQc.mem_nhds ⟨ht.1.1.1, ht.2⟩)).fderivWithin (hu _ (hsub ht.1))
      exact tendsto_nhds_unique (hlim R hR huR hcR inter_subset_left)
        (hlim L hL huL hcL inter_subset_right)
    have hd : ∀ z ∈ Q, DifferentiableAt ℝ f z := fun z hz => by
      rcases eq_or_ne z c with rfl | hne
      · exact (((hdR.union (heq ▸ hdL)).mono hcover).hasFDerivAt
          (hQ.mem_nhds hz)).differentiableAt
      · exact (h.differentiableOn (by simp) z ⟨hz, hne⟩).differentiableAt
          (hQc.mem_nhds ⟨hz, hne⟩)
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hQ).2
      ⟨fun z hz => (hd z hz).differentiableWithinAt, by simp, ?_⟩
    refine ih ((h.fderiv_of_isOpen hQc (by simp))) ?_ ?_
    · exact (hR.fderivWithin huR (by simp)).congr fun z hz =>
        ((hd z hz.1).fderivWithin (huR z hz)).symm
    · exact (hL.fderivWithin huL (by simp)).congr fun z hz =>
        ((hd z hz.1).fderivWithin (huL z hz)).symm

end FloerAnalysis
