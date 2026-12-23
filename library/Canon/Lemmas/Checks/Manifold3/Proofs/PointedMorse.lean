/-
Smooth pointed Heegaard diagrams are the diagrams of Morse functions.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.SelfIndexing
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.Start
import Canon.Lemmas.Links3.Proofs.Heegaard.MorseDiagram

/-!
# Pointed Heegaard diagrams and Morse functions

A pointed Heegaard diagram with `k` basepoints is given by circles which bound discs on the two
sides of a Heegaard surface.  Sarkar and Wang read it off from a self-indexing Morse function with
`k` minima and `k` maxima.  On a closed oriented smooth three-manifold the two descriptions give the
same smooth diagrams.

Some circles of the diagram, as many as the genus on each side, come from a function with one
minimum and one maximum.  For each of the others a minimum or a maximum is split in two.

Sarkar and Wang, *An algorithm for computing some Heegaard Floer homologies*, Section 2.1.

## Main results

* `Checks.MorseDiagrams.exists_isMorseDiagram`: the Morse function of a pointed diagram.
* `Checks.MorseDiagrams.isPointedHeegaardDiagram_iff_exists`: the two descriptions agree.
-/

noncomputable section

open Set Function Filter Canon
open Manifold (IsSmoothEmbedding)
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

open Published3.HeegaardDiagram Published3.Dynamics

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g k : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M}
  {w : Fin k → M}

/-- **The Morse function of a pointed Heegaard diagram.**  A smooth pointed Heegaard diagram of a
closed oriented three-manifold is read off from a self-indexing Morse function and a gradient-like
field. -/
theorem exists_isMorseDiagram (o : Manifold.Orientation (𝓡 3) M)
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hα : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i))
    (hβ : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β i))
    (hP : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w) :
    ∃ (f : M → ℝ) (X : ∀ q : M, TangentSpace (𝓡 3) q), IsMorseDiagram f X g k α β w ∧
      H₁ = {q | f q ≤ 3 / 2} ∧ H₂ = {q | 3 / 2 ≤ f q} := by
  have := h.isHeegaardSplitting.compactSpace
  obtain ⟨s, t, hst⟩ := exists_hasReadings o h hα hβ hP
  obtain ⟨f₀, X, φ, hf₀, hX₀, hφ, hH, h₁, h₂⟩ := hst.univ hα hP.lower_subset hP.lower_disjoint hβ
    hP.upper_subset hP.upper_disjoint
  obtain ⟨f, hf, hX, hlev, hind⟩ := exists_isSelfIndexing hf₀ hX₀ hφ h₁ h₂
  have hH₁ : H₁ = {q | f q ≤ 3 / 2} := Set.ext fun x => (hH x).1.trans (hlev x).1.symm
  have hH₂ : H₂ = {q | 3 / 2 ≤ f q} := Set.ext fun x => (hH x).2.trans (hlev x).2.symm
  refine ⟨f, fun q => (2 : ℝ) • X q, ?_, hH₁, hH₂⟩
  have hs : IsSelfIndexing 3 f := ⟨hf, fun p hp => by
    obtain ⟨i, -, hi, -⟩ := exists_charts hX hp
    exact ⟨i, hi, (hind p i).2 hi⟩⟩
  have hs' := Published2.Links.Morse.isSelfIndexing_iff.1 hs
  have hB : ∀ p i, Manifold.IsCriticalPoint (𝓡 3) f p ∧ Manifold.morseIndexB (𝓡 3) f p = i ↔
      HasMorseIndex 3 f₀ p i := fun p i => by
    refine ⟨fun ⟨hp, hi⟩ => ?_, fun hi => ?_⟩
    · obtain ⟨j, -, hj, -⟩ := exists_charts hX hp
      have h1 := (hs'.apply_eq p hp).symm.trans ((hind p j).2 hj)
      rw [hi, Nat.cast_inj] at h1
      exact h1 ▸ (hind p j).1.1 hj
    · have hi' := (hind p i).1.2 hi
      have hp := isCriticalPoint_of_hasMorseIndex hf.1 hi'
      exact ⟨hp, Nat.cast_injective (R := ℝ) ((hs'.apply_eq p hp).symm.trans ((hind p i).2 hi'))⟩
  have hhalf : IsGradientLike f fun q => (2⁻¹ : ℝ) • (2 : ℝ) • X q := by
    simpa only [inv_smul_smul₀ (two_ne_zero' ℝ)] using hX
  have heq : ∀ x, f₀ x = 3 / 2 ↔ f x = 3 / 2 := fun x => by
    rw [le_antisymm_iff, le_antisymm_iff, (hlev x).1, (hlev x).2]
  have hcard : (Finset.univ : Finset (Fin (g + k - 1))).card + 1 = k + g := by
    have := hP.basepoint_pos
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨Published2.Links.Manifold.isPseudoGradient_iff.2 ⟨hf, hhalf⟩,
    fun p hp => hs'.apply_eq p hp, ?_, ?_, by rwa [← hH₁, ← hH₂], ?_, ?_⟩
  · simp only [hB]
    exact Nat.add_right_cancel (h₁.ncard_add.trans hcard)
  · have h3 := h₂.ncard_add.trans hcard
    simp only [hasMorseIndex_neg_iff (Nat.zero_le 3)] at h3
    simp only [hB]
    exact Nat.add_right_cancel h3
  · obtain ⟨a, ha, hai, har⟩ := h₁.exists_points
    rw [Finset.coe_univ, injOn_univ] at ha
    rw [Finset.coe_univ, image_univ] at hai
    refine ⟨(Equiv.ofInjective a ha).trans (Equiv.subtypeEquivRight fun p => by rw [hB, hai]; rfl),
      fun i => (har i (Finset.mem_univ i)).trans (Set.ext fun x => and_congr (heq x) ?_)⟩
    refine Iff.trans ?_ (Published3.Links.MorseDiagram.exists_half_unstable_iff
      (M := ⟨M, o.toOther⟩) hhalf)
    simp only [inv_smul_smul₀ (two_ne_zero' ℝ)]
    exact (exists_curve_iff hφ hX.1).symm
  · obtain ⟨b, hb, hbi, hbr⟩ := h₂.exists_points
    rw [Finset.coe_univ, injOn_univ] at hb
    rw [Finset.coe_univ, image_univ] at hbi
    refine ⟨(Equiv.ofInjective b hb).trans (Equiv.subtypeEquivRight fun p => by
      rw [hB, hbi]; exact hasMorseIndex_neg_iff (by norm_num)),
      fun i => (hbr i (Finset.mem_univ i)).trans
        (Set.ext fun x => and_congr (neg_inj.trans (heq x)) ?_)⟩
    refine Iff.trans ?_ (Published3.Links.MorseDiagram.exists_half_stable_iff
      (M := ⟨M, o.toOther⟩) hhalf)
    simp only [inv_smul_smul₀ (two_ne_zero' ℝ)]
    exact tendsto_comp_neg_atBot_iff.trans (exists_curve_iff hφ hX.1).symm

/-- **Pointed Heegaard diagrams are the diagrams of Morse functions.**  Smooth circles and points on
the surface of a smooth Heegaard splitting of a closed oriented three-manifold are a pointed
Heegaard diagram exactly when a self-indexing Morse function and a gradient-like field give the
splitting and the diagram. -/
theorem isPointedHeegaardDiagram_iff_exists (o : Manifold.Orientation (𝓡 3) M)
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hα : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i))
    (hβ : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β i)) :
    Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w ↔
      ∃ (f : M → ℝ) (X : ∀ q : M, TangentSpace (𝓡 3) q), IsMorseDiagram f X g k α β w ∧
        H₁ = {q | f q ≤ 3 / 2} ∧ H₂ = {q | 3 / 2 ≤ f q} := by
  refine ⟨exists_isMorseDiagram o h hα hβ, ?_⟩
  rintro ⟨f, X, hf, rfl, rfl⟩
  exact hf.isPointed

end Checks.MorseDiagrams
