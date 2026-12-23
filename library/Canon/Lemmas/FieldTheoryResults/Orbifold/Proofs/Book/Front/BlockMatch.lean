/-
Two stretched blocks matched near a point.
-/
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.BlockStretch

/-!
# Matching near a point

Two oriented embeddings of a ball in space into a connected open set agree near its centre up to
a diffeomorphism supported in that set.

## Main results

* `FieldTheoryResults.Orbifold.IsBlock.isCompact_image`: the rectangle of a block is compact.
* `FieldTheoryResults.Orbifold.exists_matching`: **the matching diffeomorphism**.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- The rectangle of a block is compact. -/
theorem IsBlock.isCompact_image {g : ℕ} {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsBlock o g e) :
    IsCompact (e '' holedRect g) := by
  obtain ⟨d, hd, -, h⟩ := he
  exact (isCompact_holedRect g).image_of_continuousOn fun x hx =>
    (h x (self_subset_thickening hd _ hx)).1.contMDiffAt.continuousAt.continuousWithinAt

variable [T2Space M] [BoundarylessManifold I M]

/-- **The matching diffeomorphism** of two oriented embeddings of a ball into a connected open
set. -/
theorem exists_matching {W : Set M} (hWo : IsOpen W) (hW : IsPreconnected W)
    {c : EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (hδ : 0 < δ) {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → M} (h₁i : InjOn Q₁ (ball c δ))
        (h₂i : InjOn Q₂ (ball c δ))
    (h₁ : ∀ x ∈ ball c δ, Q₁ x ∈ W ∧ IsLocalDiffeomorphAt (𝓡 3) I ∞ Q₁ x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o Q₁ x)
    (h₂ : ∀ x ∈ ball c δ, Q₂ x ∈ W ∧ IsLocalDiffeomorphAt (𝓡 3) I ∞ Q₂ x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o Q₂ x) :
    ∃ (h : M ≃ₘ^∞⟮I, I⟯ M) (C : Set M) (ρ : ℝ), o.Preserves o h ∧ IsCompact C ∧ C ⊆ W ∧
      (∀ y ∉ C, h y = y) ∧ 0 < ρ ∧ ρ ≤ δ ∧ ∀ x ∈ ball c ρ, h (Q₁ x) = Q₂ x := by
  obtain ⟨f, hfl, hfi, hfo, hf0, hf⟩ := exists_oriented_disc c hδ
  obtain ⟨h, ho, ⟨C, hC, hCW, hfix⟩, hball⟩ :=
    Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected o hWo hW
      (fun x _ => BoundarylessManifold.isInteriorPoint) (i := Q₁ ∘ f) (i' := Q₂ ∘ f)
      (fun v => IsLocalDiffeomorphAt.comp (hf := hfl v) (hg := (h₁ _ (hf v)).2.1))
      (fun v w e => hfi (h₁i (hf v) (hf w) e))
      (fun v => (h₁ _ (hf v)).2.2.comp (hfo v) ((h₁ _ (hf v)).2.1.mdifferentiableAt (by simp))
        ((hfl v).mdifferentiableAt (by simp)))
      (fun v => (h₁ _ (hf v)).1)
      (fun v => IsLocalDiffeomorphAt.comp (hf := hfl v) (hg := (h₂ _ (hf v)).2.1))
      (fun v w e => hfi (h₂i (hf v) (hf w) e))
      (fun v => (h₂ _ (hf v)).2.2.comp (hfo v) ((h₂ _ (hf v)).2.1.mdifferentiableAt (by simp))
        ((hfl v).mdifferentiableAt (by simp)))
      (fun v => (h₂ _ (hf v)).1)
  obtain ⟨ρ, hρ, hρf⟩ := Metric.isOpen_iff.1
    (hfl.isLocalHomeomorph.isOpenMap _ (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 1)))
        c
    ⟨0, mem_ball_self one_pos, hf0⟩
  refine ⟨h, C, min ρ δ, ho o, hC, hCW, hfix, lt_min hρ hδ, min_le_right _ _, fun x hx => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hρf (ball_subset_ball (min_le_left _ _) hx)
  exact hball v (ball_subset_closedBall hv)

end FieldTheoryResults.Orbifold

end
