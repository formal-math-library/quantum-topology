/-
Open embeddings of three-manifolds made smooth on compact sets.
-/
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph

/-!
# Straightening an open embedding

By Moise's theorem an open embedding of a smooth three-manifold in another becomes a local
diffeomorphism on a given compact set after a homeomorphism of the target which is supported in the
image of a compact set.  So bicollared spheres and balls may be taken smooth.

* `KneserMilnor.exists_homeomorph_regular`
-/

noncomputable section

open Set Filter Topology Metric Function TopologicalSpace
open scoped Manifold ContDiff

namespace KneserMilnor

open Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- An open embedding of smooth three-manifolds is made a local diffeomorphism on a compact set by
a homeomorphism of the target which moves only points in the image of a compact set. -/
theorem exists_homeomorph_regular [T2Space M] [T2Space N] {f : M → N} (hf : IsOpenEmbedding f)
    {C : Set M} (hC : IsCompact C) :
    ∃ (Ψ : N ≃ₜ N) (D : Set M), IsCompact D ∧ (∀ y ∉ f '' D, Ψ y = y) ∧
      C ⊆ regularSet (Ψ ∘ f) := by
  classical
  let U : Opens N := ⟨range f, hf.isOpen_range⟩
  let F : M ≃ₜ U := hf.isEmbedding.toHomeomorph
  choose ι hι hιd hι0 using fun x : M => exists_isOpenEmbedding_apply_zero x
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, 0, mem_ball_self (by norm_num), hι0 x⟩
  have key : ∀ t : Finset M, ∃ (T : M ≃ₜ M) (D : Set M), IsCompact D ∧ (∀ p ∉ D, T p = p) ∧
      ⋃ x ∈ t, ι x '' closedBall 0 (1 / 2) ⊆ regularSet (T.trans F) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨.refl M, ∅, isCompact_empty, fun _ _ => rfl, by simp⟩
    | @insert a t _ ih =>
      obtain ⟨T, D, hD, hTD, hT⟩ := ih
      obtain ⟨S, -, -, -, hS, -, hS'⟩ := exists_regular_union (hι a) (hιd a) (T.trans F)
        (P := ⋃ x ∈ t, ι x '' closedBall 0 (1 / 2))
        (t.finite_toSet.isClosed_biUnion fun x _ =>
          ((isCompact_closedBall _ _).image (hι x).continuous).isClosed) hT
        (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨S.trans T, D ∪ ι a '' closedBall 0 1,
        hD.union ((isCompact_closedBall _ _).image (hι a).continuous), fun p hp => ?_, ?_⟩
      · rw [mem_union, not_or] at hp
        rw [Homeomorph.trans_apply, hS p hp.2, hTD p hp.1]
      · rw [Finset.set_biUnion_insert, union_comm (ι a '' _)]
        exact hS'
  obtain ⟨T, D, hD, hTD, hT⟩ := key t
  obtain ⟨Ψ, hΨf, hΨ⟩ := Canon.exists_homeomorph_extend hf T hD hTD
  refine ⟨Ψ, D, hD, hΨ, fun x hx => ?_⟩
  obtain ⟨a, ha, y, hy, rfl⟩ := mem_iUnion₂.1 (ht hx)
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (T.trans F) (ι a y) :=
    hT (mem_iUnion₂.2 ⟨a, ha, y, ball_subset_closedBall hy, rfl⟩)
  have h2 := h1.comp (K := 𝓡 3) (P := N) (U.isLocalDiffeomorph_val _)
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun z => hΨf z)

end KneserMilnor
