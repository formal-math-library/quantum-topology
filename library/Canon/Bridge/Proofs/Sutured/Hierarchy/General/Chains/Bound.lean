/-
A bound on the chains of stages inside a compact set.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Termination

/-!
# Chains of stages in a compact set are short

In a connected 3-manifold whose spheres bound balls the chains of stages whose first stage lies in
a given compact set have bounded length: among the chains of one length meshed by a complex around
the compact set one of least weight has normal traces, and if it is long some stage is plain,
which it cannot be.

## Main results

* `Canon.Chartwise.exists_forall_length_le`
-/

open Set Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Inside a mesh without holes in an open set whose spheres bound balls chains of stages have
bounded length. -/
theorem exists_forall_length_le_of_isMesh {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {φ : E → N} {O : Set N} (hO : IsOpen O)
    (hB : SpheresBoundBalls O) (hK : IsMesh K φ) (hKO : φ '' K.space ⊆ O)
    (hKB : ∀ B, IsCompact B → B ⊆ O → frontier B ⊆ φ '' K.space → B ⊆ φ '' K.space) :
    ∃ L : ℕ, ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle) (n : ℕ),
      IsStageChain O s g n → {x | 0 ≤ s 0 x} ⊆ interior (φ '' K.space) → n ≤ L := by
  classical
  obtain ⟨L, hL⟩ := exists_forall_exists_isPlainStage (O := O) (φ := φ) hK.finite
  refine ⟨L, fun s g n hsn hzK => ?_⟩
  by_contra hn
  have hc : IsStageChain O s g (L + 1) := hsn.mono (Nat.lt_of_not_le hn)
  obtain ⟨Φ, hΦ, hΦ', hΦO, hmesh, -, -⟩ := hc.exists_isMeshed hO hK hKO hzK
  let P : ℕ → Prop := fun w => ∃ (h : ℕ → N → ℝ) (g' : ℕ → N → Circle),
    IsStageChain O h g' (L + 1) ∧ IsMeshed K φ h (L + 1) ∧
      stageWeight K (fun j => h j ∘ φ) (L + 1) = w
  have hP : ∃ w, P w := ⟨_, _, _, hc.comp hΦ hΦ' hΦO, hmesh, rfl⟩
  obtain ⟨h₀, g₀, hc₀, hm₀, hw₀⟩ := Nat.find_spec hP
  obtain ⟨h, g', hc', hm, hw, hD⟩ := hc₀.exists_hasDiscPieces hO hB hKO hKB hm₀
  have hnormal : HasNormalTraces K (fun j => h j ∘ φ) (L + 1) := by
    intro j hj t ht ht3 p hp q hq hpq a ha b hb hab
    by_contra hne
    obtain ⟨h₂, g₂, hc₂, hm₂, hlt⟩ := hc'.exists_stageWeight_lt_of_returningArc hO hKO hm ht ht3
      hp hq hpq hj ha.2 hb (Ne.symm hne) ha.1 hab
    exact Nat.find_min hP ((hlt.trans_le hw).trans_eq hw₀) ⟨h₂, g₂, hc₂, hm₂, rfl⟩
  obtain ⟨j, hj₀, hj, hp⟩ := hL h g' (L + 1) (Nat.lt_succ_self L) hc' hm hnormal
  obtain ⟨a, b, hg, ha, hb⟩ := hc'.exists_gap_off_next_edge hKO hm hD hj₀ hj hp
  exact (hg.apply_succ_eq_zero hc' hKO hm hD hj₀ hj hp).elim ha hb

/-- In a connected manifold whose spheres bound balls the chains of stages whose first stage lies
in a compact set have bounded length. -/
theorem exists_forall_length_le [ConnectedSpace N] (hB : SpheresBoundBalls (univ : Set N))
    {C : Set N} (hC : IsCompact C) :
    ∃ L : ℕ, ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle) (n : ℕ),
      IsStageChain univ s g n → {x | 0 ≤ s 0 x} ⊆ C → n ≤ L := by
  obtain ⟨x⟩ : Nonempty N := inferInstance
  obtain ⟨n, K, φ, hK, hsK, hKB⟩ :=
    exists_isMesh_around (hC.union isCompact_singleton) ⟨x, Or.inr (mem_singleton x)⟩
  obtain ⟨L, hL⟩ := exists_forall_length_le_of_isMesh isOpen_univ hB hK (subset_univ _)
    fun B hB _ => hKB B hB
  exact ⟨L, fun s g m hsn hsC =>
    hL s g m hsn (hsC.trans (subset_union_left.trans hsK))⟩

end Canon.Chartwise
