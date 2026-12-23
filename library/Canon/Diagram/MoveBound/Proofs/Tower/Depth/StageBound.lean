/-
Chains of stages inside a mesh are shorter than a linear bound in the mesh.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Termination

/-!
# A linear bound for chains of stages

The termination of the hierarchy gives each mesh a bound on the chains of stages inside it.  Here
the bound is explicit: ten times the number of faces of the mesh, and one.

## Main results

* `LowDimensionalTopology.Tower.exists_isPlainStage_of_lt`: the count of vertices and switches.
* `LowDimensionalTopology.Tower.stageChain_length_le`: the bound.

This file contains auxiliary lemmas only.
-/

open Set Geometry
open Canon Canon.Chartwise
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Tower

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {φ : E → N} {O : Set N} {h : ℕ → N → ℝ} {g : ℕ → N → Circle}
  {n : ℕ}

/-- With more stages than ten times the faces of the mesh, and one, some stage is plain. -/
theorem exists_isPlainStage_of_lt [DecidableEq E] (hK : K.faces.Finite)
    (hc : IsStageChain O h g n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun i => h i ∘ φ) n) (hn : 10 * hK.toFinset.card + 1 < n) :
    ∃ j, 1 ≤ j ∧ j < n ∧ IsPlainStage K (fun i => h i ∘ φ) j := by
  classical
  by_contra hno
  simp only [not_exists, not_and] at hno
  let V := hK.toFinset.filter fun s => s.card = 1
  let S := (hK.toFinset.filter fun s => s.card = 3).biUnion fun s =>
    (s ×ˢ s).image fun x => (s, x)
  have hcode : ∀ j ∈ Finset.Ico 1 n, ∃ t ∈ V.disjSum S, Sum.elim
      (fun u : Finset E => ∀ v, u = {v} → 0 ≤ h j (φ v) ∧ h (j + 1) (φ v) ≤ 0)
      (fun x => IsSwitch K (fun i => h i ∘ φ) j x.1 x.2.1 x.2.2) t := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    by_contra hnone
    simp only [not_exists, not_and] at hnone
    refine hno j hj.1 hj.2 (hc.isPlainStage hm hN hj.1 hj.2 (fun v hv hv' =>
      hnone (.inl {v}) (Finset.inl_mem_disjSum.2 (Finset.mem_filter.2
        ⟨hK.mem_toFinset.2 hv, Finset.card_singleton v⟩))
        fun w hw => Finset.singleton_inj.1 hw ▸ hv') fun s hs p q hsw => ?_)
    obtain ⟨hpq, r, -, -, -, -, -, -, hpr, hqr, hseq, -⟩ := id hsw
    refine hnone (.inr (s, p, q)) (Finset.inr_mem_disjSum.2 (Finset.mem_biUnion.2
      ⟨s, Finset.mem_filter.2 ⟨hK.mem_toFinset.2 hs, ?_⟩, Finset.mem_image.2
        ⟨(p, q), Finset.mem_product.2 ⟨hseq ▸ by simp, hseq ▸ by simp⟩, rfl⟩⟩)) hsw
    exact hseq ▸ Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  choose! code hcodeT hcode using hcode
  have hle : (Finset.Ico 1 n).card ≤ (V.disjSum S).card := by
    refine Finset.card_le_card_of_injOn code (fun j hj => hcodeT j hj) ?_
    have aux : ∀ j ∈ Finset.Ico 1 n, ∀ k ∈ Finset.Ico 1 n, code j = code k → ¬ j < k := by
      intro j hj k hk he hlt
      have h₁ := hcode j hj
      have h₂ := hcode k hk
      rw [← he] at h₂
      have hjk := hcodeT j hj
      rw [Finset.mem_Ico] at hj hk
      generalize code j = t at h₁ h₂ hjk
      rcases t with u | ⟨s, p, q⟩
      · rw [Finset.inl_mem_disjSum, Finset.mem_filter, hK.mem_toFinset] at hjk
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hjk.2
        exact hc.not_vertex_mem hm hjk.1 hj.2 hk.2 hlt (h₁ v rfl).2 (h₂ v rfl).1
      · simp only [Finset.inr_mem_disjSum, S, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_image, Prod.ext_iff] at hjk
        obtain ⟨_, hs, _, -, rfl, -⟩ := hjk
        exact IsSwitch.not_lt_stage hc hm hN (hK.mem_toFinset.1 hs.1) hj.1 hlt hk.2 h₁ h₂
    exact fun j hj k hk he => le_antisymm (not_lt.1 (aux k hk j hj he.symm))
      (not_lt.1 (aux j hj k hk he))
  have hS : S.card ≤ 9 * hK.toFinset.card := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 9 fun s hs => ?_).trans ?_)
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, (Finset.mem_filter.1 hs).2]
    · rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
  have hV : V.card ≤ hK.toFinset.card := Finset.card_filter_le _ _
  rw [Nat.card_Ico, Finset.card_disjSum] at hle
  omega

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- **The bound**: in an open set whose spheres bound balls, a chain of stages whose first lies
inside a mesh without holes has length at most ten times the faces of the mesh, and one. -/
theorem stageChain_length_le (hO : IsOpen O) (hB : SpheresBoundBalls O) (hK : IsMesh K φ)
    (hKO : φ '' K.space ⊆ O)
    (hKB : ∀ B, IsCompact B → B ⊆ O → frontier B ⊆ φ '' K.space → B ⊆ φ '' K.space)
    (hc : IsStageChain O h g n) (hzK : {x | 0 ≤ h 0 x} ⊆ interior (φ '' K.space)) :
    n ≤ 10 * hK.finite.toFinset.card + 1 := by
  classical
  by_contra hn
  obtain ⟨Φ, hΦ, hΦ', hΦO, hmesh, -, -⟩ := hc.exists_isMeshed hO hK hKO hzK
  let P : ℕ → Prop := fun w => ∃ (h : ℕ → N → ℝ) (g' : ℕ → N → Circle),
    IsStageChain O h g' n ∧ IsMeshed K φ h n ∧ stageWeight K (fun j => h j ∘ φ) n = w
  have hP : ∃ w, P w := ⟨_, _, _, hc.comp hΦ hΦ' hΦO, hmesh, rfl⟩
  obtain ⟨h₀, g₀, hc₀, hm₀, hw₀⟩ := Nat.find_spec hP
  obtain ⟨h₁, g₁, hc₁, hm, hw, hD⟩ := hc₀.exists_hasDiscPieces hO hB hKO hKB hm₀
  have hnormal : HasNormalTraces K (fun j => h₁ j ∘ φ) n := by
    intro j hj t ht ht3 p hp q hq hpq a ha b hb hab
    by_contra hne
    obtain ⟨h₂, g₂, hc₂, hm₂, hlt⟩ := hc₁.exists_stageWeight_lt_of_returningArc hO hKO hm ht ht3
      hp hq hpq hj ha.2 hb (Ne.symm hne) ha.1 hab
    exact Nat.find_min hP ((hlt.trans_le hw).trans_eq hw₀) ⟨h₂, g₂, hc₂, hm₂, rfl⟩
  obtain ⟨j, hj₀, hj, hp⟩ := exists_isPlainStage_of_lt hK.finite hc₁ hm hnormal (not_le.1 hn)
  obtain ⟨a, b, hg, ha, hb⟩ := hc₁.exists_gap_off_next_edge hKO hm hD hj₀ hj hp
  exact (hg.apply_succ_eq_zero hc₁ hKO hm hD hj₀ hj hp).elim ha hb

end LowDimensionalTopology.Tower
