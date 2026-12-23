/-
Normal fibred submanifolds straight in thin balls.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.CuttingExists

/-!
# Thin position

To compare two normal fibred submanifolds the slabs are thinned by one factor: then both are
products up to height two, meet the discs in straightened chords and the balls in walls, and they
are normal against the thin system.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.ThinPosition`: a normal fibred submanifold with straightened
  chords and walls.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsNormalFibred.nonempty_thinPosition`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P C : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A normal fibred submanifold that is a product up to height two, with straightened chords and
walls in the balls. -/
structure ThinPosition (D : DiscSystem P m) (C : Set X) where
  isNormal : D.IsNormalFibred C
  slab_mem_iff : ∀ i z (t : ℝ), |t| ≤ 2 → (D.slab i (z, t) ∈ C ↔ D.slab i (z, 0) ∈ C)
  /-- The straightened chords of the frontier. -/
  chords : Chords D (frontier C ∪ ∅)
  /-- The walls of the frontier in the balls. -/
  walls : Walls chords

variable [T2Space X] [CompactSpace X]

/-- **Thin position exists for every small width.** -/
theorem IsNormalFibred.nonempty_thinPosition (hX : IsPared P) (hD : D.IsPrime)
    (hC : D.IsNormalFibred C) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (h4 : ε ≤ 1 / 4) :
    Nonempty ((D.thin h0 h1).ThinPosition C) := by
  classical
  have habs : ∀ t : ℝ, |t| ≤ 2 → |ε * t| < 1 := fun t ht => by
    rw [abs_mul, abs_of_pos h0]
    nlinarith [abs_nonneg t]
  have hslab : ∀ i z (t : ℝ), |t| ≤ 2 → ((D.thin h0 h1).slab i (z, t) ∈ C ↔
      (D.thin h0 h1).slab i (z, 0) ∈ C) := fun i z t ht => by
    rw [hC.thin_slab_mem_iff h0 h1 i z (by nlinarith [abs_nonneg t]),
      hC.thin_slab_mem_iff h0 h1 i z (by norm_num)]
  -- the frontier annuli
  obtain ⟨k₀, a, H, hfr⟩ := exists_isBandFamily_frontier (l := 0) (q := fun j => j.elim0)
    hX.subset_boundary hC.isFibred ⟨fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
      fun i => i.elim (fun i => i.elim0) fun j => j.elim0⟩ fun j => j.elim0
  have hk : ∀ i, D.sides i ≠ 0 := fun i => by have := hD.two_le_sides i; omega
  -- the chords
  let T : Fin m → Set (closedBall (0 : ℂ) 1) := D.middleTrace (frontier C)
  let κ := Σ i, ↥(connectedComponentIn (T i) '' T i)
  have : ∀ i, Finite ↥(connectedComponentIn (T i) '' T i) := fun i =>
    (hC.finite_chords i).to_subtype
  have harc : ∀ k : κ, ∃ β : C(I, closedBall (0 : ℂ) 1), IsEmbedding β ∧ range β = k.2.1 ∧
      β 0 ∈ D.edges k.1 ∧ β 1 ∈ D.edges k.1 ∧
      β 1 ∉ connectedComponentIn (D.edges k.1) (β 0) ∧
      ∀ s, ‖(β s : ℂ)‖ = 1 → s = 0 ∨ s = 1 := by
    rintro ⟨i, _, z, hz, rfl⟩
    exact hC.chord i z hz
  choose β hβ hβr hβ0 hβ1 hβne hβrim using harc
  have hβT : ∀ k u, D.slab k.1 (β k u, 0) ∈ frontier C := fun k u => by
    obtain ⟨z, hz, e⟩ := k.2.2
    exact connectedComponentIn_subset (T k.1) z (((hβr k).trans e.symm).subset (mem_range_self u))
  have hfront : ∀ i z (t : ℝ), |t| ≤ 2 → ((D.thin h0 h1).slab i (z, t) ∈ frontier C ∪ ∅ ↔
      ∃ k : κ, k.1 = i ∧ z ∈ range (β k)) := by
    intro i z t ht
    rw [union_empty]
    refine (hC.slab_mem_frontier_iff i z (habs t ht)).trans ⟨fun hz => ?_, ?_⟩
    · refine ⟨⟨i, _, z, hz, rfl⟩, rfl, ?_⟩
      rw [hβr]
      exact mem_connectedComponentIn hz
    · rintro ⟨k, rfl, u, rfl⟩
      exact hβT k u
  obtain ⟨K⟩ := exists_straight_chords (D.thin h0 h1) (S := frontier C ∪ ∅) (fun k : κ => k.1) β hβ
    (fun k u => ⟨hβrim k u, by
      rintro (rfl | rfl)
      exacts [(hβ0 k).1, (hβ1 k).1]⟩) (by
      rintro ⟨i, Q, z, hz, rfl⟩ ⟨i', Q', z', hz', rfl⟩ hne (rfl : i = i')
      refine disjoint_left.2 fun x hx hx' => hne ?_
      rw [hβr] at hx hx'
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext
        ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm))))
    hfront (fun k u hu => by
      have hP : D.slab k.1 (β k u, 0) ∈ P := (D.slab_mem_iff _ _).2 (by
        rcases hu with rfl | rfl
        exacts [hβ0 k, hβ1 k])
      refine im_pow_pos_of_slab_mem (hk _) (t := 0) ⟨hP, ?_⟩
      obtain ⟨j, p, hp⟩ := mem_iUnion.1 (hfr.symm.subset (hβT k u))
      rw [← hp] at hP ⊢
      exact (H.annulus_end j (((H.annulus j).2.2 p).1 hP)).2) hβne
  -- the walls
  obtain ⟨n, c, hce, hcP, hcU, hcd, hcs, hcp, hcv, hcol, hends⟩ :=
    hC.exists_frontier_pieces hX H hfr h0
    h1 h4 isClosed_empty rfl (disjoint_empty _) K
  obtain ⟨𝒲⟩ := K.nonempty_walls c hce hcP (by rw [hcU, union_empty]) hcd hcs hcp hcv hcol
  refine ⟨⟨⟨hC.isFibred, fun i z t ht => hslab i z t (ht.trans one_le_two), ?_, ?_, ?_⟩, hslab, K,
    𝒲⟩⟩
  · have e : ∀ i, (D.thin h0 h1).middleTrace (frontier C) i = T i := fun i =>
      ext fun z => by simp only [middleTrace, thin, mul_zero]; rfl
    intro i
    rw [e]
    exact hC.finite_chords i
  · have e : ∀ i, (D.thin h0 h1).middleTrace (frontier C) i = T i := fun i =>
      ext fun z => by simp only [middleTrace, thin, mul_zero]; rfl
    intro i z hz
    rw [e] at hz ⊢
    exact hC.chord i z hz
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.1 (hcU.symm.subset hx)
  have hcomp : range (c p) = connectedComponentIn (frontier C ∩ (D.thin h0 h1).cut) x := by
    rw [← hcU]
    exact (connectedComponentIn_iUnion_eq_of_pairwise_disjoint
      (fun q => isConnected_range (c q).continuous)
      (fun q => (isCompact_range (c q).continuous).isClosed) hcd hp).symm
  obtain ⟨v, hne, hv⟩ := hends p
  exact ⟨c p, v false, v true, hne, hce p, hcomp, fun s => hv false s, fun s => hv true s, hcP p⟩

end SkeinStructure.Guts.DiscSystem

end
