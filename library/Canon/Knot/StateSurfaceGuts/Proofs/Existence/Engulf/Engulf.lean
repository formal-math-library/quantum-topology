/-
Normal fibred submanifolds go into a realisation of the chords.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Containment
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Motion
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Targets
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.ThinRealises

/-!
# Engulfing

In thin position the chords of the frontier of a normal fibred submanifold have targets in a
realisation of the greatest set of chords.  An isotopy keeping `P` moves the frontier into the
interior of the realisation at these targets, and then the whole submanifold is inside.

## Main results

* `SkeinStructure.Guts.exists_keepsSet_subset_of_realises`
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P C C₀ : Set X} {m : ℕ}
  {D : DiscSystem P m}

/-- In thin position a submanifold moves into a realisation. -/
theorem DiscSystem.ThinPosition.exists_keepsSet_subset (T : D.ThinPosition C)
    (T₀ : D.ThinPosition C₀) (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hr : Realises D C₀) :
    ∃ h, KeepsSet P h ∧ h 1 '' C ⊆ C₀ := by
  obtain ⟨τ, hedge, hτ, hgap, hreg, hord⟩ :=
    DiscSystem.ThinPosition.exists_targets T T₀ hX hP hm hD h2 hr
  set K := T.chords with hK
  -- a chord lies in one component of the section
  have hchord : ∀ k u, K.chord k u ∈
      connectedComponentIn (D.middleTrace C (K.disc k)) (K.chord k 0) := fun k u => by
    refine (isPreconnected_range (K.chord k).continuous).subset_connectedComponentIn ⟨0, rfl⟩ ?_
      ⟨u, rfl⟩
    rintro _ ⟨v, rfl⟩
    exact T.isNormal.isFibred.1.frontier_subset
      ((union_empty _).subset (K.slab_chord_mem k v (t := 0) (by norm_num)))
  have hwalls : ∀ p, ∃ y, ∀ a : I, a = 0 ∨ a = 1 →
      (∀ l b, K.IsEnd ((T.walls.wall p).comp ⟨fun u => (a, u), by fun_prop⟩) l b →
        D.side (K.disc l) b (τ (K.disc l) (K.chord l 0)) ∈ D.region C₀ y) ∧
      ((∀ u, T.walls.wall p (a, u) ∈ parabolic P) →
        ∀ u, T.walls.wall p (a, u) ∈ interior C₀ ∩ D.region C₀ y) := by
    intro p
    have hsub : range (T.walls.wall p) ⊆ C ∩ D.cut := fun y hy =>
      ⟨T.isNormal.isFibred.1.frontier_subset (T.iUnion_wall.subset (mem_iUnion.2 ⟨p, hy⟩)).1,
        (T.iUnion_wall.subset (mem_iUnion.2 ⟨p, hy⟩)).2⟩
    have hnp : ∀ a : I, ¬ ∀ u, T.walls.wall p (a, u) ∈ parabolic P := fun a h =>
      DiscSystem.notMem_parabolic_of_mem_frontier hX T.isNormal.isFibred
        (T.iUnion_wall.subset (mem_iUnion.2 ⟨p, mem_range_self (a, (0 : I))⟩)).1 (h 0)
    -- an end of a wall
    have hend : ∀ {a : I} {l b}, K.IsEnd ((T.walls.wall p).comp ⟨fun u => (a, u), by fun_prop⟩)
        l b → ∃ v, D.side (K.disc l) b (K.chord l v) = T.walls.wall p (a, 0) := by
      intro a l b h
      rcases h with h | h
      exacts [⟨0, (h 0).symm⟩, ⟨_, (h 0).symm⟩]
    obtain ⟨l₀, b₀, h₀⟩ := (T.walls.vertical p 0 (Or.inl rfl)).resolve_right
      fun h => hnp 0 fun u => (h.1 u).1
    refine ⟨D.side (K.disc l₀) b₀ (τ (K.disc l₀) (K.chord l₀ 0)), fun a _ =>
      ⟨fun l b hl => hreg _ _ _ _ _ _ ?_, fun h => absurd h (hnp a)⟩⟩
    obtain ⟨v, hv⟩ := hend h₀
    obtain ⟨v', hv'⟩ := hend hl
    have hwall : T.walls.wall p (a, 0) ∈ D.region C (T.walls.wall p (0, 0)) :=
      (isPreconnected_range (T.walls.wall p).continuous).subset_connectedComponentIn
        (mem_range_self _) hsub (mem_range_self _)
    rw [← hv, ← hv'] at hwall
    have h0 := hchord l₀ v
    have h1 := hchord l v'
    exact DiscSystem.ThinPosition.side_mem_region_congr T
      (by rw [← connectedComponentIn_eq h0]
          exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h0⟩))
      (by rw [← connectedComponentIn_eq h1]
          exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h1⟩)) hwall
  obtain ⟨h, Φ, hh, hΦ, hΦedge, hΦchord, hS⟩ :=
    T₀.exists_keepsSet_chords_walls hX hP hm hD T.walls
      (fun k => τ (K.disc k) (K.chord k 0))
      (fun k u _ j hj => hedge _ _ ⟨_, hchord k u, hj⟩)
      (fun i j k k' u u' θ θ' φ φ' hk hk' hI e e' hlt hφ hφ' => by
        subst hk
        have h' := hchord k' u'
        rw [hk', e'] at h'
        rw [hk'] at hφ' ⊢
        exact hord _ j _ _ θ θ' φ φ' hI hlt (e ▸ hchord k u) h' hφ hφ')
      hwalls
  refine ⟨h, hh, T.image_subset_of_rim T₀ hX hm hΦ
    ((image_mono subset_union_left).trans hS) fun i z hz hzC =>
      T.rim_mem_of_targets T₀ hD τ hτ hgap Φ hΦedge (fun i z hz => ?_) hz hzC⟩
  obtain ⟨k, rfl, u, rfl⟩ := (K.slab_mem_iff i z 0 (by norm_num)).1 (Or.inl hz)
  have h0 := hchord k u
  have hz0 := connectedComponentIn_nonempty_iff.1 ⟨_, h0⟩
  rw [← connectedComponentIn_eq (hτ _ _ hz0 _ h0)]
  exact hΦchord k u

/-- **Normal fibred submanifolds go into a realisation.** -/
theorem exists_keepsSet_subset_of_realises (hX : IsPared P)
    (hP : Manifold3.IsIncompressiblePair P) (hm : 0 < m) (D : DiscSystem P m) (hD : D.IsPrime)
    (h2 : D.HasTwoSides) (h₀ : D.IsNormalFibred C₀) (hr : Realises D C₀)
    (hC : D.IsNormalFibred C) : ∃ h, KeepsSet P h ∧ h 1 '' C ⊆ C₀ := by
  have := hX.compactSpace
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) < 1 := by norm_num
  obtain ⟨T⟩ := hC.nonempty_thinPosition hX hD h0 h1 le_rfl
  obtain ⟨T₀⟩ := h₀.nonempty_thinPosition hX hD h0 h1 le_rfl
  exact T.exists_keepsSet_subset T₀ hX hP hm (DiscSystem.IsPrime.thin h0 h1 hD) (h2.thin h0 h1)
    (hr.thin h₀ h0 h1)

end SkeinStructure.Guts

end
