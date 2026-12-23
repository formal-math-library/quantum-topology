/-
Finitely many classes of flat bundles with a given restriction.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.FiniteGauge.BundleIntegral

/-!
# Finitely many flat bundles with a given restriction

On a compact, locally path-connected, semilocally simply connected space `X` the path transports
with values in a finite group `G` that have a given pull-back along a continuous map `i` from a
compact locally path-connected space fall into finitely many classes under the gauge
transformations that are `1` on the range of `i`.

The space `X` has a finite cover by path-connected open sets `V c`, each with a marked point
`c`, such that the union of two members that meet is relatively simply connected.  By
`PathTransport.exists_eq_gauge_of_cover` a path transport is determined, up to a gauge
transformation that is `1` at the marked points, by its values on the paths between marked
points inside the union of two members that meet, and there is one such value for each pair of
members.

## Main results

* `FiniteGauge.finite_quotient_gaugeSetoid`: finitely many classes of flat bundles with a given
  restriction.
-/

open Set Topology

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G]

/-- **Finitely many flat bundles with a given restriction.**  Let `X` be a compact, locally
path-connected, semilocally simply connected space, `G` a finite group and `i` a continuous map
to `X` from a compact locally path-connected space.  The path transports on `X` with a given
pull-back along `i` fall into finitely many classes under the gauge transformations that are
`1` on the range of `i`. -/
theorem finite_quotient_gaugeSetoid {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [R1Space X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) [CompactSpace Y] [LocallyPathConnectedSpace Y]
    [Finite G] (i : C(Y, X)) (τ : PathTransport Y G) (C : Set (PathTransport X G))
    (hC : ∀ ρ ∈ C, ρ.comap i = τ) : Finite (Quotient (gaugeSetoid (Set.range i) C)) := by
  classical
  obtain ⟨t, V, hVo, hpc, hc, ht, hV⟩ := hX.exists_finite_cover
  have ht' : ∀ x, ∃ c ∈ (t : Set X), x ∈ V c := fun x => by
    have hx : x ∈ ⋃ c ∈ t, V c := ht ▸ mem_univ x
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp hx
    exact ⟨c, hct, hxc⟩
  choose lab hlab hmem using ht'
  -- finitely many points of `Y`, one at least in each path component
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun y : Y => pathComponent y)
    fun y => (IsOpen.pathComponent y).mem_nhds (mem_pathComponent_self y)
  let r : ∀ (c x : X), x ∈ V c → Path c x := RelSimplyConnectedCover.refPath hpc hc
  have hr : ∀ (c x : X) (hx : x ∈ V c) (u), r c x hx u ∈ V c :=
    RelSimplyConnectedCover.refPath_mem hpc hc
  -- the invariants of a path transport: its values on one path for each pair of members of
  -- the cover that meet, and on one path to the image of each chosen point of `Y`
  let T : PathTransport X G → t × t → G := fun ρ p =>
    if hne : (V p.1 ∩ V p.2).Nonempty then
      ρ.toFun ((r p.1 hne.some hne.some_mem.1).trans (r p.2 hne.some hne.some_mem.2).symm)
    else 1
  let E : PathTransport X G → s → G := fun ρ y => ρ.toFun (r (lab (i y)) (i y) (hmem (i y)))
  refine Finite.of_injective
    (fun q : Quotient (gaugeSetoid (Set.range i) C) => (T q.out.1, E q.out.1)) fun q q' hq => ?_
  obtain ⟨hqT, hqE⟩ := Prod.mk.inj hq
  obtain ⟨h, h1, hρ⟩ := PathTransport.exists_eq_gauge_of_cover hVo hpc hc
    (fun x => ⟨lab x, hlab x, hmem x⟩) hV q.out.1 q'.out.1 (by
      intro j hj k hk hne γ hγ
      have hTσ : ∀ σ : PathTransport X G, T σ (⟨j, hj⟩, ⟨k, hk⟩) = σ.toFun
          ((r j hne.some hne.some_mem.1).trans (r k hne.some hne.some_mem.2).symm) :=
        fun σ => dif_pos hne
      have e := congrFun hqT (⟨j, hj⟩, ⟨k, hk⟩)
      rw [hTσ, hTσ] at e
      have hγ' : γ.Homotopic
          ((r j hne.some hne.some_mem.1).trans (r k hne.some hne.some_mem.2).symm) :=
        hV j k hne _ _ hγ fun u => by
          have hu : ((r j hne.some hne.some_mem.1).trans (r k hne.some hne.some_mem.2).symm) u ∈
              range ((r j hne.some hne.some_mem.1).trans (r k hne.some hne.some_mem.2).symm) :=
            mem_range_self u
          rw [Path.trans_range, Path.symm_range] at hu
          rcases hu with ⟨u', hu'⟩ | ⟨u', hu'⟩
          · exact Or.inl (hu' ▸ hr _ _ _ u')
          · exact Or.inr (hu' ▸ hr _ _ _ u')
      rw [q.out.1.map_homotopic hγ', q'.out.1.map_homotopic hγ', e])
  have hi : ∀ x ∈ Set.range i, h x = 1 := by
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ ⋃ y₀ ∈ s, pathComponent y₀ := hs ▸ mem_univ y
    obtain ⟨y₀, hy₀, hyy₀⟩ := mem_iUnion₂.mp hy
    let β : Path y₀ y := Joined.somePath hyy₀
    have hβ : q.out.1.toFun (β.map i.continuous) = q'.out.1.toFun (β.map i.continuous) := by
      have e₁ := congrArg (fun σ : PathTransport Y G => σ.toFun β) (hC _ q.out.2)
      have e₂ := congrArg (fun σ : PathTransport Y G => σ.toFun β) (hC _ q'.out.2)
      exact e₁.trans e₂.symm
    have hE : q.out.1.toFun (r (lab (i y₀)) (i y₀) (hmem (i y₀))) =
        q'.out.1.toFun (r (lab (i y₀)) (i y₀) (hmem (i y₀))) := congrFun hqE ⟨y₀, hy₀⟩
    have e := congrArg (fun σ : PathTransport X G =>
      σ.toFun ((r (lab (i y₀)) (i y₀) (hmem (i y₀))).trans (β.map i.continuous))) hρ
    simp only [PathTransport.gauge_toFun, PathTransport.map_trans, h1 _ (hlab (i y₀)), inv_one,
      one_mul, ← hβ, ← hE] at e
    exact (mul_eq_left.mp e.symm)
  rw [← q.out_eq, ← q'.out_eq]
  exact Quotient.sound ⟨h, hi, hρ⟩

end FiniteGauge
