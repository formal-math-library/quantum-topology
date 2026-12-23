/-
Finitely many classes of flat bundles on a compact space.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.GaugeGroup

/-!
# Finitely many flat bundles on a compact space

On a compact, locally path-connected, semilocally simply connected space `X` the path transports
with values in a finite group `G` fall into finitely many classes under gauge transformations.

The space `X` has a finite cover by path-connected open sets `V c`, each with a marked point
`c`, such that the union of two members that meet is relatively simply connected.  A path
transport is determined, up to a gauge transformation that is `1` at the marked points, by its
values on the paths between marked points inside the union of two members that meet, and there
is one such value for each pair of members.

## Main results

* `PathTransport.exists_eq_gauge_of_cover`: two path transports with the same values on the
  paths between the marked points of two members of the cover that meet differ by a gauge
  transformation that is `1` at the marked points.
* `PathTransport.exists_finite_forall_exists_eq_gauge`: finitely many path transports have
  all the path transports as gauge transforms.
-/

open Set Topology

noncomputable section

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- The transport of the reversed path is the inverse of the transport of the path. -/
theorem toFun_symm (τ : PathTransport X G) {x y : X} (γ : Path x y) :
    τ.toFun γ.symm = (τ.toFun γ)⁻¹ := by
  have h := τ.map_trans γ γ.symm
  rw [← τ.map_homotopic ⟨Path.Homotopy.reflTransSymm γ⟩, τ.map_refl] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Let `V c` be path-connected open sets of `X`, each containing its label `c`, those with a
label in `t` covering `X`, such that the union of two of them that meet is relatively simply
connected.  Two path transports with the same values on the paths from `j` to `k` inside
`V j ∪ V k`, for the labels `j`, `k` in `t` whose sets meet, differ by a gauge transformation
that is `1` at the labels in `t`. -/
theorem exists_eq_gauge_of_cover {V : X → Set X} (hVo : ∀ c, IsOpen (V c))
    (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c) {t : Set X}
    (ht : ∀ x, ∃ c ∈ t, x ∈ V c)
    (hV : ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k))
    (ρ ρ' : PathTransport X G)
    (hT : ∀ j ∈ t, ∀ k ∈ t, (V j ∩ V k).Nonempty → ∀ γ : Path j k, (∀ s, γ s ∈ V j ∪ V k) →
      ρ.toFun γ = ρ'.toFun γ) :
    ∃ h : X → G, (∀ c ∈ t, h c = 1) ∧ ρ' = ρ.gauge h := by
  choose lab hlab hmem using ht
  have hself : ∀ c, IsRelSimplyConnected (V c) :=
    RelSimplyConnectedCover.isRelSimplyConnected_self hc hV
  -- the reference path from a label to a point of its set
  let r : ∀ (c x : X), x ∈ V c → Path c x := RelSimplyConnectedCover.refPath hpc hc
  have hr : ∀ (c x : X) (hx : x ∈ V c) (s), r c x hx s ∈ V c :=
    RelSimplyConnectedCover.refPath_mem hpc hc
  let h : X → G := fun x => (ρ.toFun (r (lab x) x (hmem x)))⁻¹ * ρ'.toFun (r (lab x) x (hmem x))
  -- the gauge transformation may be computed with any label
  have key : ∀ k ∈ t, ∀ (x : X) (hx : x ∈ V k),
      h x = (ρ.toFun (r k x hx))⁻¹ * ρ'.toFun (r k x hx) := by
    intro k hk x hx
    have e := hT (lab x) (hlab x) k hk ⟨x, hmem x, hx⟩
      ((r (lab x) x (hmem x)).trans (r k x hx).symm) fun s => by
        have hs : ((r (lab x) x (hmem x)).trans (r k x hx).symm) s ∈
            range ((r (lab x) x (hmem x)).trans (r k x hx).symm) := mem_range_self s
        rw [Path.trans_range, Path.symm_range] at hs
        rcases hs with ⟨s', hs'⟩ | ⟨s', hs'⟩
        · exact Or.inl (hs' ▸ hr _ _ _ s')
        · exact Or.inr (hs' ▸ hr _ _ _ s')
    rw [ρ.map_trans, ρ'.map_trans, toFun_symm, toFun_symm] at e
    change (ρ.toFun (r (lab x) x (hmem x)))⁻¹ * ρ'.toFun (r (lab x) x (hmem x)) = _
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul, ← e]
  -- the transports of a path inside one set, in terms of the reference paths
  have hstep : ∀ (σ : PathTransport X G) (c : X) {a b : X} (γ : Path a b) (ha : a ∈ V c)
      (hb : b ∈ V c), (∀ s, γ s ∈ V c) →
        σ.toFun γ = (σ.toFun (r c a ha))⁻¹ * σ.toFun (r c b hb) := by
    intro σ c a b γ ha hb hγ
    have e : σ.toFun ((r c a ha).trans γ) = σ.toFun (r c b hb) :=
      σ.map_homotopic (hself c _ _ (fun s => by
        have hs : ((r c a ha).trans γ) s ∈ range ((r c a ha).trans γ) := mem_range_self s
        rw [Path.trans_range] at hs
        rcases hs with ⟨s', hs'⟩ | ⟨s', hs'⟩
        · exact hs' ▸ hr _ _ _ s'
        · exact hs' ▸ hγ s') (hr c b hb))
    rw [σ.map_trans] at e
    rw [← e, inv_mul_cancel_left]
  refine ⟨h, fun c hct => ?_, ext' fun {a b} γ => ?_⟩
  · rw [key c hct c (hc c)]
    have e : ∀ σ : PathTransport X G, σ.toFun (r c c (hc c)) = 1 := fun σ => by
      rw [σ.map_homotopic (hself c (r c c (hc c)) (Path.refl c) (hr c c (hc c)) fun _ => hc c),
        σ.map_refl]
    rw [e ρ, e ρ', inv_one, one_mul]
  · refine eq_of_forall_nhds ρ' (ρ.gauge h) (fun x => ⟨V (lab x), (hVo _).mem_nhds (hmem x), ?_⟩) γ
    intro a b γ hγ
    have ha : a ∈ V (lab x) := γ.source ▸ hγ 0
    have hb : b ∈ V (lab x) := γ.target ▸ hγ 1
    rw [gauge_toFun, key _ (hlab x) a ha, key _ (hlab x) b hb,
      hstep ρ' _ γ ha hb hγ, hstep ρ _ γ ha hb hγ]
    group


/-- **Finitely many flat bundles.**  On a compact, locally path-connected, semilocally simply
connected space the path transports with values in a finite group are the gauge transforms of
finitely many of them. -/
theorem exists_finite_forall_exists_eq_gauge [CompactSpace X] [R1Space X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) [Finite G] :
    ∃ s : Set (PathTransport X G), s.Finite ∧
      ∀ ρ : PathTransport X G, ∃ σ ∈ s, ∃ h : X → G, ρ = σ.gauge h := by
  classical
  obtain ⟨t, V, hVo, hpc, hc, ht, hV⟩ := hX.exists_finite_cover
  have ht' : ∀ x, ∃ c ∈ (t : Set X), x ∈ V c := fun x => by
    have hx : x ∈ ⋃ c ∈ t, V c := ht ▸ mem_univ x
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp hx
    exact ⟨c, hct, hxc⟩
  let r : ∀ (c x : X), x ∈ V c → Path c x := RelSimplyConnectedCover.refPath hpc hc
  have hr : ∀ (c x : X) (hx : x ∈ V c) (u), r c x hx u ∈ V c :=
    RelSimplyConnectedCover.refPath_mem hpc hc
  -- the invariants of a path transport: its values on one path for each pair of members of
  -- the cover that meet
  let T : PathTransport X G → t × t → G := fun ρ p =>
    if hne : (V p.1 ∩ V p.2).Nonempty then
      ρ.toFun ((r p.1 hne.some hne.some_mem.1).trans (r p.2 hne.some hne.some_mem.2).symm)
    else 1
  have key : ∀ σ ρ : PathTransport X G, T σ = T ρ → ∃ h : X → G, ρ = σ.gauge h := by
    intro σ ρ hT
    obtain ⟨h, -, hρ⟩ := exists_eq_gauge_of_cover hVo hpc hc ht' hV σ ρ (by
      intro j hj k hk hne γ hγ
      have hTσ : ∀ σ : PathTransport X G, T σ (⟨j, hj⟩, ⟨k, hk⟩) = σ.toFun
          ((r j hne.some hne.some_mem.1).trans (r k hne.some hne.some_mem.2).symm) :=
        fun σ => dif_pos hne
      have e := congrFun hT (⟨j, hj⟩, ⟨k, hk⟩)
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
      rw [σ.map_homotopic hγ', ρ.map_homotopic hγ', e])
    exact ⟨h, hρ⟩
  -- one path transport for each value of the invariants
  refine ⟨Set.range fun v : Set.range T => v.2.choose, Set.finite_range _, fun ρ => ?_⟩
  exact ⟨_, ⟨⟨T ρ, mem_range_self ρ⟩, rfl⟩,
    key _ ρ (Exists.choose_spec (⟨ρ, rfl⟩ : T ρ ∈ Set.range T))⟩

end PathTransport
