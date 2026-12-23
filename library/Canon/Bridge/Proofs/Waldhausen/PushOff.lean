/-
Pushing a closed set of a surgered surface off the slabs by a level move.
-/
import Canon.Bridge.Proofs.Waldhausen.CapPatch
import Canon.Bridge.Proofs.Waldhausen.LevelPush
import Canon.Bridge.Proofs.Waldhausen.SystemSide

/-!
# Pushing off the slabs

Let `k` cut the other side of `h = 0` along a disc system, so that `k = 0` is the surgered
surface, and let `D` be a system of `h` with rims off the slabs.  A closed set of `k = 0` leaves
the slabs by a move along `k = 0` fixed on the discs of `D`, if no point of it in a slab has its
whole component of the surface less the rims inside the set: a finger move takes the centres of
the caps out of it, and a squeeze the caps.

## Main results

* `WaldhausenSphere.exists_levelMove_off`: a closed set.
* `WaldhausenSphere.exists_pushOff`: the core of a band.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h h₂ g₂ k : N → ℝ}

/-- A component of a regular zero set within an open set is cut out of it by an open set. -/
theorem exists_isOpen_inter_eq_component (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) {O : Set N} (hO : IsOpen O) (y : N) :
    ∃ W : Set N, IsOpen W ∧ W ⊆ O ∧
      W ∩ {x | k x = 0} = connectedComponentIn ({x | k x = 0} ∩ O) y := by
  set S : Set N := {x | k x = 0} ∩ O
  set K := connectedComponentIn S y
  have hloc : ∀ x ∈ K, ∃ G : Set N, IsOpen G ∧ G ⊆ O ∧ x ∈ G ∧ G ∩ {x | k x = 0} ⊆ K :=
    fun x hx => by
    obtain ⟨hx0, hxO⟩ := connectedComponentIn_subset S y hx
    obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v ≠ (0 : ℝ) := by
      by_contra! hall
      exact hreg x hx0 (ContinuousLinearMap.ext hall)
    obtain ⟨e, hxe, heO, hes, -, -⟩ := exists_levelCoordinates hO hk.contMDiffOn hxO hv
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hxe)
    set P : Set (ℂ × ℝ) := ball (e x).1 ε ×ˢ {0}
    have hP : P ⊆ e.target := fun p hp => hball (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨hp.1, ?_⟩
      rw [show p.2 = (e x).2 from hp.2.trans ((hes x hxe).trans hx0).symm, dist_self]
      exact hε)
    have hPS : e.symm '' P ⊆ S := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨?_, heO (e.map_target (hP hp))⟩
      show k (e.symm p) = 0
      rw [← hes _ (e.map_target (hP hp)), e.right_inv (hP hp)]
      exact hp.2
    have hxP : x ∈ e.symm '' P :=
      ⟨e x, ⟨mem_ball_self hε, (hes x hxe).trans hx0⟩, e.left_inv hxe⟩
    have hPK : e.symm '' P ⊆ K :=
      ((((convex_ball (e x).1 ε).prod (convex_singleton (0 : ℝ))).isPreconnected).image _
        (e.continuousOn_symm.mono hP)).subset_connectedComponentIn hxP hPS |>.trans
          (connectedComponentIn_eq hx).symm.subset
    refine ⟨e.source ∩ e ⁻¹' ball (e x) ε, e.isOpen_inter_preimage isOpen_ball,
      inter_subset_left.trans heO, ⟨hxe, mem_ball_self hε⟩, ?_⟩
    rintro z ⟨⟨hze, hz : e z ∈ ball (e x) ε⟩, hz0⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hz
    exact hPK ⟨e z, ⟨hz.1, (hes z hze).trans hz0⟩, e.left_inv hze⟩
  choose G hG hGO hxG hGK using hloc
  refine ⟨⋃ x : K, G x x.2, isOpen_iUnion fun x => hG x x.2, iUnion_subset fun x => hGO x x.2, ?_⟩
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ⟨mem_iUnion.2 ⟨⟨z, hz⟩, hxG z hz⟩,
    (connectedComponentIn_subset S y hz).1⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 hz.1
  exact hGK x x.2 ⟨hx, hz.2⟩

/-- A closed set of the surgered surface, no component less the rims inside it at a slab, is
pushed off the slabs by a level move fixed on the discs. -/
theorem exists_levelMove_off [T2Space N] {D₂ : DiscSystem h₂}
    (hneg : ∀ x, h₂ x = -h x) (hg₂ : D₂.IsCut g₂) (hk : ∀ x, k x = -g₂ x) (D : DiscSystem h)
    (hD : Disjoint D.rims D₂.slabs) {C : Set N} (hC : IsClosed C)
    (hCS : C ⊆ {x | k x = 0})
    (hesc : ∀ x ∈ C ∩ D₂.slabs, ¬ connectedComponentIn ({x | k x = 0} \ D.rims) x ⊆ C) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove k D.discsᶜ Φ ∧ Disjoint (Φ '' C) D₂.slabs := by
  classical
  have hk' : k = fun x => -g₂ x := funext hk
  have hkc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := hk' ▸ hg₂.contMDiff.neg
  have hkreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0 := fun x hx hd => by
    rw [hk'] at hd
    exact hg₂.regular x (neg_eq_zero.1 ((hk x).symm.trans hx))
      (neg_eq_zero.1 ((mfderiv_neg (f := g₂) (x := x)).symm.trans hd))
  have hS : {x | k x = 0} = D₂.zeros := by
    rw [← hg₂.zeros_eq]
    ext x
    simp [hk]
  have hdiscs : IsClosed D.discs := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall 0 1).image_of_continuousOn ((D.chart i).continuousOn.comp (by fun_prop)
      fun z hz => D.disc_subset_source (mem_closedBall_zero_iff.1 hz))).isClosed
  have hrims : IsClosed D.rims := isClosed_iUnion_of_finite fun i =>
    ((isCompact_sphere 0 1).image_of_continuousOn ((D.chart i).continuousOn.comp (by fun_prop)
      fun z hz => D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)).isClosed
  have hSO : {x | k x = 0} ∩ D.discsᶜ = {x | k x = 0} \ D.rims := by
    refine Subset.antisymm (fun x hx => ⟨hx.1, fun hr =>
      hx.2 (iUnion_mono D.rim_subset_disc hr)⟩) fun x hx => ⟨hx.1, fun hd => ?_⟩
    rcases D.mem_rims_or_pos hd with hr | hp
    · exact hx.2 hr
    · exact ((signsAgree_of_isCut hneg hg₂ hk).pos_of_pos x hp).ne' hx.1
  obtain ⟨c, hc, hinj, hleft, himg, hdisj, hcap, -⟩ :=
    D₂.exists_capPatches hrims.isOpen_compl fun x hx => disjoint_right.1 hD hx
  have hc0 : ∀ j, ∀ z ∈ ball (0 : ℂ) 2, k (c j z) = 0 := fun j z hz =>
    hS.superset (himg j (mem_image_of_mem _ hz)).2
  have hcO : ∀ j, c j '' ball 0 2 ⊆ D.discsᶜ := by
    rintro j _ ⟨z, hz, rfl⟩
    exact (hSO.superset ⟨hc0 j z hz, (himg j (mem_image_of_mem _ hz)).1⟩).2
  set p : Fin D₂.card × Bool → N := fun j => c j 0
  set comp : Fin D₂.card × Bool → Set N := fun j =>
    connectedComponentIn ({x | k x = 0} ∩ D.discsᶜ) (p j)
  have hpmem : ∀ j, p j ∈ comp j := fun j => mem_connectedComponentIn
    ⟨hc0 j 0 (mem_ball_self two_pos), hcO j (mem_image_of_mem _ (mem_ball_self two_pos))⟩
  have hne : ∀ j, (Cᶜ ∩ comp j).Nonempty := fun j => by
    by_cases hp : p j ∈ C
    · have hslab : p j ∈ D₂.slabs := (D₂.iUnion_cap.subset (mem_iUnion₂.2 ⟨j.1, j.2,
        (hcap j).subset (mem_image_of_mem _ (mem_closedBall_self zero_le_one))⟩)).2
      obtain ⟨z, hz, hzC⟩ := not_subset.1 (hesc _ ⟨hp, hslab⟩)
      rw [← hSO] at hz
      exact ⟨z, hzC, hz⟩
    · exact ⟨p j, hp, hpmem j⟩
  -- the finger moves, component by component
  have key : ∀ s : Finset (Set N), (∀ K ∈ s, ∃ j, comp j = K) →
      ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove k D.discsᶜ Φ ∧
        (∀ j, comp j ∈ s → Φ (p j) ∈ comp j \ C) ∧ ∀ j, comp j ∉ s → Φ (p j) = p j := by
    intro s
    induction s using Finset.induction with
    | empty =>
      exact fun _ => ⟨Diffeomorph.refl (𝓡 3) N ∞, IsLevelMove.refl k _, by simp,
        fun _ _ => rfl⟩
    | insert K s hKs ih =>
      intro hs
      obtain ⟨Φ, hΦ, hΦs, hΦo⟩ := ih fun L hL => hs L (Finset.mem_insert_of_mem hL)
      obtain ⟨j₀, rfl⟩ := hs K (Finset.mem_insert_self K s)
      obtain ⟨W, hW, hWO, hWK⟩ :=
        exists_isOpen_inter_eq_component hkc hkreg hdiscs.isOpen_compl (p j₀)
      change W ∩ {x | k x = 0} = comp j₀ at hWK
      have hWK' : {x | k x = 0} ∩ W = comp j₀ := (inter_comm _ _).trans hWK
      obtain ⟨Ψ, hΨ, hΨV⟩ := exists_fingerMove (O := W) hkc hkreg hW
        (hWK' ▸ isPreconnected_connectedComponentIn) (P := p '' {j | comp j = comp j₀})
        (toFinite _) (fun _ ⟨j, hj, e⟩ => hWK'.superset (e ▸ hj ▸ hpmem j)) (V := Cᶜ)
        hC.isOpen_compl (hWK'.symm ▸ hne j₀)
      refine ⟨Φ.trans Ψ, hΦ.trans (hΨ.mono hWO), fun j hj => ?_, fun j hj => ?_⟩
      · by_cases hjK : comp j = comp j₀
        · show Ψ (Φ (p j)) ∈ _
          rw [hΦo j (hjK ▸ hKs)]
          refine ⟨?_, hΨV (mem_image_of_mem Ψ (mem_image_of_mem p hjK))⟩
          have hm : p j ∈ {x | k x = 0} ∩ W := hWK'.superset (hjK ▸ hpmem j)
          rw [hjK]
          exact hWK'.subset ⟨(hΨ.apply_eq _).trans hm.1, hΨ.mem hm.2⟩
        · obtain ⟨h1, h2⟩ := hΦs j ((Finset.mem_insert.1 hj).resolve_left hjK)
          show Ψ (Φ (p j)) ∈ _
          rw [hΨ.eq_self fun hW' => hjK ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq
            (hWK.subset ⟨hW', (connectedComponentIn_subset _ _ h1).1⟩)).symm)]
          exact ⟨h1, h2⟩
      · rw [Finset.mem_insert, not_or] at hj
        show Ψ (Φ (p j)) = p j
        rw [hΦo j hj.2]
        exact hΨ.eq_self fun hW' => hj.1 (connectedComponentIn_eq
          (hWK.subset ⟨hW', hc0 j 0 (mem_ball_self two_pos)⟩)).symm
  obtain ⟨Φ, hΦ, hΦC, -⟩ := key (Finset.univ.image comp) (by simp)
  -- the squeeze
  obtain ⟨Θ, hΘ, -, hΘC⟩ := exists_levelSqueeze hkc hkreg hdiscs.isOpen_compl
    (K := Φ.symm '' C) (Φ.symm.toHomeomorph.isClosedMap C hC) c hc hinj hleft hc0 hcO hdisj
    fun j ⟨y, hy, e⟩ => by
      refine (hΦC j (Finset.mem_image_of_mem comp (Finset.mem_univ j))).2 ?_
      show Φ (c j 0) ∈ C
      rw [← e, Φ.apply_symm_apply]
      exact hy
  refine ⟨Φ.symm.trans Θ, hΦ.symm.trans hΘ, disjoint_left.2 ?_⟩
  rintro _ ⟨y, hy, rfl⟩ hsl
  have hz : Θ (Φ.symm y) ∈ D₂.zeros ∩ D₂.slabs := by
    refine ⟨hS.subset ?_, hsl⟩
    show k (Θ (Φ.symm y)) = 0
    rw [hΘ.apply_eq, hΦ.symm.apply_eq]
    exact hCS hy
  rw [← D₂.iUnion_cap] at hz
  obtain ⟨i, b, hib⟩ := mem_iUnion₂.1 hz
  exact disjoint_left.1 (hΘC (i, b)) (mem_image_of_mem Θ (mem_image_of_mem Φ.symm hy))
    ((hcap (i, b)).superset hib)

/-- The core of a band of the surgered surface off the rims is pushed off the slabs by a level
move fixed on the discs. -/
theorem exists_pushOff [T2Space N] {D₂ : DiscSystem h₂}
    (hneg : ∀ x, h₂ x = -h x) (hg₂ : D₂.IsCut g₂) (hk : ∀ x, k x = -g₂ x) (D : DiscSystem h)
    (hD : Disjoint D.rims D₂.slabs) (c : Band k) (hc : Disjoint c.core D.rims) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove k D.discsᶜ Φ ∧ Disjoint (Φ '' c.core) D₂.slabs := by
  refine exists_levelMove_off hneg hg₂ hk D hD ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
    (c.contMDiffOn.continuousOn.mono fun _ hz => Band.norm_mem
      (mem_sphere_zero_iff_norm.1 hz))).isClosed c.core_subset ?_
  rintro x ⟨⟨z, hz, rfl⟩, -⟩ hsub
  have hz1 := mem_sphere_zero_iff_norm.1 hz
  have hn : ∀ r : ℝ, 0 ≤ r → ‖r • z‖ = r := fun r hr => by
    rw [norm_smul, hz1, mul_one, Real.norm_of_nonneg hr]
  have hrims : IsClosed D.rims := isClosed_iUnion_of_finite fun i =>
    ((isCompact_sphere 0 1).image_of_continuousOn ((D.chart i).continuousOn.comp (by fun_prop)
      fun z hz => D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)).isClosed
  have hcont : ContinuousOn (fun r : ℝ => c.toFun (r • z)) (Ioo (1 / 2) 2) :=
    c.contMDiffOn.continuousOn.comp (by fun_prop) fun r hr => by
      rw [mem_ofPred_eq, hn r (by linarith [hr.1])]
      exact hr
  have hev : ∀ᶠ r : ℝ in 𝓝 1, r ∈ Ioo (1 / 2 : ℝ) 2 ∧ c.toFun (r • z) ∈ D.rimsᶜ := by
    have h1 : (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2 := by norm_num
    refine (isOpen_Ioo.eventually_mem h1).and ((hcont.continuousAt (isOpen_Ioo.mem_nhds h1)
      ).eventually_mem (hrims.isOpen_compl.mem_nhds ?_))
    rw [one_smul]
    exact disjoint_left.1 hc (mem_image_of_mem _ hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hIcc : ∀ r ∈ Icc (1 : ℝ) (1 + δ / 2), r ∈ Ioo (1 / 2 : ℝ) 2 ∧
      c.toFun (r • z) ∈ D.rimsᶜ := fun r hr => hball (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2])
  have hend := hIcc (1 + δ / 2) (right_mem_Icc.2 (by linarith))
  have hmem : c.toFun ((1 + δ / 2) • z) ∈
      connectedComponentIn ({x | k x = 0} \ D.rims) (c.toFun z) := by
    refine ((isPreconnected_Icc.image _ (hcont.mono fun r hr => (hIcc r hr).1)
      ).subset_connectedComponentIn ⟨1, left_mem_Icc.2 (by linarith), by simp⟩ ?_)
      (mem_image_of_mem _ (right_mem_Icc.2 (by linarith)))
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨hrI, hrr⟩ := hIcc r hr
    exact ⟨c.map_eq_zero _ (by rw [hn r (by linarith [hrI.1])]; exact hrI), hrr⟩
  obtain ⟨w, hw, he⟩ := hsub hmem
  have hw1 := mem_sphere_zero_iff_norm.1 hw
  have h1 := c.injOn (Band.norm_mem hw1)
    (show ‖(1 + δ / 2) • z‖ ∈ Ioo (1 / 2 : ℝ) 2 by rw [hn _ (by linarith)]; exact hend.1) he
  rw [h1, hn _ (by linarith)] at hw1
  linarith

end WaldhausenSphere
