/-
A thin connected open set about a compact set and the rims of discs on it.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.ThinSurfaces
import Canon.Lemmas.DiscEmbedding.Good.ThinTraces
import Canon.Lemmas.DiscEmbedding.Good.TrimmedCaps

/-!
# A thin component with collar traces

Let a compact set `K` lie in an open `N`, and what it has off a closed set `G` in a connected open
`U₀` off `G`, in finitely many connected pieces.  Discs with rims on that part and open discs off
`K` and `G` have a thin open `U₁` about `K` whose part off `G` has one component `U` holding all of
the pieces: the pieces are connected by paths in `U₀` off the discs, which cost no new traces.
Thin parallels of the discs meet `U` in collars, and no other component of `U₁ \ G`.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_thin_component`: the sets.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  [LocallyPathConnectedSpace M] {ι : Type*} [Finite ι]

/-- **A thin component with collar traces.**  The open set `U` is connected, holds `K` off `G`, lies
in what the thin `U₁` about `K` has off `G`, and meets small parallels of the discs in collars; a
connected set in `U₁ \ G` with the thin open discs which meets `U` stays in `U` with them. -/
theorem exists_thin_component (D : PlumbedDiscs J M ι) (hdim : Module.finrank ℝ EM = 4)
    {G V W N U₀ K : Set M} (hG : IsClosed G) (hW : IsOpen W) (hWG : Disjoint W G)
    (hWi : W ⊆ J.interior M) (hVW : V ⊆ W) (hN : IsOpen N) (hNi : N ⊆ J.interior M)
    (hNV : N \ G ⊆ V) (hU₀ : IsOpen U₀) (hU₀c : IsPathConnected U₀) (hU₀V : U₀ ⊆ V)
    (hK : IsCompact K) (hKN : K ⊆ N) (hKU : K \ G ⊆ U₀)
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∈ K \ G)
    (hball : ∀ i x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ W \ K)
    (hpieces : ∃ (m : ℕ) (C : Fin m → Set M), (∀ k, IsPreconnected (C k)) ∧ K \ G = ⋃ k, C k ∧
      ∀ k, (C k).Nonempty → ∃ c ∈ C k, c ∉ D.support) :
    ∃ (U₁ U : Set M) (ε η : ℝ), IsOpen U₁ ∧ K ⊆ U₁ ∧ U₁ ⊆ J.interior M ∧ U₁ \ G ⊆ V ∧
      IsOpen U ∧ IsPathConnected U ∧ U ⊆ U₁ \ G ∧ IsOpen ((U₁ \ G) \ U) ∧ K \ G ⊆ U ∧
      0 < ε ∧ ε < 1 ∧ 0 < η ∧ η ≤ D.radius ∧
      (∀ pq ∈ D.pairs, ‖pq.1.2‖ + D.radius ≤ 1 - ε ∧ ‖pq.2.2‖ + D.radius ≤ 1 - ε) ∧
      (∀ i x v, 1 - ε < ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ < η → D.toFun i (x, v) ∈ U) ∧
      (∀ i v, ‖v‖ < η →
        {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, v) ∈ U} = {x | 1 - ε < ‖x‖ ∧ ‖x‖ < 1}) ∧
      (∀ i x v, ‖x‖ ≤ 1 → ‖v‖ < η → D.toFun i (x, v) ∈ W) ∧
      ∀ A, IsPreconnected A →
        A ⊆ (U₁ \ G) ∪ (⋃ i, D.toFun i '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) η)) → (A ∩ U).Nonempty →
          A ⊆ U ∪ (⋃ i, D.toFun i '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) η)) := by
  classical
  obtain ⟨m, C, hCpre, hCeq, hCoff⟩ := hpieces
  have hU₀G : Disjoint U₀ G := hWG.mono_left (hU₀V.trans hVW)
  -- paths off the discs join the pieces
  have : Countable ι := Finite.to_countable
  obtain ⟨S, _, hSo, hSm, hST⟩ := D.isSurfaceCovered_support.exists_family
  have hoff : IsPathConnected (U₀ \ D.support) :=
    isPathConnected_diff_surfaces (by omega) hSo hSm D.isClosed_support hST hU₀
      (fun x hx => hWi (hVW (hU₀V hx))) hU₀c
  obtain ⟨y₀, hy₀⟩ := hoff.nonempty
  have hpath : ∀ k, ∃ R : Set M, IsCompact R ∧ IsPreconnected R ∧ R ⊆ U₀ \ D.support ∧ y₀ ∈ R ∧
      ((C k).Nonempty → (C k ∩ R).Nonempty) := fun k => by
    by_cases hne : (C k).Nonempty
    · obtain ⟨c, hc, hcD⟩ := hCoff k hne
      obtain ⟨p, hp⟩ := hoff.joinedIn _ hy₀ c ⟨hKU (hCeq.superset (mem_iUnion.2 ⟨k, hc⟩)), hcD⟩
      exact ⟨range p, isCompact_range p.continuous, isPreconnected_range p.continuous,
        range_subset_iff.2 hp, ⟨0, p.source⟩, fun _ => ⟨c, hc, 1, p.target⟩⟩
    · exact ⟨{y₀}, isCompact_singleton, isPreconnected_singleton, singleton_subset_iff.2 hy₀, rfl,
        fun h => absurd h hne⟩
  choose R hRc hRp hRU hRy hRC using hpath
  set K' := K ∪ ({y₀} ∪ ⋃ k, R k) with hK'
  have hextra : ∀ y ∈ ({y₀} ∪ ⋃ k, R k : Set M), y ∈ U₀ \ D.support := by
    rintro y (rfl | hy)
    · exact hy₀
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact hRU k hk
  have hKV₀ : K' ⊆ N ∪ U₀ := union_subset (hKN.trans subset_union_left)
    fun y hy => Or.inr (hextra y hy).1
  obtain ⟨δ, ε, U₁, S', hδ, hδr, hδε, hε1, hpairs, hU₁, hKU₁', hU₁V, -, hS'U, hS', htr⟩ :=
    D.exists_radial_nbhd (K := K') (G := ∅)
      (hK.union (isCompact_singleton.union (isCompact_iUnion hRc))) isClosed_empty
      (fun i x hx => Or.inl (hrim i x hx).1) (fun i x _ h => h)
      (fun i x hx h => by
        rcases h with (h | h) | h
        · exact (hball i x hx).2 h
        · exact (hextra _ h).2 (mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx.le, rfl⟩)
        · exact h)
      (hN.union hU₀) (by rwa [sdiff_empty])
  rw [sdiff_empty] at hKU₁'
  -- thin parallels stay in `W`, near the rims in `U₁`
  obtain ⟨η, hη, hηδ, hηW, hηU₁⟩ : ∃ η > (0 : ℝ), η ≤ δ ∧
      (∀ i x v, ‖x‖ ≤ 1 → ‖v‖ < η → D.toFun i (x, v) ∈ W) ∧
      ∀ i x v, ‖x‖ = 1 → ‖v‖ < η → D.toFun i (x, v) ∈ U₁ := by
    have h1 : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x v : ℂ, 0 ≤ ‖x‖ → ‖x‖ ≤ 1 + t → ‖v‖ ≤ t →
        D.toFun i (x, v) ∈ W := fun i =>
      D.eventually_forall_collar_mem i zero_le_one hW fun x _ hx => hx.lt_or_eq.elim
        (fun h => (hball i x h).1) fun h => hVW (hU₀V (hKU (hrim i x h)))
    have h2 : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x v : ℂ, 1 ≤ ‖x‖ → ‖x‖ ≤ 1 + t → ‖v‖ ≤ t →
        D.toFun i (x, v) ∈ U₁ := fun i =>
      D.eventually_forall_collar_mem i le_rfl hU₁ fun x h1 h2 =>
        hKU₁' (Or.inl (hrim i x (le_antisymm h2 h1)).1)
    obtain ⟨t, ht, ⟨h1, h2⟩, htδ⟩ := (((eventually_all.2 h1).and (eventually_all.2 h2)).and
      (eventually_lt_nhds hδ)).exists_gt
    exact ⟨t, ht, htδ.le, fun i x v hx hv => h1 i x v (norm_nonneg x) (by linarith) hv.le,
      fun i x v hx hv => h2 i x v hx.ge (by linarith) hv.le⟩
  have hε : 0 < ε := hδ.trans_le hδε
  have hannU₁ : ∀ i x v, 1 - ε < ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ < η → D.toFun i (x, v) ∈ U₁ \ G :=
    fun i x v hx hx1 hv => by
      refine ⟨?_, disjoint_left.1 hWG (hηW i x v hx1 hv)⟩
      rcases hx1.lt_or_eq with h | h
      · exact (((htr U₁ hS'U subset_rfl i v (hv.trans_le hηδ)).1.superset
          (show x ∈ {x : ℂ | 1 - ε < ‖x‖ ∧ ‖x‖ < 1} from ⟨hx, h⟩)).2).1
      · exact hηU₁ i x v h hv
  -- the component
  have hU₁G : IsOpen (U₁ \ G) := hU₁.sdiff hG
  set U := connectedComponentIn (U₁ \ G) y₀
  have hRsub : ∀ k, R k ⊆ U₁ \ G := fun k y hy =>
    ⟨hKU₁' (Or.inr (Or.inr (mem_iUnion.2 ⟨k, hy⟩))), disjoint_left.1 hU₀G (hRU k hy).1⟩
  have hy₀U : y₀ ∈ U₁ \ G := ⟨hKU₁' (Or.inr (Or.inl rfl)), disjoint_left.1 hU₀G hy₀.1⟩
  have hgrow : ∀ {A : Set M}, IsPreconnected A → A ⊆ U₁ \ G → (A ∩ U).Nonempty → A ⊆ U :=
    fun {A} hA hsub ⟨z, hzA, hzU⟩ => by
      have h := hA.subset_connectedComponentIn hzA hsub
      rwa [← connectedComponentIn_eq hzU] at h
  have hKU' : K \ G ⊆ U := fun y hy => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hCeq.subset hy)
    have hR : R k ⊆ U :=
      hgrow (hRp k) (hRsub k) ⟨y₀, hRy k, mem_connectedComponentIn hy₀U⟩
    refine hgrow (hCpre k) (fun z hz => ?_) ((hRC k ⟨y, hk⟩).mono fun z hz => ⟨hz.1, hR hz.2⟩) hk
    have hzK := hCeq.superset (mem_iUnion.2 ⟨k, hz⟩)
    exact ⟨hKU₁' (Or.inl hzK.1), hzK.2⟩
  have hann : ∀ i x v, 1 - ε < ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ < η → D.toFun i (x, v) ∈ U :=
    fun i x v hx hx1 hv => by
      set A := {z : ℂ × ℂ | (∃ r ∈ Ioc (1 - ε) 1, ∃ a : ℝ,
        (r : ℂ) * Complex.exp (a * Complex.I) = z.1) ∧ z.2 ∈ ball (0 : ℂ) η}
      have hA : IsPreconnected A := by
        have : A = (fun q : (ℝ × ℝ) × ℂ => ((q.1.1 : ℂ) * Complex.exp (q.1.2 * Complex.I), q.2)) ''
            ((Ioc (1 - ε) 1 ×ˢ univ) ×ˢ ball (0 : ℂ) η) := by
          ext ⟨z, w⟩
          simp only [A, mem_ofPred_eq, mem_image, Prod.exists, mem_prod, mem_univ, and_true,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨r, hr, a, he⟩, hw⟩
            exact ⟨r, a, w, ⟨hr, hw⟩, he, rfl⟩
          · rintro ⟨r, a, w', ⟨hr, hw⟩, he, rfl⟩
            exact ⟨⟨r, hr, a, he⟩, hw⟩
        rw [this]
        exact ((isPreconnected_Ioc.prod isPreconnected_univ).prod
          (convex_ball _ _).isPreconnected).image _ (by fun_prop)
      have hmem : ∀ z ∈ A, 1 - ε < ‖z.1‖ ∧ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ < η := by
        rintro z ⟨⟨r, hr, a, he⟩, hw⟩
        rw [← he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hr.1])]
        exact ⟨hr.1, hr.2, mem_ball_zero_iff.1 hw⟩
      have hAim := hgrow (hA.image (D.toFun i) fun z hz => (D.continuousAt_toFun i
        ⟨mem_ball_zero_iff.2 (by linarith [(hmem z hz).2.1]), mem_ball_zero_iff.2
          ((hmem z hz).2.2.trans (hηδ.trans_lt hδr))⟩).continuousWithinAt)
        (image_subset_iff.2 fun z hz => hannU₁ i _ _ (hmem z hz).1 (hmem z hz).2.1 (hmem z hz).2.2)
        ⟨D.toFun i (1, 0), mem_image_of_mem _
          ⟨⟨1, ⟨by linarith, le_rfl⟩, 0, by simp⟩, mem_ball_self hη⟩, hKU' (hrim i 1 (by simp))⟩
      exact hAim (mem_image_of_mem _
        ⟨⟨‖x‖, ⟨hx, hx1⟩, x.arg, Complex.norm_mul_exp_arg_mul_I x⟩, mem_ball_zero_iff.2 hv⟩)
  have hU : IsOpen U := hU₁G.connectedComponentIn
  refine ⟨U₁, U, ε, η, hU₁, fun y hy => hKU₁' (Or.inl hy),
    hU₁V.trans (union_subset hNi fun y hy => hWi (hVW (hU₀V hy))),
    fun y hy => (hU₁V hy.1).elim (fun h => hNV ⟨h, hy.2⟩) fun h => hU₀V h, hU,
    hU.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hy₀U),
    connectedComponentIn_subset _ _, ?_, hKU', hε, hε1, hη, hηδ.trans hδr.le, hpairs, hann,
    fun i v hv => Set.ext fun x =>
      ⟨fun ⟨hx, hxU⟩ => ?_, fun hx => ⟨hx.2, hann i x v hx.1 hx.2.le hv⟩⟩,
    hηW, fun A hA hsub ⟨z, hzA, hzU⟩ => ?_⟩
  · refine isOpen_iff_forall_mem_open.2 fun y hy => ⟨_, fun z hz =>
      ⟨connectedComponentIn_subset _ _ hz, fun hzU => hy.2 ?_⟩, hU₁G.connectedComponentIn,
      mem_connectedComponentIn hy.1⟩
    show y ∈ connectedComponentIn (U₁ \ G) y₀
    rw [connectedComponentIn_eq hzU, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy.1
  · exact (htr U₁ hS'U subset_rfl i v (hv.trans_le hηδ)).1.subset
      ⟨hx, (connectedComponentIn_subset _ _ hxU).1, id⟩
  -- other components of `U₁ \ G` miss the thin discs
  set Θ := ⋃ i, D.toFun i '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) η)
  have hΘ : IsOpen Θ := isOpen_iUnion fun i =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt (isOpen_ball.prod isOpen_ball) fun q hq =>
      D.isLocalDiffeomorphAt_toFun i ⟨ball_subset_ball one_le_two hq.1,
        ball_subset_ball (hηδ.trans hδr.le) hq.2⟩
  set O := ⋃ y ∈ (U₁ \ G) \ U, connectedComponentIn (U₁ \ G) y
  refine hA.subset_left_of_subset_union (hU.union hΘ)
    (show IsOpen O from isOpen_biUnion fun y _ => hU₁G.connectedComponentIn)
    (disjoint_left.2 fun p hp hpO => ?_) (fun p hp => ?_) ⟨z, hzA, Or.inl hzU⟩
  · obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 hpO
    refine hy.2 ?_
    suffices hpU : p ∈ U by
      show y ∈ connectedComponentIn (U₁ \ G) y₀
      rw [connectedComponentIn_eq hpU, ← connectedComponentIn_eq hpy]
      exact mem_connectedComponentIn hy.1
    rcases hp with hp | hp
    · exact hp
    · obtain ⟨i, ⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ := mem_iUnion.1 hp
      rw [mem_ball_zero_iff] at hx hv
      exact hann i x v ((htr U₁ hS'U subset_rfl i v (hv.trans_le hηδ)).1.subset
        ⟨hx, (connectedComponentIn_subset _ _ hpy).1, id⟩).1 hx.le hv
  · by_cases h : p ∈ U
    · exact Or.inl (Or.inl h)
    rcases hsub hp with hp' | hp'
    exacts [Or.inr (mem_iUnion₂.2 ⟨p, ⟨hp', h⟩, mem_connectedComponentIn hp'⟩), Or.inl (Or.inr hp')]

end DiscEmbedding.PlumbedDiscs

end
