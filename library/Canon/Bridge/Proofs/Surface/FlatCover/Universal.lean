/-
The flat structure on the universal cover of a surface with a stretched pair of foliations.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.DeckOrder
import Canon.Bridge.Proofs.Surface.FlatCover.Decks
import Canon.Lemmas.Surface.FlatCover.Entire
import Canon.Lemmas.Surface.FlatCover.LiftStretch
import Canon.Lemmas.Surface.FlatCover.ModelPseudoAnosov
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Surface.SurfaceGroupCentre

/-!
# The universal cover of a stretched pair

Let a homeomorphism stretch a pair of measured foliations of a punctured surface by `c > 1`.  The
flat model of the pair lifts to the universal cover, the square of the map lifts to a stretch map
by `c ^ 2` in both directions of time, neither foliation of the cover has saddle connections or
invariant leaves, and the cusps leave every compact set of the surface.

* `Surface.IsPuncturedSurface.exists_flatCover_stretch_of_ne_plane`: on every surface but the
  plane, with a fixed cusp over each puncture.
* `Surface.IsPuncturedSurface.exists_flatCover_stretch`: with a special point.
-/

open Complex Filter Topology Set

/-- The total space of a covering of a locally compact Hausdorff space is locally compact. -/
theorem IsCoveringMap.locallyCompactSpace_of_t2Space {X S : Type*} [TopologicalSpace X]
    [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] {p : X → S} (hp : IsCoveringMap p) :
    LocallyCompactSpace X := by
  have : T2Space X := Canon.t2Space_of_isCoveringMap hp
  suffices WeaklyLocallyCompactSpace X from inferInstance
  refine ⟨fun x => ?_⟩
  obtain ⟨φ, hxφ, -⟩ := hp.isLocalHomeomorph x
  obtain ⟨K, hK, hKφ, hKc⟩ := local_compact_nhds (φ.open_target.mem_nhds (φ.map_source hxφ))
  refine ⟨φ.symm '' K, hKc.image_of_continuousOn (φ.continuousOn_symm.mono hKφ), ?_⟩
  have := φ.symm.image_mem_nhds (φ.map_source hxφ) hK
  rwa [φ.left_inv hxφ] at this

namespace Surface

/-- A star without a point shrinks to a puncture. -/
theorem FlatModel.exists_puncture_tendsto {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] [CompactSpace Sbar] [T2Space Sbar] (M : FlatModel S) {ι : S → Sbar}
    (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite) {q : M.Special} (hq : M.point q = none) :
    ∃ y, y ∉ range ι ∧
      Tendsto (fun z : ℝ × ℝ => ι (M.star q z.1 z.2)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 y) := by
  -- a small star lies in any given open set around the punctures
  have key : ∀ W : Set Sbar, IsOpen W → (range ι)ᶜ ⊆ W →
      ∃ s ∈ Ioo 0 M.radius, ∀ t ∈ Ioo 0 s, ∀ θ, ι (M.star q t θ) ∈ W := by
    intro W hW hsub
    have hK : IsCompact (ι ⁻¹' Wᶜ) :=
      hι.isInducing.isCompact_preimage' hW.isClosed_compl.isCompact (compl_subset_comm.1 hsub)
    obtain ⟨s, hs, h⟩ := M.eventually_notMem_compact q hq _ hK
    have := M.radius_pos
    refine ⟨min s (M.radius / 2), ⟨lt_min hs (by linarith),
      (min_le_right _ _).trans_lt (by linarith)⟩, fun t ht θ => ?_⟩
    simpa using h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ θ
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  obtain ⟨s, hs, hsU⟩ := key (⋃ y ∈ (range ι)ᶜ, U y) (isOpen_biUnion fun y _ => (hU y).2)
    fun y hy => mem_biUnion hy (hU y).1
  -- the small star is connected, so it lies near one puncture
  have hΩ : IsPreconnected ((fun z : ℝ × ℝ => ι (M.star q z.1 z.2)) '' (Ioo 0 s ×ˢ univ)) := by
    refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (hι.continuous.comp_continuousOn ?_)
    exact (M.continuousOn_star q).mono (prod_mono (Ioo_subset_Ioo le_rfl hs.2.le) subset_rfl)
  obtain ⟨y, hy, hyU⟩ := mem_iUnion₂.1 (hsU (s / 2) ⟨by linarith [hs.1], by linarith [hs.1]⟩ 0)
  have hone : ∀ t ∈ Ioo 0 s, ∀ θ, ι (M.star q t θ) ∈ U y := by
    set V := ⋃ y' ∈ (range ι)ᶜ \ {y}, U y'
    have hdisj : Disjoint (U y) V := disjoint_iUnion₂_right.2 fun y' hy' =>
      hUd hy hy'.1 fun h => hy'.2 h.symm
    intro t ht θ
    refine hΩ.subset_left_of_subset_union (hU y).2 (isOpen_biUnion fun y' _ => (hU y').2) hdisj
      ?_ ⟨_, mem_image_of_mem _ (show ((s / 2, 0) : ℝ × ℝ) ∈ Ioo 0 s ×ˢ univ from
        ⟨⟨by linarith [hs.1], by linarith [hs.1]⟩, mem_univ _⟩), hyU⟩
      ⟨(t, θ), ⟨ht, mem_univ _⟩, rfl⟩
    rintro _ ⟨⟨t', θ'⟩, ht', rfl⟩
    obtain ⟨y', hy', h⟩ := mem_iUnion₂.1 (hsU t' ht'.1 θ')
    rcases eq_or_ne y' y with rfl | hne
    · exact Or.inl h
    · exact Or.inr (mem_biUnion (⟨hy', hne⟩ : y' ∈ (range ι)ᶜ \ {y}) h)
  refine ⟨y, hy, fun N hN => ?_⟩
  obtain ⟨N', hN', hN'o, hyN'⟩ := mem_nhds_iff.1 hN
  obtain ⟨s', hs', hs'W⟩ := key (N' ∪ ⋃ y' ∈ (range ι)ᶜ \ {y}, U y')
    (hN'o.union (isOpen_biUnion fun y' _ => (hU y').2)) fun y' hy' => by
      rcases eq_or_ne y' y with rfl | hne
      · exact Or.inl hyN'
      · exact Or.inr (mem_biUnion (⟨hy', hne⟩ : y' ∈ (range ι)ᶜ \ {y}) (hU y').1)
  rw [mem_map]
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (lt_min hs.1 hs'.1)) univ_mem] with z hz
  rcases hs'W z.1 ⟨hz.1.1, hz.1.2.trans_le (min_le_right _ _)⟩ z.2 with h | h
  · exact hN' h
  · obtain ⟨y', hy', h'⟩ := mem_iUnion₂.1 h
    exact absurd h' (disjoint_left.1 (hUd hy hy'.1 fun e => hy'.2 e.symm)
      (hone z.1 ⟨hz.1.1, hz.1.2.trans_le (min_le_left _ _)⟩ z.2))

/-- The fundamental group of a closed surface of genus at least two is not commutative. -/
theorem IsOfType.exists_not_commute_fundamentalGroup {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) (hg : 2 ≤ g) (x : S) :
    ∃ a b : FundamentalGroup S x, a * b ≠ b * a := by
  by_contra! h
  obtain ⟨e⟩ := hS.nonempty_homeomorph_standard
  obtain ⟨E⟩ := nonempty_fundamentalGroup_standard_mulEquiv g (e x)
  let e' : FundamentalGroup S x ≃* PresentedGroup {surfaceRelator g} :=
    (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)).trans E
  have hcentre : ∀ a : PresentedGroup {surfaceRelator g}, a = 1 := fun a => by
    have ha : a ∈ Subgroup.center (PresentedGroup {surfaceRelator g}) :=
      Subgroup.mem_center_iff.2 fun b => e'.symm.injective (by rw [map_mul, map_mul, h])
    rwa [center_surfaceRelator_eq_bot hg, Subgroup.mem_bot] at ha
  let f : Fin g ⊕ Fin g → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
  have hf : ∀ r ∈ ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift f r = 1 := by
    rintro r rfl
    simp [surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def]
  have h1 := congrArg (PresentedGroup.toGroup hf)
    (hcentre (PresentedGroup.of (Sum.inl ⟨0, by omega⟩)))
  rw [PresentedGroup.toGroup.of, map_one] at h1
  exact (by simp [f] : f (Sum.inl ⟨0, _⟩) ≠ 1) h1

/-- **The universal cover of a stretched pair**, on every surface other than the plane, with the cusps over each puncture. -/
theorem IsPuncturedSurface.exists_flatCover_stretch_of_ne_plane {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) (hgn : ¬ (g = 0 ∧ n = 1)) {F : TransverseMeasuredFoliations ι}
    {φ : S ≃ₜ S} {c : ℝ} (hc : 1 < c) (hφ : F.IsStretchedBy φ c) :
    ∃ (X : Type) (_ : TopologicalSpace X) (G : Type) (_ : Group G) (_ : MulAction G X)
      (p : X → S), IsQuotientCoveringMap p G ∧ SimplyConnectedSpace X ∧
      LocallyPathConnectedSpace X ∧ T2Space X ∧ IsMulTorsionFree G ∧
      ∃ (D : FlatCover G X) (Φ : X ≃ₜ X) (θ : G ≃* G),
        (∀ x, p (Φ x) = φ (φ (p x))) ∧ D.IsStretch Φ θ (c ^ 2) ∧
        D.IsStretch Φ.symm θ.symm (c ^ 2)⁻¹ ∧
        D.NoSaddle ∧ D.rotate.NoSaddle ∧ D.NoInvariantLeaf ∧ D.rotate.NoInvariantLeaf ∧
        (∀ y ∉ range ι, ∃ q, D.point q = none ∧ ∃ γ : G, γ ≠ 1 ∧ D.Fixes γ q ∧
          Tendsto (fun t : ℝ => ι (p (D.quarter q 0 t))) (𝓝[>] 0) (𝓝 y)) ∧
        ∀ q, D.point q = none → ∀ K : Set S, IsCompact K →
          ∃ s > 0, ∀ k, ∀ z ∈ quarterDisc s, p (D.quarter q k z) ∉ K := by
  obtain ⟨M, hM, hM', hns, hns', hnl, hnl', -, -, hpunct⟩ := exists_flatModel_stretch hS hc hφ
  obtain ⟨hT, hι, hfin, hcard⟩ := id hS
  have := hT.t2Space
  have := hT.compactSpace
  have : T2Space S := hι.isEmbedding.t2Space
  have : LocallyCompactSpace S := hι.locallyCompactSpace
  have hty := hS.isOfType
  have := hty.pathConnectedSpace
  have := hty.locallyPathConnectedSpace
  have : SecondCountableTopology S := hty.isTopologicalManifold.secondCountableTopology
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨X, tX, act, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      (G := (FundamentalGroup S x₀)ᵐᵒᵖ) (MulEquiv.opOp (FundamentalGroup S x₀)).toMonoidHom
      hty.semilocallySimplyConnected
  have : SimplyConnectedSpace X := hp.simplyConnectedSpace_of_bijective e
    (by rw [he]; exact (MulEquiv.opOp _).bijective)
  have hcov : IsCoveringMap p := hp.isCoveringMap
  have : LocallyPathConnectedSpace X := hcov.locallyPathConnectedSpace
  have : LocallyCompactSpace X := hcov.locallyCompactSpace_of_t2Space
  have : Countable (FundamentalGroup S x₀)ᵐᵒᵖ := hp.countable_group
  have hδ : ∀ q, M.point q = none → ∀ m : ℤ, M.starDeck hp q ^ m = 1 → m = 0 := fun q hq m hm => by
    exact M.starDeck_zpow_eq_one hp hS hgn (M.exists_puncture_tendsto hι hfin hq) hm
  obtain ⟨Φ, θ, hΦ, hst, hst'⟩ :=
    M.exists_isStretch_cover hp hδ (c := c ^ 2) (by positivity) hM hM'
  refine ⟨X, tX, _, inferInstance, act, p, hp, inferInstance, inferInstance,
    Canon.t2Space_of_isCoveringMap hcov, hS.isMulTorsionFree_deck hp, M.cover hp hδ, Φ, θ, hΦ,
    hst, hst', M.cover_noSaddle hp hδ hns, M.cover_rotate_noSaddle hp hδ hns',
    M.cover_noInvariantLeaf hp hδ hnl, M.cover_rotate_noInvariantLeaf hp hδ hnl', fun y hy => ?_,
    fun q hq K hK => M.exists_quarter_notMem hp hδ hq hK⟩
  obtain ⟨q, hq, hlim⟩ := (hpunct y).1 hy
  set i : M.LiftSpecial hp := ⟨q, QuotientGroup.mk 1⟩ with hi
  have hc0 : M.starCentre hp q = none :=
    Option.map_eq_none_iff.1 ((M.starLift_spec hp q).2.2.2.1.trans hq)
  refine ⟨i, by simp [FlatModel.cover, FlatModel.liftPoint, hi, hc0], i.2.out * M.starDeck hp q *
    i.2.out⁻¹, fun h => ?_, ⟨2 * M.prongs q, fun k z hz => ?_⟩, ?_⟩
  · exact one_ne_zero (hδ q hq 1 (by rw [zpow_one]; exact conj_eq_one_iff.1 h))
  · change (_ * _ * _) • M.liftQuarter hp i k z = M.liftQuarter hp i (k + _) z
    simp only [FlatModel.liftQuarter, hi, mul_smul, inv_smul_smul]
    have h := M.starLift_add_mul hp q ⟨norm_pos_iff.2 hz.2.2.1, hz.2.2.2⟩
      (k * (Real.pi / 2) + arg z) 1
    rw [zpow_one] at h
    rw [← h]
    congr 3
    push_cast
    ring
  · refine (hlim.comp ((tendsto_id (α := ℝ)).prodMk
      (tendsto_top (f := fun _ : ℝ => (0 : ℝ))))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT M.radius_pos] with t ht
    change ι (M.star q t 0) = ι (p (M.liftQuarter hp i 0 t))
    rw [M.map_liftQuarter hp i 0 (ofReal_mem_quarterDisc ht)]
    simp [FlatModel.quarter, hi, arg_ofReal_of_nonneg ht.1.le, abs_of_pos ht.1]

/-- **The universal cover of a stretched pair**, with a special point. -/
theorem IsPuncturedSurface.exists_flatCover_stretch {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) (hgn : 5 ≤ 3 * g + n) {F : TransverseMeasuredFoliations ι}
    {φ : S ≃ₜ S} {c : ℝ} (hc : 1 < c) (hφ : F.IsStretchedBy φ c) :
    ∃ (X : Type) (_ : TopologicalSpace X) (G : Type) (_ : Group G) (_ : MulAction G X)
      (p : X → S), IsQuotientCoveringMap p G ∧ SimplyConnectedSpace X ∧
      LocallyPathConnectedSpace X ∧ T2Space X ∧ IsMulTorsionFree G ∧
      ∃ (D : FlatCover G X) (Φ : X ≃ₜ X) (θ : G ≃* G),
        (∀ x, p (Φ x) = φ (φ (p x))) ∧ D.IsStretch Φ θ (c ^ 2) ∧
        D.IsStretch Φ.symm θ.symm (c ^ 2)⁻¹ ∧
        D.NoSaddle ∧ D.rotate.NoSaddle ∧ D.NoInvariantLeaf ∧ D.rotate.NoInvariantLeaf ∧
        Nonempty D.Special ∧
        ∀ q, D.point q = none → ∀ K : Set S, IsCompact K →
          ∃ s > 0, ∀ k, ∀ z ∈ quarterDisc s, p (D.quarter q k z) ∉ K := by
  obtain ⟨X, tX, G, gG, act, p, hp, hsc, hlpc, ht2, htf, D, Φ, θ, hΦ, hst, hst', hns, hns', hnl,
    hnl', hpunct, hcusp⟩ := hS.exists_flatCover_stretch_of_ne_plane (by omega) hc hφ
  refine ⟨X, tX, G, gG, act, p, hp, hsc, hlpc, ht2, htf, D, Φ, θ, hΦ, hst, hst', hns, hns', hnl,
    hnl', ?_, hcusp⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- without special points the deck group, the fundamental group, would be commutative
    by_contra hne
    rw [not_nonempty_iff] at hne
    obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
    obtain ⟨a, b, hab⟩ := hS.isOfType.exists_not_commute_fundamentalGroup (by omega) (p x₀)
    let E := hp.fundamentalGroupEquiv (x := p x₀) ⟨x₀, rfl⟩
    exact hab (E.injective (MulOpposite.unop_injective (by
      simp only [map_mul, MulOpposite.unop_mul]
      exact D.commute_of_isEmpty_special _ _)))
  · obtain ⟨y, hy⟩ := (Set.ncard_pos hS.2.2.1).1 (hS.2.2.2.symm ▸ hn)
    obtain ⟨q, -⟩ := hpunct y hy
    exact ⟨q⟩

end Surface
