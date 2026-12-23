import Canon.AlgebraicTopology.InstantonFloer.Singular.BundleMap
import Canon.Lemmas.InstantonFloer.DoubledCharts
import Canon.Lemmas.InstantonFloer.DoubledPoints
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Inverses of maps of singular bundle data

A map of singular bundle data over a homeomorphism that carries the one doubled subset onto the
other is invertible: it is injective over each point, and both doubled spaces have the same number
of points over it.  The inverse is continuous, since the projection of a doubled space has local
sections and is locally injective.

## Main results

* `ComplementaryLemmas.DoubledSpace.card_fibre`: the number of points of a doubled space over a point.
* `ComplementaryLemmas.IsBundleDataMap.exists_eq`: maps of singular bundle data are onto over each point.
* `ComplementaryLemmas.IsBundleDataMap.exists_inverse`: maps of singular bundle data over a homeomorphism
  have inverses.
-/

open Filter Set Topology MulOpposite InstantonFloer

namespace ComplementaryLemmas

/-- Elements of the group of a principal bundle that move points near `q` to points near `q` are
close to the identity. -/
theorem tendsto_one_of_tendsto_smul {G B ι : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] (P : PrincipalBundle G B) {l : Filter ι}
    {u : ι → P.E} {g : ι → G} {q : P.E} (hu : Tendsto u l (𝓝 q))
    (hg : Tendsto (fun i => op (g i) • u i) l (𝓝 q)) : Tendsto g l (𝓝 1) := by
  obtain ⟨t, ht, he⟩ := P.exists_trivialization (P.proj q)
  have hq : q ∈ t.source := t.mem_source.2 ht
  have h2 {v : ι → P.E} (hv : Tendsto v l (𝓝 q)) : Tendsto (fun i => (t (v i)).2) l (𝓝 (t q).2) :=
    (continuous_snd.tendsto _).comp ((t.continuousAt hq).tendsto.comp hv)
  refine (inv_mul_cancel (t q).2 ▸ (h2 hu).inv.mul (h2 hg)).congr' ?_
  filter_upwards [hu (t.open_source.mem_nhds hq)] with i hi
  rw [he _ hi, inv_mul_cancel_left]

variable {X X' E E' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace E]
  [TopologicalSpace E'] {K : Set X} {K' : Set X'} {p : E → K} {p' : E' → K'}

namespace DoubledSpace

open NonHausdorffDouble SingularInstanton

/-- **The points of a doubled space** over a point: two if the point lies in the doubled subset, and
one otherwise. -/
theorem card_fibre (hp : IsDoubleCover p) (x : X) [Decidable (x ∈ K)] :
    Nat.card {b : NonHausdorffDouble K p // b.proj = x} = if x ∈ K then 2 else 1 := by
  split_ifs with hx
  · let F (e : p ⁻¹' {(⟨x, hx⟩ : K)}) : {b : NonHausdorffDouble K p // b.proj = x} :=
      ⟨ofCover p e, congrArg Subtype.val e.2⟩
    rw [← hp.card_fiber ⟨x, hx⟩]
    refine (Nat.card_congr (Equiv.ofBijective F ⟨fun e e' h => ?_, ?_⟩)).symm
    · exact Subtype.ext (Sum.inr_injective (congrArg (fun b => b.1.toSum) h))
    · rintro ⟨⟨y | e, hb⟩, rfl⟩
      · exact absurd hx (hb y rfl)
      · exact ⟨⟨e, rfl⟩, rfl⟩
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨ofCompl p x hx, rfl⟩⟩
    rintro ⟨⟨y | e, hb⟩, rfl⟩ ⟨⟨y' | e', hb'⟩, h⟩
    · exact Subtype.ext (ext_toSum (congrArg Sum.inl h.symm))
    · exact absurd ((show (p e' : X) = y from h) ▸ (p e').2) hx
    · exact absurd (p e).2 hx
    · exact absurd (p e).2 hx

theorem surjective_of_isDoubleCover (hp : IsDoubleCover p) : Function.Surjective p := fun b => by
  obtain ⟨⟨e, he⟩⟩ := (Nat.card_ne_zero.1 (hp.card_fiber b ▸ two_ne_zero)).1
  exact ⟨e, he⟩

/-- The projection of a doubled space is locally injective. -/
theorem isLocallyInjective_proj (hK : IsClosed K) (hp : IsLocalHomeomorph p) :
    IsLocallyInjective (proj : NonHausdorffDouble K p → X) := by
  have key (U : Set X) {V : Set E} (hV : InjOn p V) :
      InjOn proj {b : NonHausdorffDouble K p | Sum.elim (· ∈ U) (· ∈ V) b.toSum} := by
    rintro ⟨x | e, hb⟩ hbV ⟨x' | e', hb'⟩ hbV' h
    · exact ext_toSum (congrArg Sum.inl h)
    · exact absurd ((show x = p e' from h) ▸ (p e').2) (hb x rfl)
    · exact absurd ((show (p e : X) = x' from h) ▸ (p e).2) (hb' x' rfl)
    · exact ext_toSum (congrArg Sum.inr (hV hbV hbV' (Subtype.ext h)))
  rintro ⟨x | e, hb⟩
  · exact ⟨_, isOpen_setOf_elim p hK.isOpen_compl isOpen_empty (by simp), hb x rfl,
      key _ (injOn_empty _)⟩
  · obtain ⟨V, hV, he, hpV⟩ := hp.isLocallyInjective e
    obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.1 (hp.isOpenMap V hV)
    exact ⟨_, isOpen_setOf_elim p hU hV hUV.symm, he, key U hpV⟩

/-- The projection of a doubled space has local sections. -/
theorem exists_section (hK : IsClosed K) (hp : IsDoubleCover p) (b : NonHausdorffDouble K p) :
    ∃ s : X → NonHausdorffDouble K p,
      s b.proj = b ∧ ContinuousAt s b.proj ∧ ∀ᶠ x in 𝓝 b.proj, (s x).proj = x := by
  have hin (c : K → E) {x : X} (hx : x ∈ K) :
      (ofSection (p := p) c x).toSum = .inr (c ⟨x, hx⟩) := by
    simp [ofSection, hx]
  have hout (c : K → E) {x : X} (hx : x ∉ K) : (ofSection (p := p) c x).toSum = .inl x := by
    simp [ofSection, hx]
  have key (c : K → E) (x : X) (h : ∀ hx : x ∈ K, ContinuousAt c ⟨x, hx⟩)
      (h' : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ K, p (c ⟨y, hy⟩) = ⟨y, hy⟩) :
      ContinuousAt (ofSection (p := p) c) x ∧ ∀ᶠ y in 𝓝 x, (ofSection (p := p) c y).proj = y := by
    refine ⟨TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_, h'.mono fun y hy => ?_⟩
    · rintro _ ⟨U, V, hU, hV, hpV, rfl⟩ hx
      rw [mem_ofPred_eq] at hx
      by_cases hxK : x ∈ K
      · rw [hin c hxK] at hx
        have hxU : p (c ⟨x, hxK⟩) ∈ Subtype.val ⁻¹' U := hpV ▸ mem_image_of_mem p hx
        rw [h'.self_of_nhds hxK] at hxU
        obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype _ _ _).1 (h hxK (hV.mem_nhds hx))
        filter_upwards [hU.mem_nhds hxU, hW] with y hyU hyW
        by_cases hy : y ∈ K
        · rw [mem_preimage, mem_ofPred_eq, hin c hy]
          exact @hWV ⟨y, hy⟩ hyW
        · rwa [mem_preimage, mem_ofPred_eq, hout c hy]
      · rw [hout c hxK] at hx
        filter_upwards [hU.mem_nhds hx, hK.isOpen_compl.mem_nhds hxK] with y hyU hy
        rwa [mem_preimage, mem_ofPred_eq, hout c hy]
    · by_cases hyK : y ∈ K
      · rw [proj, hin c hyK, Sum.elim_inr, hy]
      · rw [proj, hout c hyK, Sum.elim_inl, id]
  obtain ⟨x | e, hb⟩ := b
  · have hs := surjective_of_isDoubleCover hp
    exact ⟨_, ext_toSum (hout (Function.surjInv hs) (hb x rfl)), key _ _
      (fun h => absurd h (hb x rfl)) (.of_forall fun y _ => Function.surjInv_eq hs _)⟩
  · obtain ⟨t, he, rfl⟩ := hp.isCoveringMap.isLocalHomeomorph e
    obtain ⟨W, hW, hWt⟩ := (mem_nhds_subtype _ _ _).1 (t.open_target.mem_nhds (t.map_source he))
    exact ⟨_, ext_toSum ((hin t.symm (t e).2).trans (congrArg Sum.inr (t.left_inv he))), key _ _
      (fun _ => t.continuousAt_symm (t.map_source he))
      (eventually_of_mem hW fun y hy hyK => t.right_inv (@hWt ⟨y, hyK⟩ hy))⟩

end DoubledSpace

section BundleData

variable {P : SO3Bundle (NonHausdorffDouble K p)} {Q : Set P.E}
  {P' : SO3Bundle (NonHausdorffDouble K' p')} {Q' : Set P'.E} {U : Set X} {Φ : P.E → P'.E}

theorem DoubledSpace.surjective_proj (hp : IsDoubleCover p)
    (P : SO3Bundle (NonHausdorffDouble K p)) : Function.Surjective fun q => (P.proj q).proj := by
  classical
  intro x
  obtain ⟨b⟩ : Nonempty {b : NonHausdorffDouble K p // b.proj = x} :=
    (Nat.card_ne_zero.1 (by rw [card_fibre hp]; split_ifs <;> decide)).1
  exact (P.surjective_proj b).imp fun q hq => (congrArg _ hq).trans b.2

theorem DoubledSpace.continuous_proj (hp : IsDoubleCover p)
    (P : SO3Bundle (NonHausdorffDouble K p)) : Continuous fun q => (P.proj q).proj :=
  (NonHausdorffDouble.continuous_proj hp.isCoveringMap.continuous
    (surjective_of_isDoubleCover hp)).comp P.continuous_proj

/-- The projection of a bundle on a doubled space to the space has local sections. -/
theorem DoubledSpace.exists_bundle_section (hK : IsClosed K) (hp : IsDoubleCover p)
    (P : SO3Bundle (NonHausdorffDouble K p)) (q : P.E) : ∃ s : X → P.E,
      Tendsto s (𝓝 (P.proj q).proj) (𝓝 q) ∧ ∀ᶠ x in 𝓝 (P.proj q).proj, (P.proj (s x)).proj = x := by
  obtain ⟨s, hs, hsc, hsp⟩ := exists_section hK hp (P.proj q)
  obtain ⟨t, ht, -⟩ := P.exists_trivialization (P.proj q)
  rw [ContinuousAt, hs] at hsc
  refine ⟨fun x => t.toOpenPartialHomeomorph.symm (s x, (t q).2), ?_, ?_⟩
  · have h := (t.toOpenPartialHomeomorph.continuousAt_symm
      (t.mem_target.2 ht : (P.proj q, (t q).2) ∈ t.target)).tendsto
    rw [t.symm_apply_mk_proj (t.mem_source.2 ht)] at h
    exact h.comp (hsc.prodMk_nhds tendsto_const_nhds)
  · filter_upwards [hsp, hsc (t.open_baseSet.mem_nhds ht)] with x hx hxt
    exact (congrArg _ (t.proj_symm_apply' hxt)).trans hx

/-- Maps of singular bundle data are onto over each point, if `K` is the preimage of `K'`. -/
theorem IsBundleDataMap.exists_eq {f : X → X'} (h : IsBundleDataMap P Q P' Q' U f Φ)
    (hf : ∀ x, f x ∈ K' ↔ x ∈ K) (hp : IsDoubleCover p) (hp' : IsDoubleCover p') {x : X}
    (hx : x ∈ U) {q' : P'.E} (hq' : (P'.proj q').proj = f x) :
    ∃ q, (P.proj q).proj = x ∧ Φ q = q' := by
  classical
  obtain ⟨-, h2, h3, h4, -⟩ := h
  choose σ hσ using P.surjective_proj
  have hσx (b : {b : NonHausdorffDouble K p // b.proj = x}) : (P.proj (σ b)).proj = x := by
    rw [hσ, b.2]
  have hσU (b : {b : NonHausdorffDouble K p // b.proj = x}) : (P.proj (σ b)).proj ∈ U := by
    rwa [hσx]
  have hc := DoubledSpace.card_fibre hp x
  have hc' := DoubledSpace.card_fibre hp' (f x)
  have : Finite {b : NonHausdorffDouble K' p' // b.proj = f x} :=
    Nat.finite_of_card_ne_zero (by rw [hc']; split_ifs <;> decide)
  let F (b : {b : NonHausdorffDouble K p // b.proj = x}) :
    {b : NonHausdorffDouble K' p' // b.proj = f x} := ⟨P'.proj (Φ (σ b)), by rw [h3 _ (hσU b), hσx]⟩
  have hF : F.Injective := fun b b' h => by
    obtain ⟨g, hg⟩ := P'.exists_smul_eq (congrArg Subtype.val h)
    have h' := h4 (σ b') (op g • σ b) (hσU b') (by rw [P.proj_smul, hσx, hσx])
      ((h2 g _ (hσU b)).trans hg)
    exact Subtype.ext (by rw [← hσ b, ← P.proj_smul (op g), h', hσ])
  obtain ⟨b, hb⟩ := (hF.bijective_of_nat_card_le (by simp only [hc, hc', hf, le_refl])).2
    ⟨P'.proj q', hq'⟩
  obtain ⟨g, hg⟩ := P'.exists_smul_eq (congrArg Subtype.val hb)
  exact ⟨op g • σ b, by rw [P.proj_smul, hσx], (h2 g _ (hσU b)).trans hg⟩

/-- **Maps of singular bundle data have inverses**, if they lie over a homeomorphism that carries
the one doubled subset onto the other. -/
theorem IsBundleDataMap.exists_inverse {f : X ≃ₜ X'} (h : IsBundleDataMap P Q P' Q' U f Φ)
    (hU : IsOpen U) (hK : IsClosed K) (hf : f '' K = K') (hp : IsDoubleCover p)
    (hp' : IsDoubleCover p') :
    ∃ Φ' : P'.E → P.E, IsBundleDataMap P' Q' P Q (f.symm ⁻¹' U) f.symm Φ' ∧
      ∀ q, (P.proj q).proj ∈ U → Φ' (Φ q) = q := by
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  have hfK (x : X) : f x ∈ K' ↔ x ∈ K := hf ▸ f.injective.mem_set_image
  have hsurj (q' : P'.E) : ∃ q, (P.proj q).proj = f.symm (P'.proj q').proj ∧
      (f.symm (P'.proj q').proj ∈ U → Φ q = q') := by
    by_cases hq : f.symm (P'.proj q').proj ∈ U
    · obtain ⟨q, hq1, hq2⟩ := h.exists_eq hfK hp hp' hq (f.apply_symm_apply _).symm
      exact ⟨q, hq1, fun _ => hq2⟩
    · obtain ⟨q, hq1⟩ := DoubledSpace.surjective_proj hp P (f.symm (P'.proj q').proj)
      exact ⟨q, hq1, fun h => absurd h hq⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hinj {q q' : P.E} (hq : (P.proj q).proj ∈ U) (hq' : (P.proj q').proj ∈ U)
      (h : Φ q = Φ q') : q = q' := h4 q' q hq' (f.injective
    ((h3 q hq).symm.trans ((congrArg (fun y => (P'.proj y).proj) h).trans (h3 q' hq')))) h
  choose Φ' h3' hΦ' using hsurj
  have hU' {q' : P'.E} (hq : f.symm (P'.proj q').proj ∈ U) : (P.proj (Φ' q')).proj ∈ U := by
    rwa [h3']
  refine ⟨Φ', ⟨fun q' hq => ContinuousAt.continuousWithinAt ?_, fun g q' hq => ?_,
    fun q' _ => h3' q', fun q' q'' hq hqq h => ?_, fun q' hq hqK => ?_⟩, fun q hq => ?_⟩
  · -- near `q'`, the map `Φ'` is a local section through `Φ' q'` moved by elements of the group
    obtain ⟨s, hs, hsp⟩ := DoubledSpace.exists_bundle_section hK hp P (Φ' q')
    obtain ⟨N, hN, hqN, hNi⟩ := DoubledSpace.isLocallyInjective_proj (hf ▸ f.isClosedMap K hK)
      hp'.isCoveringMap.isLocalHomeomorph (P'.proj q')
    have hπ : Tendsto (fun y => f.symm (P'.proj y).proj) (𝓝 q') (𝓝 (P.proj (Φ' q')).proj) := by
      rw [h3']
      exact (f.symm.continuous.comp (DoubledSpace.continuous_proj hp' P')).tendsto q'
    have hw := hs.comp hπ
    have hΦw := (h1.continuousAt ((hU.preimage (DoubledSpace.continuous_proj hp P)).mem_nhds
      (hU' hq))).tendsto.comp hw
    rw [hΦ' q' hq] at hΦw
    have hwU : ∀ᶠ y in 𝓝 q', f.symm (P'.proj y).proj ∈ U ∧
        (P.proj (s (f.symm (P'.proj y).proj))).proj ∈ U ∧
          P'.proj (Φ (s (f.symm (P'.proj y).proj))) = P'.proj y := by
      filter_upwards [hπ.eventually hsp, hπ (hU.mem_nhds (hU' hq)),
        P'.continuous_proj.tendsto q' (hN.mem_nhds hqN),
        (P'.continuous_proj.tendsto q').comp hΦw (hN.mem_nhds hqN)] with y hy hyU h h'
      have hyU' : (P.proj (s (f.symm (P'.proj y).proj))).proj ∈ U := by rwa [hy]
      exact ⟨hyU, hyU', hNi h' h ((h3 _ hyU').trans ((congrArg f hy).trans (f.apply_symm_apply _)))⟩
    have hg (y : P'.E) : ∃ g : SO3, P'.proj (Φ (s (f.symm (P'.proj y).proj))) = P'.proj y →
        op g • Φ (s (f.symm (P'.proj y).proj)) = y := by
      by_cases h : P'.proj (Φ (s (f.symm (P'.proj y).proj))) = P'.proj y
      · exact (P'.exists_smul_eq h).imp fun _ h _ => h
      · exact ⟨1, fun h' => absurd h' h⟩
    choose g hg using hg
    have h := ((continuous_op.tendsto _).comp (tendsto_one_of_tendsto_smul P' hΦw
      (tendsto_id.congr' (hwU.mono fun y hy => (hg y hy.2.2).symm)))).smul hw
    rw [op_one, one_smul] at h
    refine h.congr' (hwU.mono fun y ⟨hy, hyU, hy'⟩ => hinj ?_ (hU' hy) ?_)
    · rwa [Function.comp_apply, Function.comp_apply, P.proj_smul]
    · exact (h2 _ _ hyU).trans ((hg y hy').trans (hΦ' y hy).symm)
  · refine hinj (hU' ?_) ?_ ?_
    · rwa [P'.proj_smul]
    · rw [P.proj_smul]
      exact hU' hq
    · rw [hΦ' _ (by rwa [P'.proj_smul]), h2 _ _ (hU' hq), hΦ' _ hq]
  · rw [← hΦ' q' hq, ← hΦ' q'' (by rwa [hqq]), h]
  · rw [← h5 _ (hU' hq) ?_, hΦ' _ hq]
    rwa [← hfK, h3', f.apply_symm_apply]
  · have hq' : f.symm (P'.proj (Φ q)).proj ∈ U := by rwa [h3 q hq, f.symm_apply_apply]
    exact hinj (hU' hq') hq (hΦ' _ hq')

end BundleData

end ComplementaryLemmas
