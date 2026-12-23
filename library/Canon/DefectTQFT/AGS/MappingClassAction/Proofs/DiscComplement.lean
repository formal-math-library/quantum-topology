import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Topology.BallComplement
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Cone
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSuperset
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Filling the disc left out by an open embedding

Let an open set of a closed surface be the image of the complement of an embedded closed disc in
a space, and let its complement in the surface be a closed disc.  If some loop far from the disc
is essential off the centre, the embedding extends from the complement of a larger disc to a
homeomorphism.

Route: the loops near the disc left out lift to the universal covering, so a circle close to it
bounds a disc, and the disc is filled along the rays.

## Main results

* `DefectTQFT.AGS.exists_isOpen_extension_closedBall`
* `DefectTQFT.AGS.exists_homeomorph_of_compl_disc`
-/

open Set Function Metric Topology

noncomputable section

namespace DefectTQFT.AGS

/-- A closed disc of a connected surface has a neighbourhood in which every circle bounds a
continuous disc of the surface. -/
theorem exists_isOpen_extension_closedBall {X : Type*} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {K : Set X}
    (h : ↥K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ ∀ γ : ℂ → X, ContinuousOn γ (sphere 0 1) →
      MapsTo γ (sphere 0 1) U →
        ∃ F : ℂ → X, ContinuousOn F (closedBall 0 1) ∧ EqOn F γ (sphere 0 1) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, tE, p, hp, hsurj, hE⟩ :=
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2))
      X).exists_isCoveringMap_simplyConnectedSpace
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
        ⟨0, mem_closedBall_self zero_le_one⟩
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).locallyPathConnectedSpace
  let ι : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X) :=
    ⟨fun z => h.symm z, continuous_subtype_val.comp h.symm.continuous⟩
  obtain ⟨e₀, he₀⟩ := hsurj (ι ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨A, ⟨-, hA⟩, -⟩ := hp.existsUnique_continuousMap_lifts ι _ e₀ he₀
  have hA' : ∀ z, p (A z) = h.symm z := fun z => congrFun hA z
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hinj : InjOn p (range A) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [hA', hA'] at hab
    rw [h.symm.injective (Subtype.ext hab)]
  obtain ⟨t, ht, hti⟩ := hinj.exists_mem_nhdsSet (isCompact_range A.continuous)
    (fun x _ => hp.continuous.continuousAt) fun x _ => by
      obtain ⟨e, he, hep⟩ := hp.isLocalHomeomorph x
      exact ⟨e.source, e.open_source.mem_nhds he, fun a ha b hb hab => e.injOn ha hb
        (by rw [← hep]; exact hab)⟩
  obtain ⟨V, hV, hVA, hVt⟩ := mem_nhdsSet_iff_exists.1 ht
  have hpo : IsOpenEmbedding (fun v : V => p v) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hp.continuous.comp continuous_subtype_val)
      (fun a b hab => Subtype.ext (hti (hVt a.2) (hVt b.2) hab))
      (hp.isOpenMap.comp hV.isOpenEmbedding_subtypeVal.isOpenMap)
  refine ⟨p '' V, hp.isOpenMap _ hV, fun x hx => ?_, fun γ hγ hγV => ?_⟩
  · exact ⟨A (h ⟨x, hx⟩), hVA ⟨_, rfl⟩, by rw [hA', h.symm_apply_apply]⟩
  · have hrange : ∀ z : sphere (0 : ℂ) 1, γ z ∈ range fun v : V => p v := fun z => by
      obtain ⟨v, hv, hvz⟩ := hγV z.2
      exact ⟨⟨v, hv⟩, hvz⟩
    let L : sphere (0 : ℂ) 1 → E := fun z => hpo.isEmbedding.toHomeomorph.symm ⟨γ z, hrange z⟩
    have hL : ∀ z, p (L z) = γ z := fun z =>
      congrArg Subtype.val (hpo.isEmbedding.toHomeomorph.apply_symm_apply ⟨γ z, hrange z⟩)
    have hLc : Continuous L := continuous_subtype_val.comp
      (hpo.isEmbedding.toHomeomorph.symm.continuous.comp
        (Continuous.subtype_mk hγ.domRestrict _))
    classical
    let L' : ℂ → E := fun z => if hz : z ∈ sphere (0 : ℂ) 1 then L ⟨z, hz⟩ else e₀
    have hL' : ContinuousOn L' (sphere 0 1) := continuousOn_iff_continuous_domRestrict.2
      (hLc.congr fun z => show L z = L' z by simp only [L', z.2, ↓reduceDIte])
    obtain ⟨F, hF, hFL⟩ := Canon.exists_continuousOn_closedBall_eqOn_sphere hL'
    refine ⟨fun z => p (F z), hp.continuous.comp_continuousOn hF, fun z hz => ?_⟩
    show p (F z) = γ z
    rw [hFL hz, show L' z = L ⟨z, hz⟩ from dif_pos hz, hL]

/-- A round open annulus is connected. -/
theorem isPreconnected_annulus {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected (ball (0 : EuclideanSpace ℝ (Fin 2)) b \ closedBall 0 a) := by
  have hs : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      _ _
  have he : (ball (0 : EuclideanSpace ℝ (Fin 2)) b \ closedBall 0 a) =
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.1 • q.2) '' Ioo a b ×ˢ sphere 0 1 := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_ball_zero_iff] at h1
      rw [mem_closedBall_zero_iff, not_le] at h2
      have hv : ‖v‖ ≠ 0 := by linarith
      refine ⟨(‖v‖, ‖v‖⁻¹ • v), ⟨⟨h2, h1⟩, mem_sphere_zero_iff_norm.2 ?_⟩, smul_inv_smul₀ hv v⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      have hn : ‖r • u‖ = r := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (ha.trans hr.1.le)]
      refine ⟨mem_ball_zero_iff.2 ?_, fun h => hr.1.not_ge ?_⟩
      · show ‖r • u‖ < b
        rw [hn]
        exact hr.2
      · have h' : ‖r • u‖ ≤ a := mem_closedBall_zero_iff.1 h
        rwa [hn] at h'
  rw [he]
  exact (isPreconnected_Ioo.prod hs).image _ (by fun_prop)

/-- The complement of an embedded closed disc in a connected space is preconnected. -/
theorem isPreconnected_compl_disc {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    {D : EuclideanSpace ℝ (Fin 2) → Y} (hD : IsOpenEmbedding D) {ρ : ℝ} (hρ : 0 < ρ) :
    IsPreconnected (D '' closedBall 0 ρ)ᶜ := by
  have h := Manifold3.isPreconnected_compl_image_closedBall
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num :
      1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)))
    (hD.comp (Homeomorph.smulOfNeZero ρ hρ.ne').isOpenEmbedding)
  rwa [image_comp, show (Homeomorph.smulOfNeZero ρ hρ.ne' :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' closedBall 0 1 =
    closedBall 0 ρ from (image_smul.trans (smul_unitClosedBall_of_nonneg hρ.le))] at h

/-- **Filling the disc.**  An open embedding, with a closed disc as the complement of its range in
a closed surface, of the complement of a closed disc in a connected space extends from the
complement of twice the disc to a homeomorphism. -/
theorem exists_homeomorph_of_compl_disc {C Y X : Type} [TopologicalSpace C] [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {D : EuclideanSpace ℝ (Fin 2) → Y} (hD : IsOpenEmbedding D)
    {J : C → Y} (hJ : IsOpenEmbedding J) (hJr : range J = (D '' closedBall 0 1)ᶜ)
    {e : C → X} (he : IsOpenEmbedding e)
    (hK : Nonempty (↥(range e)ᶜ ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {a : ↥({D 0}ᶜ : Set Y)} (l : Path a a) (hl : ∀ t, (l t : Y) ∉ D '' closedBall 0 2)
    (hess : ¬ l.Homotopic (Path.refl a)) :
    ∃ Φ : Y ≃ₜ X, ∀ c, J c ∉ D '' ball 0 2 → Φ (J c) = e c := by
  classical
  obtain ⟨h⟩ := hK
  obtain ⟨U, hUo, hKU, hU⟩ := exists_isOpen_extension_closedBall h
  have hY : Nonempty C := by
    have h1 : (a : Y) ∈ range J := by
      rw [hJr]
      exact fun ⟨v, hv, hva⟩ => hl 0 (by
        rw [l.source]; exact ⟨v, closedBall_subset_closedBall one_le_two hv, hva⟩)
    exact ⟨h1.choose⟩
  let j : Y → X := fun y => e (invFun J y)
  have hji : ∀ c, j (J c) = e c := fun c => congrArg e (leftInverse_invFun hJ.injective c)
  have hinvJ : ContinuousOn (invFun J) (range J) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hJ.isEmbedding.toHomeomorph.symm.continuous.congr fun y => ?_
    obtain ⟨c, hc⟩ := y.2
    rw [show y = hJ.isEmbedding.toHomeomorph c from Subtype.ext hc.symm,
      Homeomorph.symm_apply_apply]
    exact (leftInverse_invFun hJ.injective c).symm
  have hjc : ContinuousOn j (range J) := he.continuous.comp_continuousOn hinvJ
  have hjinj : InjOn j (range J) := by
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ hcc
    rw [hji, hji] at hcc
    rw [he.injective hcc]
  have hjopen : ∀ s, IsOpen s → s ⊆ range J → IsOpen (j '' s) := by
    intro s hs hsJ
    have h1 : j '' s = e '' (J ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨c, rfl⟩ := hsJ hy
        exact ⟨c, hy, (hji c).symm⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨J c, hc, hji c⟩
    rw [h1]
    exact he.isOpenMap _ (hs.preimage hJ.continuous)
  have hfar : ∀ {r : ℝ}, 1 < r → (D '' ball 0 r)ᶜ ⊆ range J := fun {r} hr => by
    rw [hJr]
    exact compl_subset_compl.2 (image_mono (closedBall_subset_ball hr))
  have hring : ∀ {v : EuclideanSpace ℝ (Fin 2)}, 1 < ‖v‖ → D v ∈ range J := fun {v} hv => by
    rw [hJr]
    rintro ⟨w, hw, hwv⟩
    rw [hD.injective hwv] at hw
    linarith [mem_closedBall_zero_iff.1 hw]
  -- a circle close to the disc left out
  obtain ⟨ρ, hρ1, hρ2, hρU⟩ : ∃ ρ, 1 < ρ ∧ ρ ≤ 2 ∧
      ∀ v : EuclideanSpace ℝ (Fin 2), 1 < ‖v‖ → ‖v‖ ≤ ρ → j (D v) ∈ U := by
    let B : Set C := e ⁻¹' Uᶜ
    have hB : IsCompact B :=
        he.isEmbedding.isInducing.isCompact_preimage' hUo.isClosed_compl.isCompact
      (fun x hx => by
        by_contra hn
        exact hx (hKU hn))
    have hM : IsCompact (D ⁻¹' (J '' B) ∩ closedBall 0 2) :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).inter_left
          ((hB.image hJ.continuous).isClosed.preimage
        hD.continuous)
    rcases (D ⁻¹' (J '' B) ∩ closedBall 0 2).eq_empty_or_nonempty with h0 | h0
    · refine ⟨2, one_lt_two, le_rfl, fun v hv hv2 => ?_⟩
      by_contra hn
      obtain ⟨c, hc⟩ := hring hv
      refine eq_empty_iff_forall_notMem.1 h0 v ⟨⟨c, ?_, hc⟩, mem_closedBall_zero_iff.2 hv2⟩
      show e c ∉ U
      rwa [← hji, hc]
    · obtain ⟨w, hw, hmin⟩ := hM.exists_isMinOn h0 continuous_norm.continuousOn
      have hw1 : 1 < ‖w‖ := by
        obtain ⟨c, -, hc⟩ := hw.1
        by_contra hn
        exact (hJr.le ⟨c, hc⟩ : D w ∈ _) ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 hn), rfl⟩
      have hw2 : ‖w‖ ≤ 2 := mem_closedBall_zero_iff.1 hw.2
      refine ⟨(1 + ‖w‖) / 2, by linarith, by linarith, fun v hv hv2 => ?_⟩
      by_contra hn
      obtain ⟨c, hc⟩ := hring hv
      have := hmin (a := v) ⟨⟨c, show e c ∉ U by rwa [← hji, hc], hc⟩,
        mem_closedBall_zero_iff.2 (by linarith)⟩
      simp only [mem_ofPred_eq] at this
      linarith
  have hρ0 : 0 < ρ := one_pos.trans hρ1
  let L := Complex.orthonormalBasisOneI.repr
  let γ : ℂ → X := fun z => j (D (ρ • L z))
  have hγv : ∀ z ∈ sphere (0 : ℂ) 1, ‖ρ • L z‖ = ρ := fun z hz => by
    rw [norm_smul, L.norm_map, mem_sphere_zero_iff_norm.1 hz, mul_one, Real.norm_eq_abs,
      abs_of_pos hρ0]
  have hγc : ContinuousOn γ (sphere 0 1) := hjc.comp
    (hD.continuous.comp (L.continuous.const_smul ρ)).continuousOn
    fun z hz => hring ((hγv z hz).symm ▸ hρ1)
  obtain ⟨F, hF, hFγ⟩ := hU γ hγc fun z hz =>
    hρU _ ((hγv z hz).symm ▸ hρ1) (hγv z hz).le
  have hP : Canon.HasPlaneCharts X :=
    Canon.hasPlaneCharts_of_manifoldInterior_eq_univ Canon.manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨G, hG, hrim⟩ := Canon.exists_isDiscMap_of_injOn_sphere hP hF fun z hz w hw hzw => by
    rw [hFγ hz, hFγ hw] at hzw
    have := hD.injective (hjinj (hring ((hγv z hz).symm ▸ hρ1)) (hring ((hγv w hw).symm ▸ hρ1)) hzw)
    exact L.injective (smul_right_injective _ hρ0.ne' this)
  -- the three parts of the surface
  let Cρ : Set X := j '' (D '' sphere 0 ρ)
  let O : Set X := j '' (D '' closedBall 0 ρ)ᶜ
  let I : Set X := (j '' (D '' ball 0 ρ)ᶜ)ᶜ
  have hrimC : G '' sphere 0 1 = Cρ := by
    rw [hrim, image_congr hFγ]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨_, mem_sphere_zero_iff_norm.2 (hγv z hz), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨L.symm (ρ⁻¹ • v), mem_sphere_zero_iff_norm.2 ?_, ?_⟩
      · rw [L.symm.norm_map, norm_smul, mem_sphere_zero_iff_norm.1 hv, norm_inv,
          Real.norm_eq_abs, abs_of_pos hρ0, inv_mul_cancel₀ hρ0.ne']
      · show j (D (ρ • L (L.symm (ρ⁻¹ • v)))) = _
        rw [L.apply_symm_apply, smul_inv_smul₀ hρ0.ne']
  have hOJ : (D '' closedBall 0 ρ)ᶜ ⊆ range J :=
    (compl_subset_compl.2 (image_mono ball_subset_closedBall)).trans (hfar hρ1)
  have hOo : IsOpen O :=
    hjopen _ ((isCompact_closedBall 0 ρ).image hD.continuous).isClosed.isOpen_compl hOJ
  have hOp : IsPreconnected O :=
    (isPreconnected_compl_disc hD hρ0).image j (hjc.mono hOJ)
  have hIo : IsOpen I :=
    ((hD.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn
      (hjc.mono (hfar hρ1))).isClosed.isOpen_compl
  have hsplit : (D '' ball 0 ρ)ᶜ = D '' sphere 0 ρ ∪ (D '' closedBall 0 ρ)ᶜ := by
    rw [← ball_union_sphere, image_union, compl_union, union_inter_distrib_left, union_compl_self,
      inter_univ, eq_comm, union_eq_right]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    rw [hD.injective hwv, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hw
    exact lt_irrefl _ hw
  have hI : I = (Cρ ∪ O)ᶜ := by
    show (j '' (D '' ball 0 ρ)ᶜ)ᶜ = _
    rw [hsplit, image_union]
  have hCO : Disjoint Cρ O := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, ⟨v, hv, rfl⟩, rfl⟩ ⟨y', hy', he'⟩
    rw [hjinj (hOJ hy') (hring ((mem_sphere_zero_iff_norm.1 hv).symm ▸ hρ1)) he'] at hy'
    exact hy' ⟨v, sphere_subset_closedBall hv, rfl⟩
  -- the inner part is connected
  let A : Set X := j '' (D '' (ball 0 ρ \ closedBall 0 1))
  have hAJ : D '' (ball 0 ρ \ closedBall 0 1) ⊆ range J := by
    rintro _ ⟨v, hv, rfl⟩
    exact hring (not_le.1 fun h => hv.2 (mem_closedBall_zero_iff.2 h))
  have hIA : I = (range e)ᶜ ∪ A := by
    ext x
    constructor
    · intro hx
      by_cases hxe : x ∈ range e
      · obtain ⟨c, rfl⟩ := hxe
        refine Or.inr ⟨J c, ?_, hji c⟩
        by_contra hn
        refine hx ⟨J c, fun ⟨v, hv, hvc⟩ => hn ⟨v, ⟨hv, fun hv1 => ?_⟩, hvc⟩, hji c⟩
        exact (hJr.le ⟨c, rfl⟩ : J c ∈ _) ⟨v, hv1, hvc⟩
      · exact Or.inl hxe
    · rintro (hx | ⟨y, hy, rfl⟩) ⟨y', hy', he'⟩
      · obtain ⟨c, rfl⟩ := hfar hρ1 hy'
        exact hx ⟨c, (hji c).symm.trans he'⟩
      · rw [hjinj (hfar hρ1 hy') (hAJ hy) he'] at hy'
        exact hy' (image_mono sdiff_subset hy)
  have hKne : ((range e)ᶜ : Set X).Nonempty := ⟨_, (h.symm ⟨0, mem_closedBall_self zero_le_one⟩).2⟩
  have hKp : IsPreconnected ((range e)ᶜ : Set X) := by
    have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    exact isPreconnected_iff_preconnectedSpace.2
      (h.symm.surjective.denseRange.preconnectedSpace h.symm.continuous)
  have hIp : IsPreconnected I := by
    have hAp : IsPreconnected A := by
      refine IsPreconnected.image ?_ j (hjc.mono hAJ)
      exact (isPreconnected_annulus zero_le_one).image D hD.continuous.continuousOn
    have hmeet : ((range e)ᶜ ∩ closure A).Nonempty := by
      by_contra hn
      have hopen : IsOpen ((range e)ᶜ : Set X) := by
        have : ((range e)ᶜ : Set X) = I ∩ (closure A)ᶜ := by
          rw [hIA]
          ext x
          exact ⟨fun hx => ⟨Or.inl hx, fun hx' => hn ⟨x, hx, hx'⟩⟩,
            fun hx => hx.1.resolve_right fun h' => hx.2 (subset_closure h')⟩
        rw [this]
        exact hIo.inter isClosed_closure.isOpen_compl
      rcases isClopen_iff.1 ⟨he.isOpen_range.isClosed_compl, hopen⟩ with h' | h'
      · exact hKne.ne_empty h'
      · exact (compl_univ_iff.1 h').subset ⟨hY.some, rfl⟩
    obtain ⟨x, hx, hxA⟩ := hmeet
    rw [hIA, show (range e)ᶜ ∪ A = (range e)ᶜ ∪ insert x A from
      (union_subset_union_right _ (subset_insert x A)).antisymm (union_subset subset_union_left
        (insert_subset (Or.inl hx) subset_union_right))]
    exact hKp.union x hx (mem_insert x A) (hAp.subset_closure (subset_insert _ _)
      (insert_subset hxA subset_closure))
  -- the disc is the inner part
  set B := G '' ball 0 1
  have hGc : G '' closedBall 0 1 = B ∪ Cρ := by rw [← hrimC, ← image_union, ball_union_sphere]
  have hBC : Disjoint B Cρ := by
    rw [← hrimC]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    rw [hG.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hz) hwz] at hw
    exact sphere_disjoint_ball.le_bot ⟨hw, hz⟩
  have hBo : IsOpen B := hG.isOpen_image_ball hP
  have hBp : IsPreconnected B :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image G (hG.continuousOn.mono ball_subset_closedBall)
  have hBne : B.Nonempty := ⟨G 0, mem_image_of_mem G (mem_ball_self one_pos)⟩
  have hinside : ∀ S : Set X, IsPreconnected S → Disjoint S Cρ → (S ∩ B).Nonempty → S ⊆ B := by
    intro S hS hSC hSB
    have hcover : S ⊆ B ∪ (G '' closedBall 0 1)ᶜ := fun x hx => by
      by_cases hxG : x ∈ G '' closedBall 0 1
      · rw [hGc] at hxG
        exact Or.inl (hxG.resolve_right fun hC => disjoint_left.1 hSC hx hC)
      · exact Or.inr hxG
    have hnone : S ∩ (B ∩ (G '' closedBall 0 1)ᶜ) = ∅ :=
      subset_empty_iff.1 fun x hx => hx.2.2 (hGc ▸ Or.inl hx.2.1)
    refine (isPreconnected_iff_subset_of_disjoint.1 hS B _ hBo
      hG.isCompact_image.isClosed.isOpen_compl hcover hnone).resolve_right fun h' => ?_
    obtain ⟨x, hxS, hxB⟩ := hSB
    exact absurd (hGc ▸ Or.inl hxB : x ∈ G '' closedBall 0 1) (h' hxS)
  have hBI : B = I := by
    have hcover : B ⊆ O ∪ I := fun x hx => by
      by_cases hxO : x ∈ O
      · exact Or.inl hxO
      · rw [hI]
        exact Or.inr fun h'' => h''.elim (disjoint_left.1 hBC hx) hxO
    have hnone : B ∩ (O ∩ I) = ∅ := by
      rw [hI]
      exact subset_empty_iff.1 fun x hx => hx.2.2 (Or.inr hx.2.1)
    rcases isPreconnected_iff_subset_of_disjoint.1 hBp O I hOo hIo hcover hnone with h' | h'
    · -- the outer part has an essential loop
      exfalso
      have hOB : O ⊆ B := hinside O hOp hCO.symm (hBne.mono (subset_inter h' subset_rfl))
      have hlO : ∀ t, (l t : Y) ∈ (D '' closedBall 0 ρ)ᶜ := fun t ht =>
        hl t (image_mono (closedBall_subset_closedBall hρ2) ht)
      have hback : ∀ z : ball (0 : ℂ) 1, G z ∈ range e ∧
          J (invFun e (G z)) ∈ ({D 0}ᶜ : Set Y) := fun z => by
        obtain ⟨y, hy, hyz⟩ := h' (mem_image_of_mem G z.2)
        obtain ⟨c, rfl⟩ := hOJ hy
        rw [hji] at hyz
        refine ⟨⟨c, hyz⟩, ?_⟩
        rw [← hyz, leftInverse_invFun he.injective c]
        exact fun h0 => hy ⟨0, mem_closedBall_self hρ0.le, h0.symm⟩
      have hinve : ContinuousOn (invFun e) (range e) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine he.isEmbedding.toHomeomorph.symm.continuous.congr fun y => ?_
        obtain ⟨c, hc⟩ := y.2
        rw [show y = he.isEmbedding.toHomeomorph c from Subtype.ext hc.symm,
          Homeomorph.symm_apply_apply]
        exact (leftInverse_invFun he.injective c).symm
      let ψ : C(ball (0 : ℂ) 1, ↥({D 0}ᶜ : Set Y)) := ⟨fun z => ⟨_, (hback z).2⟩,
        (hJ.continuous.comp (hinve.comp_continuous (hG.continuousOn.comp_continuous
          continuous_subtype_val fun z => ball_subset_closedBall z.2)
          fun z => (hback z).1)).subtype_mk _⟩
      have hjl : ∀ t, j (l t : Y) ∈ B := fun t => hOB ⟨_, hlO t, rfl⟩
      have hjlG : ∀ t, j (l t : Y) ∈ G '' closedBall 0 1 := fun t => hGc ▸ Or.inl (hjl t)
      have hjlm : ∀ t, invFunOn G (closedBall 0 1) (j (l t : Y)) ∈ ball (0 : ℂ) 1 := fun t => by
        obtain ⟨z, hz, hzt⟩ := hjl t
        rw [← hzt, hG.injOn.leftInvOn_invFunOn (ball_subset_closedBall hz)]
        exact hz
      let m : unitInterval → ball (0 : ℂ) 1 := fun t => ⟨_, hjlm t⟩
      have hm : ∀ t, ψ (m t) = l t := fun t => by
        refine Subtype.ext ?_
        show J (invFun e (G (invFunOn G (closedBall 0 1) (j (l t : Y))))) = _
        rw [invFunOn_eq (hjlG t)]
        obtain ⟨c, hc⟩ := hOJ (hlO t)
        rw [← hc, hji, leftInverse_invFun he.injective c]
      have hmc : Continuous m := by
        refine Continuous.subtype_mk ?_ _
        refine ((Canon.continuousOn_invFunOn
            (isCompact_closedBall _ _) hG.continuousOn hG.injOn).comp_continuous ?_ hjlG)
        exact hjc.comp_continuous (continuous_subtype_val.comp l.continuous) fun t => hOJ (hlO t)
      have : ContractibleSpace (ball (0 : ℂ) 1) :=
        (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
      let p : Path (m 0) (m 1) := ⟨⟨m, hmc⟩, rfl, rfl⟩
      have e01 : m 0 = m 1 := Subtype.ext (by simp [m])
      have hh := ((SimplyConnectedSpace.paths_homotopic p ((Path.refl (m 0)).cast rfl e01.symm)).map
        ψ).pathCast ((hm 0).trans l.source).symm ((hm 1).trans l.target).symm
      refine hess ?_
      convert hh using 1
      · exact Path.ext (funext fun t => (hm t).symm)
      · exact Path.ext (funext fun t => ((hm 0).trans l.source).symm)
    · exact h'.antisymm (hinside I hIp (disjoint_left.2 fun x hx hC => by
        rw [hI] at hx; exact hx (Or.inl hC)) (hBne.mono (subset_inter h' subset_rfl)))
  -- the filling along the rays
  let Γ : EuclideanSpace ℝ (Fin 2) → ℂ := fun u => invFunOn G (closedBall 0 1) (j (D (ρ • u)))
  have hu : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, j (D (ρ • u)) ∈ Cρ := fun u hu =>
    ⟨_, ⟨_, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs, abs_of_pos hρ0]),
      rfl⟩, rfl⟩
  have hΓG : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, G (Γ u) = j (D (ρ • u)) := fun u hu' =>
    invFunOn_eq (hGc ▸ Or.inr (hu u hu') : j (D (ρ • u)) ∈ G '' closedBall 0 1)
  have hΓ : MapsTo Γ (sphere 0 1) (sphere 0 1) := fun u hu' => by
    obtain ⟨z, hz, hzu⟩ := hrimC.ge (hu u hu')
    rw [show Γ u = z from (congrArg _ hzu.symm).trans
      (hG.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hz))]
    exact hz
  have hρJ : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      D (ρ • u) ∈ range J := fun u hu' => hring (by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hu', mul_one, Real.norm_eq_abs, abs_of_pos hρ0]
    exact hρ1)
  have hΓc : ContinuousOn Γ (sphere 0 1) :=
    (Canon.continuousOn_invFunOn (isCompact_closedBall _ _) hG.continuousOn hG.injOn).comp
      (hjc.comp (hD.continuous.comp (continuous_const_smul ρ)).continuousOn hρJ)
      fun u hu' => hGc ▸ Or.inr (hu u hu')
  have hΓi : InjOn Γ (sphere 0 1) := fun u hu' u' hu'' he' => by
    have h1 := congrArg G he'
    rw [hΓG u hu', hΓG u' hu''] at h1
    exact smul_right_injective _ hρ0.ne' (hD.injective (hjinj (hρJ u hu') (hρJ u' hu'') h1))
  have hΓs : SurjOn Γ (sphere 0 1) (sphere 0 1) := fun z hz => by
    obtain ⟨_, ⟨v, hv, rfl⟩, hvz⟩ := hrimC.le (mem_image_of_mem G hz)
    refine ⟨ρ⁻¹ • v, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
    · rw [norm_smul, mem_sphere_zero_iff_norm.1 hv, norm_inv, Real.norm_eq_abs, abs_of_pos hρ0,
        inv_mul_cancel₀ hρ0.ne']
    · show invFunOn G _ (j (D (ρ • ρ⁻¹ • v))) = z
      rw [smul_inv_smul₀ hρ0.ne', hvz,
        hG.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hz)]
  let R : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => Canon.ChainMail.radialExtend Γ (ρ⁻¹ • v)
  have hRn : ∀ v, ‖R v‖ = ρ⁻¹ * ‖v‖ := fun v => by
    rw [Canon.ChainMail.norm_radialExtend hΓ, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hρ0]
  have hRlt : ∀ v, ‖R v‖ < 1 ↔ ‖v‖ < ρ := fun v => by
    rw [hRn, inv_mul_eq_div, div_lt_one hρ0]
  let f : Y → X := fun y => if y ∈ D '' ball 0 ρ then G (R (invFun D y)) else j y
  have hfin : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ, f (D v) = G (R v) := fun v hv => by
    by_cases hv' : D v ∈ D '' ball 0 ρ
    · show (if _ then _ else _) = _
      rw [if_pos hv', leftInverse_invFun hD.injective v]
    · show (if _ then _ else _) = _
      have hn : ‖v‖ = ρ := (mem_closedBall_zero_iff.1 hv).antisymm
        (not_lt.1 fun h => hv' ⟨v, mem_ball_zero_iff.2 h, rfl⟩)
      have h1 : ρ⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, hn, norm_inv, Real.norm_eq_abs, abs_of_pos hρ0, inv_mul_cancel₀ hρ0.ne'])
      rw [if_neg hv', show R v = Γ (ρ⁻¹ • v) from
        Canon.ChainMail.radialExtend_of_norm_eq (mem_sphere_zero_iff_norm.1 h1), hΓG _ h1,
        smul_inv_smul₀ hρ0.ne']
  have hRmem : ∀ {v}, v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ →
      R v ∈ closedBall (0 : ℂ) 1 := fun {v} hv => by
    rw [mem_closedBall_zero_iff, hRn, inv_mul_eq_div, div_le_one hρ0]
    exact mem_closedBall_zero_iff.1 hv
  have hfc : Continuous f := by
    rw [← continuousOn_univ, show (univ : Set Y) = D '' closedBall 0 ρ ∪ (D '' ball 0 ρ)ᶜ from
      (eq_univ_of_forall fun y => (em (y ∈ D '' ball 0 ρ)).imp
        (fun h => image_mono ball_subset_closedBall h) id).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((isCompact_closedBall 0 ρ).image hD.continuous).isClosed
      (hD.isOpenMap _ isOpen_ball).isClosed_compl
    · have hinvD : ContinuousOn (invFun D) (D '' closedBall 0 ρ) :=
        (Canon.continuousOn_invFunOn (isCompact_closedBall _ _) hD.continuous.continuousOn
          hD.injective.injOn).congr fun y hy => by
          obtain ⟨v, hv, rfl⟩ := hy
          rw [leftInverse_invFun hD.injective v, hD.injective.injOn.leftInvOn_invFunOn hv]
      refine (hG.continuousOn.comp (((Canon.ChainMail.continuous_radialExtend hΓ hΓc).comp
        (continuous_const_smul ρ⁻¹)).comp_continuousOn hinvD) ?_).congr ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [Function.comp_apply, leftInverse_invFun hD.injective v]
        exact hRmem hv
      · rintro _ ⟨v, hv, rfl⟩
        simp only [Function.comp_apply, leftInverse_invFun hD.injective v]
        exact hfin v hv
    · exact (hjc.mono (hfar hρ1)).congr fun y hy => if_neg hy
  have hfB : ∀ y, y ∈ D '' ball 0 ρ → f y ∈ B := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hfin v (ball_subset_closedBall hv)]
    exact ⟨R v, mem_ball_zero_iff.2 ((hRlt v).2 (mem_ball_zero_iff.1 hv)), rfl⟩
  have hfO : ∀ y ∉ D '' ball 0 ρ, f y ∉ B := fun y hy hB => by
    rw [show f y = j y from if_neg hy, hBI] at hB
    exact hB ⟨y, hy, rfl⟩
  have hfbij : Bijective f := by
    refine ⟨fun y y' heq => ?_, fun x => ?_⟩
    · by_cases h1 : y ∈ D '' ball 0 ρ <;> by_cases h2 : y' ∈ D '' ball 0 ρ
      · obtain ⟨v, hv, rfl⟩ := h1
        obtain ⟨w, hw, rfl⟩ := h2
        rw [hfin v (ball_subset_closedBall hv), hfin w (ball_subset_closedBall hw)] at heq
        exact congrArg D (smul_right_injective _ (inv_ne_zero hρ0.ne')
          (Canon.ChainMail.injective_radialExtend hΓ hΓi (hG.injOn
            (hRmem (ball_subset_closedBall hv)) (hRmem (ball_subset_closedBall hw)) heq)))
      · exact absurd (heq ▸ hfB y h1) (hfO y' h2)
      · exact absurd (heq.symm ▸ hfB y' h2) (hfO y h1)
      · rw [show f y = j y from if_neg h1, show f y' = j y' from if_neg h2] at heq
        exact hjinj (hfar hρ1 h1) (hfar hρ1 h2) heq
    · by_cases hx : x ∈ B
      · obtain ⟨z, hz, rfl⟩ := hx
        obtain ⟨w, hw⟩ := Canon.ChainMail.surjective_radialExtend (Γ := Γ) hΓs z
        have hRw : R (ρ • w) = z := by
          show Canon.ChainMail.radialExtend Γ (ρ⁻¹ • ρ • w) = z
          rw [inv_smul_smul₀ hρ0.ne', hw]
        have hwρ : ‖ρ • w‖ < ρ := (hRlt _).1 (by rw [hRw]; exact mem_ball_zero_iff.1 hz)
        exact ⟨D (ρ • w), by rw [hfin _ (mem_closedBall_zero_iff.2 hwρ.le), hRw]⟩
      · rw [hBI, show (x ∉ I) ↔ x ∈ j '' (D '' ball 0 ρ)ᶜ from not_not] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, if_neg hy⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfbij) hfc,
    fun c hc => ?_⟩
  show f (J c) = e c
  have hn : J c ∉ D '' ball 0 ρ := fun h' => hc (image_mono (ball_subset_ball hρ2) h')
  exact (if_neg hn).trans (hji c)

end DefectTQFT.AGS
