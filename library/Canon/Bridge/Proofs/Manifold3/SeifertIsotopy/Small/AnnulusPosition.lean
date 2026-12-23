/-
A thickened annulus brought into position for the sweep.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.SmoothEnds
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.GenericPosition

/-!
# The position of the cabling annulus

A thickened annulus has its rims below a band of regular values of a height and misses a closed
set. An isotopy of the space fixing the set makes it smooth and embedded, makes the ends of the
band regular on it, and makes it cross each level of the band with one sign of tangency, while
the rims stay in a given open set.

## Main results

* `Manifold3.SeifertIsotopy.exists_smoothing_step`
* `Manifold3.SeifertIsotopy.exists_smooth_annulus`
* `Manifold3.SeifertIsotopy.exists_crossing_position`
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [CompactSpace M] in
/-- **A step of smoothing.** An open embedding of an open set of the product of the plane and the
line becomes a local diffeomorphism on a compact set by an isotopy supported in a given open set
that contains its image, which keeps in place a compact set where it is one already. -/
theorem exists_smoothing_step {e : ℂ × ℝ → M} {O : TopologicalSpace.Opens (ℂ × ℝ)}
    (he : IsOpenEmbedding fun x : O => e x) {C K : Set (ℂ × ℝ)} (hC : IsCompact C)
    (hCO : C ⊆ O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hKreg : ∀ x ∈ K, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e x) {W : Set M}
    (hW : IsOpen W) (hCW : MapsTo e C W) :
    ∃ T : M ≃ₜ M, Canon.IsIsotopicToIdRel (Wᶜ ∪ e '' K) T ∧
      ∀ x ∈ C ∪ K, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (T ∘ e) x := by
  have hec : ContinuousOn e O := continuousOn_iff_continuous_domRestrict.2 he.continuous
  obtain ⟨D, hD, hCD, hDW⟩ := exists_compact_between hC
    (hec.isOpen_inter_preimage O.isOpen hW) fun x hx => ⟨hCO hx, hCW hx⟩
  have hcpt : ∀ {A : Set (ℂ × ℝ)}, IsCompact A → A ⊆ O →
      IsCompact (Subtype.val ⁻¹' A : Set O) := fun {A} hA hAO =>
    IsInducing.subtypeVal.isCompact_preimage' hA (by rwa [Subtype.range_coe])
  obtain ⟨T, hT, hreg⟩ := exists_isIsotopicToIdRel_regular_embedding
    (I := 𝓘(ℝ, ℂ × ℝ)) (P := O) (by simp [Complex.finrank_real_complex]) he
    (C := Subtype.val ⁻¹' C) (K := Subtype.val ⁻¹' K) (U := Subtype.val ⁻¹' interior D)
    (D := Subtype.val ⁻¹' D) (hcpt hC hCO) (hK.isClosed.preimage continuous_subtype_val)
    (fun x hx => (O.isLocalDiffeomorph_val x).comp _ _ (hKreg _ hx))
    (isOpen_interior.preimage continuous_subtype_val) (preimage_mono hCD)
    (hcpt hD fun x hx => (hDW hx).1) (preimage_mono interior_subset)
  refine ⟨T, hT.mono (union_subset_union ?_ ?_), fun x hx => ?_⟩
  · exact compl_subset_compl.2 (image_subset_iff.2 fun y hy => (hDW hy).2)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hKO hx⟩, hx, rfl⟩
  · exact (O.isLocalDiffeomorph_val ⟨x, union_subset hCO hKO hx⟩).of_comp_right
      (hreg _ hx)

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- An isotopy fixed outside a set keeps it. -/
theorem mapsTo_of_fixed {F : unitInterval × M ≃ₜ unitInterval × M} (hF : ∀ p, (F p).1 = p.1)
    {A : Set M} (hA : ∀ s, ∀ x ∈ A, F (s, x) = (s, x)) (s : unitInterval) :
    MapsTo (fun x => (F (s, x)).2) Aᶜ Aᶜ := fun x hx hy => hx <| by
  have h1 : F (s, (F (s, x)).2) = F (s, x) := by
    rw [hA s _ hy]
    exact Prod.ext (hF (s, x)).symm rfl
  have h2 : (F (s, x)).2 = x := congrArg Prod.snd (F.injective h1)
  rwa [← h2]

/-- **A smooth annulus.** A thickened annulus in an open set, with rims in a smaller one, is
carried within them by an isotopy fixed outside to a smooth embedded annulus, which a smooth
function with nonzero differential there cuts out. -/
theorem exists_smooth_annulus {e : ℂ × ℝ → M}
    {O : TopologicalSpace.Opens (ℂ × ℝ)} (he : IsOpenEmbedding fun x : O => e x)
    (hAO : sweepAnnulus ×ˢ {(0 : ℝ)} ⊆ (O : Set (ℂ × ℝ))) {W L : Set M} (hW : IsOpen W)
    (hL : IsOpen L) (hLW : L ⊆ W) (heW : ∀ z ∈ sweepAnnulus, e (z, 0) ∈ W)
    (heL : ∀ z ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2, e (z, 0) ∈ L) :
    ∃ (a : ℂ → M) (U : Set ℂ) (G : ℝ × ℂ → M) (F : M → ℝ), IsOpen U ∧ sweepAnnulus ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a U ∧ InjOn a sweepAnnulus ∧
      (∀ z ∈ sweepAnnulus, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a z)) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ z ∈ U, F (a z) = 0) ∧
      (∀ z ∈ sweepAnnulus, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (a z) ≠ 0) ∧
      ContinuousOn G (univ ×ˢ sweepAnnulus) ∧ (∀ z, G (0, z) = e (z, 0)) ∧
      (∀ z, G (1, z) = a z) ∧ (∀ s, ∀ z ∈ sweepAnnulus, G (s, z) ∈ W) ∧
      (∀ s, ∀ z ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2, G (s, z) ∈ L) ∧
      ∃ k : M ≃ₜ M, Canon.IsIsotopicToIdRel Wᶜ k ∧ ∀ z, k (e (z, 0)) = a z := by
  set A₀ : Set (ℂ × ℝ) := sweepAnnulus ×ˢ {(0 : ℝ)} with hA₀
  set R : Set ℂ := sphere 0 1 ∪ sphere 0 2
  have hRA : R ⊆ sweepAnnulus := by
    rintro z (hz | hz) <;> rw [mem_sphere_zero_iff_norm] at hz <;>
      simp [hz]
  have hAc : IsCompact sweepAnnulus := (isCompact_closedBall 0 2).diff isOpen_ball
  have hA₀c : IsCompact A₀ := hAc.prod isCompact_singleton
  have hRc : IsCompact (R ×ˢ {(0 : ℝ)}) :=
    ((isCompact_sphere 0 1).union (isCompact_sphere 0 2)).prod isCompact_singleton
  have hRO : R ×ˢ {(0 : ℝ)} ⊆ (O : Set (ℂ × ℝ)) :=
    (prod_mono hRA subset_rfl).trans hAO
  -- the rims first, below the band
  obtain ⟨T₁, hT₁, hreg₁⟩ := exists_smoothing_step he hRc hRO
    isCompact_empty (empty_subset _) (by simp) hL (by rintro ⟨z, r⟩ ⟨hz, rfl⟩; exact heL z hz)
  obtain ⟨F₁, hF₁, hF₁0, hF₁1, hF₁A⟩ := id hT₁
  have hkeep₁ : ∀ (s : unitInterval) x, x ∈ L → (F₁ (s, x)).2 ∈ L := fun s x hx => by
    simpa using mapsTo_of_fixed hF₁ (A := Lᶜ) (fun s x hx => hF₁A s x (.inl hx)) s (not_not.2 hx)
  have hkeepW₁ : ∀ (s : unitInterval) x, x ∈ W → (F₁ (s, x)).2 ∈ W := fun s x hx => by
    simpa using mapsTo_of_fixed hF₁ (A := Wᶜ)
      (fun s x hx => hF₁A s x (.inl fun h => hx (hLW h))) s (not_not.2 hx)
  -- then the annulus, with the rims in place
  have heW₁ : MapsTo (T₁ ∘ e) A₀ W := by
    rintro ⟨z, r⟩ ⟨hz, rfl⟩
    simpa [hF₁1] using hkeepW₁ 1 _ (heW z hz)
  obtain ⟨T₂, hT₂, hreg₂⟩ := exists_smoothing_step
    (e := T₁ ∘ e) (T₁.isOpenEmbedding.comp he) hA₀c hAO hRc hRO
    (fun x hx => hreg₁ x (.inl hx)) hW heW₁
  obtain ⟨F₂, hF₂, hF₂0, hF₂1, hF₂A⟩ := id hT₂
  have hkeepW₂ : ∀ (s : unitInterval) x, x ∈ W → (F₂ (s, x)).2 ∈ W := fun s x hx => by
    simpa using mapsTo_of_fixed hF₂ (A := Wᶜ) (fun s x hx => hF₂A s x (.inl hx)) s (not_not.2 hx)
  let e₂ : ℂ × ℝ → M := T₂ ∘ T₁ ∘ e
  have he₂ : InjOn e₂ O := fun x hx y hy hxy =>
    congrArg Subtype.val (he.injective
      (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (T₁.injective (T₂.injective hxy)))
  -- where the new embedding is regular
  let V : Set (ℂ × ℝ) := O ∩ {x | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e₂ x}
  have hV : IsOpen V := by
    refine O.isOpen.inter (isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, hΦ⟩ => ?_)
    exact mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  have hAV : A₀ ⊆ V := fun x hx => ⟨hAO hx, hreg₂ x (.inl hx)⟩
  let a : ℂ → M := fun z => e₂ (z, 0)
  let U : Set ℂ := (fun z => (z, (0 : ℝ))) ⁻¹' V
  have hU : IsOpen U := hV.preimage (by fun_prop)
  have hAU : sweepAnnulus ⊆ U := fun z hz => hAV ⟨hz, rfl⟩
  have hι : ∀ z : ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ (fun z => (z, (0 : ℝ))) z := fun z =>
    (contDiff_prodMk_left (0 : ℝ)).contMDiff.contMDiffAt
  have ha : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a U := fun z hz =>
    ((hz.2.contMDiffAt).comp z (hι z)).contMDiffWithinAt
  -- the transverse coordinate of the new embedding
  let ρ : M → ℝ := fun y => (invFunOn e₂ O y).2
  have hleft : ∀ x ∈ O, invFunOn e₂ O (e₂ x) = x := fun x hx => he₂.leftInvOn_invFunOn hx
  have hVo : IsOpen (e₂ '' V) := by
    rw [show e₂ '' V = (T₂ ∘ T₁ ∘ fun x : O => e x) '' (Subtype.val ⁻¹' V : Set O) from
      Set.ext fun y => ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx.1⟩, hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e⟩⟩]
    exact T₂.isOpenMap.comp (T₁.isOpenMap.comp he.isOpenMap) _
      (hV.preimage continuous_subtype_val)
  have hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ (e₂ '' V) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hx.2
    have hnear : ∀ᶠ y in 𝓝 (e₂ x), ρ y = (Φ.symm y).2 := by
      have hmem : e₂ x ∈ Φ.target ∧ Φ.symm (e₂ x) ∈ O := by
        rw [hΦ hxΦ]
        exact ⟨Φ.map_source hxΦ, by rw [show Φ.symm (Φ x) = x from Φ.left_inv hxΦ]; exact hx.1⟩
      filter_upwards [Φ.open_target.mem_nhds hmem.1,
        ((Φ.symm.contMDiffOn_toFun.continuousOn.continuousAt
          (Φ.open_target.mem_nhds hmem.1)).preimage_mem_nhds (O.isOpen.mem_nhds hmem.2))] with y hy hyO
      show (invFunOn e₂ O y).2 = _
      rw [← hleft _ hyO, hΦ (Φ.symm.map_source hy), show Φ (Φ.symm y) = y from Φ.right_inv hy]
    exact ((contDiff_snd.contMDiff.contMDiffAt.comp _
      (Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds (hΦ hxΦ ▸ Φ.map_source hxΦ))))
        |>.congr_of_eventuallyEq hnear).contMDiffWithinAt
  obtain ⟨N, hN, hAN, hNV⟩ := exists_compact_between
    (hA₀c.image_of_continuousOn ((T₂.continuous.comp T₁.continuous).comp_continuousOn
      ((continuousOn_iff_continuous_domRestrict.2 he.continuous).mono hAO))) hVo (image_mono hAV)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (I := 𝓡 3) (hA₀c.image_of_continuousOn ((T₂.continuous.comp T₁.continuous).comp_continuousOn
      ((continuousOn_iff_continuous_domRestrict.2 he.continuous).mono hAO))).isClosed hAN
  have hsupp : tsupport χ ⊆ e₂ '' V := (closure_minimal (fun y hy => by
    by_contra h
    exact hy (hχ0 y h)) hN.isClosed).trans hNV
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => χ y * ρ y := fun y => by
    by_cases hy : y ∈ e₂ '' V
    · exact (χ.contMDiff y).mul (hρ.contMDiffAt (hVo.mem_nhds hy))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hsupp h)] with y hy
      simp [hy]
  have hρe : ∀ x ∈ O, ρ (e₂ x) = x.2 := fun x hx => congrArg Prod.snd (hleft x hx)
  -- the homotopy, one motion after the other
  let p₁ : ℝ → unitInterval := fun s => projIcc 0 1 zero_le_one (2 * s)
  let p₂ : ℝ → unitInterval := fun s => projIcc 0 1 zero_le_one (2 * s - 1)
  let G : ℝ × ℂ → M := fun q => (F₂ (p₂ q.1, (F₁ (p₁ q.1, e (q.2, 0))).2)).2
  refine ⟨a, U, G, fun y => χ y * ρ y, hU, hAU, ha, fun z hz z' hz' h => ?_, fun z hz => ?_, hF,
    fun z hz => ?_, fun z hz => ?_, ?_, fun z => ?_, fun z => ?_, fun s z hz => ?_,
    fun s z hz => ?_, T₁.trans T₂, ?_, fun z => rfl⟩
  · exact congrArg Prod.fst
      (he₂ (hAO (mk_mem_prod hz rfl)) (hAO (mk_mem_prod hz' rfl)) h)
  · have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e₂ (z, 0) := (hAU hz).2
    rw [show a = e₂ ∘ fun z => (z, (0 : ℝ)) from rfl,
      mfderiv_comp z (hd.mdifferentiableAt (by simp)) ((hι z).mdifferentiableAt (by simp))]
    refine (hd.mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0 : ℝ)).fderiv]
    exact fun u v h => congrArg Prod.fst h
  · simp [a, hρe _ hz.1]
  · have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e₂ (z, 0) := (hAU hz).2
    intro h0
    have hnear : (fun y => χ y * ρ y) ∘ e₂ =ᶠ[𝓝 (z, 0)] Prod.snd := by
      filter_upwards [hd.contMDiffAt.continuousAt.eventually
          (eventually_nhdsSet_iff_forall.1 hχ1 _ (mem_image_of_mem _ (mk_mem_prod hz rfl))),
        O.isOpen.mem_nhds (hAO (mk_mem_prod hz rfl))] with x hx hxO
      simp [hx, hρe x hxO]
    have h1 := mfderiv_comp (z, (0 : ℝ)) (hF.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))
    rw [hnear.mfderiv_eq, show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => χ y * ρ y) (e₂ (z, 0)) = 0
      from h0, mfderiv_eq_fderiv, fderiv_snd] at h1
    exact one_ne_zero (α := ℝ) (DFunLike.congr_fun h1 ((0, 1) : ℂ × ℝ))
  · have hec : ContinuousOn (fun q : ℝ × ℂ => e (q.2, 0)) (univ ×ˢ sweepAnnulus) :=
      (continuousOn_iff_continuous_domRestrict.2 he.continuous).comp (by fun_prop)
        fun q hq => hAO ⟨hq.2, rfl⟩
    have hp : Continuous p₁ ∧ Continuous p₂ :=
      ⟨continuous_projIcc.comp (by fun_prop), continuous_projIcc.comp (by fun_prop)⟩
    exact (continuous_snd.comp F₂.continuous).comp_continuousOn
      ((hp.2.comp continuous_fst).continuousOn.prodMk
        ((continuous_snd.comp F₁.continuous).comp_continuousOn
          ((hp.1.comp continuous_fst).continuousOn.prodMk hec)))
  · simp [G, p₁, p₂, projIcc_of_le_left, hF₁0, hF₂0]
  · simp [G, p₁, p₂, projIcc_of_right_le, a, e₂, show (1 : ℝ) ≤ 2 by norm_num,
      show (1 : ℝ) ≤ 2 - 1 by norm_num, hF₁1, hF₂1]
  · exact hkeepW₂ _ _ (hkeepW₁ _ _ (heW z hz))
  · have hmid := hkeep₁ (p₁ s) _ (heL z hz)
    rcases le_total (2 * s) 1 with h | h
    · rw [show G (s, z) = (F₂ (p₂ s, (F₁ (p₁ s, e (z, 0))).2)).2 from rfl,
        show p₂ s = 0 from projIcc_of_le_left _ (by linarith), hF₂0]
      exact hmid
    · have e1 : p₁ s = 1 := projIcc_of_right_le _ h
      have e2 : (F₁ (p₁ s, e (z, 0))).2 = T₁ (e (z, 0)) := by rw [e1, hF₁1]
      have hfix : F₂ (p₂ s, T₁ (e (z, 0))) = (p₂ s, T₁ (e (z, 0))) :=
        hF₂A _ _ (.inr ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩)
      rw [show G (s, z) = (F₂ (p₂ s, (F₁ (p₁ s, e (z, 0))).2)).2 from rfl, e2, hfix]
      rw [← e2]
      exact hmid
  · exact (hT₁.mono fun x hx => .inl fun h => hx (hLW h)).trans (hT₂.mono fun x hx => .inl hx)

/-- **The crossing position.** A thickened annulus off a closed set, with rims in an open set, is
carried by an isotopy fixing the closed set, the rims staying in the open set, to an annulus in
position for the sweep over an interval of regular values of a height. -/
theorem exists_crossing_position {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {e : ℂ × ℝ → M} {O : TopologicalSpace.Opens (ℂ × ℝ)} (he : IsOpenEmbedding fun x : O => e x)
    (hAO : sweepAnnulus ×ˢ {(0 : ℝ)} ⊆ (O : Set (ℂ × ℝ))) {K : Set M} (hK : IsClosed K)
    (heK : ∀ z ∈ sweepAnnulus, e (z, 0) ∉ K) {L : Set M} (hL : IsOpen L) {t₀ t₁ : ℝ}
    (h01 : t₀ ≤ t₁)
    (hrims : ∀ z ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2, e (z, 0) ∈ L)
    (hreg : ∀ x, h x ∈ Icc t₀ t₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ (a : ℂ → M) (U : Set ℂ) (G : ℝ × ℂ → M), IsOpen U ∧ sweepAnnulus ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a U ∧ InjOn a sweepAnnulus ∧
      t₀ ∈ annulusRegular (h ∘ a) ∧ t₁ ∈ annulusRegular (h ∘ a) ∧
      (∀ s ∈ Icc t₀ t₁, ∃ F : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F ∧
        (∀ x ∈ a '' sweepAnnulus, F x = 0) ∧ ∀ x ∈ a '' sweepAnnulus, h x = s → ∀ c : ℝ, c ≤ 0 →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ c • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x) ∧
      ContinuousOn G (univ ×ˢ sweepAnnulus) ∧ (∀ z, G (0, z) = e (z, 0)) ∧
      (∀ z, G (1, z) = a z) ∧ (∀ s, ∀ z ∈ sweepAnnulus, G (s, z) ∉ K) ∧
      (∀ s, ∀ z ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2, G (s, z) ∈ L) ∧
      ∃ k : M ≃ₜ M, Canon.IsIsotopicToIdRel K k ∧ ∀ z, k (e (z, 0)) = a z := by
  set R : Set ℂ := sphere 0 1 ∪ sphere 0 2
  have hRA : R ⊆ sweepAnnulus := by
    rintro z (hz | hz) <;> rw [mem_sphere_zero_iff_norm] at hz <;>
      simp [hz]
  obtain ⟨a, U, G₁, F, hU, hAU, ha, hinj, himm, hF, hF0, hFd, hG₁, hG₁0, hG₁1, hG₁W, hG₁L,
      k, hk, hka⟩ := exists_smooth_annulus he hAO hK.isOpen_compl (hL.inter hK.isOpen_compl)
    inter_subset_right heK fun z hz => ⟨hrims z hz, heK z (hRA hz)⟩
  have hac : ContinuousOn a sweepAnnulus := ha.continuousOn.mono hAU
  have hAc : IsCompact sweepAnnulus := (isCompact_closedBall 0 2).diff isOpen_ball
  obtain ⟨T, hT, hT0, hTK, hTC, hr₀, hr₁, hcross⟩ := exists_isotopy_crossing hh hU hAU ha hinj himm hF
    hF0 hFd h01 hreg (ι := Bool)
    (C := fun b => cond b (a '' sweepAnnulus) (a '' R))
    (O := fun b => cond b Kᶜ L)
    (Bool.forall_bool.2 ⟨((isCompact_sphere 0 1).union (isCompact_sphere 0 2)).image_of_continuousOn
      (hac.mono hRA), hAc.image_of_continuousOn hac⟩)
    (Bool.forall_bool.2 ⟨hL, hK.isOpen_compl⟩)
    (Bool.forall_bool.2 ⟨image_subset_iff.2 fun z hz => (hG₁1 z ▸ hG₁L 1 z hz).1,
      image_subset_iff.2 fun z hz => by simpa [hG₁1] using hG₁W 1 z hz⟩)
    hK.isOpen_compl fun z hz => by simpa [hG₁1] using hG₁W 1 z hz
  let p : ℝ → ℝ := fun s => projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1)
  let q : ℝ → ℝ := fun s => projIcc (0 : ℝ) 1 zero_le_one (2 * s)
  refine ⟨T 1 ∘ a, U, fun x => T (p x.1) (G₁ (q x.1, x.2)), hU, hAU,
    (T 1).contMDiff.comp_contMDiffOn ha, fun z hz z' hz' e => hinj hz hz' ((T 1).injective e),
    hr₀, hr₁, hcross, ?_, fun z => ?_, fun z => ?_, fun s z hz => ?_, fun s z hz => ?_,
    k.trans (T 1).toHomeomorph, (hk.mono (compl_compl K).ge).trans ?_, fun z => congrArg (T 1) (hka z)⟩
  · have hp : Continuous p := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
    have hq : Continuous q := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
    exact hT.continuous.comp_continuousOn ((hp.comp continuous_fst).continuousOn.prodMk
      (hG₁.comp ((hq.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun x hx => ⟨mem_univ _, hx.2⟩))
  · simp [p, q, projIcc_of_le_left, hT0, hG₁0]
  · simp [p, q, projIcc_of_right_le, show (1 : ℝ) ≤ 2 by norm_num,
      show (1 : ℝ) ≤ 2 - 1 by norm_num, hG₁1]
  · rcases le_total (2 * s) 1 with h' | h'
    · simp only [p, projIcc_of_le_left zero_le_one (show 2 * s - 1 ≤ 0 by linarith), hT0]
      exact hG₁W _ z hz
    · simp only [q, projIcc_of_right_le zero_le_one h', hG₁1]
      exact hTC _ (Subtype.prop _) true (mem_image_of_mem _ hz)
  · rcases le_total (2 * s) 1 with h' | h'
    · simp only [p, projIcc_of_le_left zero_le_one (show 2 * s - 1 ≤ 0 by linarith), hT0]
      exact (hG₁L _ z hz).1
    · simp only [q, projIcc_of_right_le zero_le_one h', hG₁1]
      exact hTC _ (Subtype.prop _) false (mem_image_of_mem _ hz)
  · refine Canon.IsIsotopicToIdRel.of_bijective (fun s x => T s x)
      (hT.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (fun s => (T s).bijective) (fun x => ?_) (fun x => rfl)
      fun s x hx => hTK _ x (not_not.2 hx)
    show T 0 x = x
    rw [hT0]
    rfl

end Manifold3.SeifertIsotopy
