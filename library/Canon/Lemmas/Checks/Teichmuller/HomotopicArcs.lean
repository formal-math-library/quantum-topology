/-
Homotopic ideal arcs are isotopic.
-/
import Canon.Lemmas.Checks.Teichmuller.MaximalArcFamily
import Canon.Lemmas.Surface.HalfSpaceModel

/-!
# Homotopy classes of ideal arcs

An ideal arc is often taken to be a homotopy class of paths between punctures, where the ends stay
in the punctures and the rest of the path off them.  Two simple essential arcs are homotopic in this
sense exactly when they are isotopic: the lifts of homotopic arcs to the universal cover run into
the same two cusps.

## Main results

* `FareySet.IdealTriangulation.exists_isLiftedArc_homotopy`: homotopies keep the cusps of a lift.
* `Checks.isotopyClass_mk_eq_iff_homotopic`: homotopic ideal arcs are the isotopic ones.
-/

open Filter Topology Set
open scoped Manifold unitInterval

namespace FareySet.IdealTriangulation

variable {K : Type*} [TopologicalSpace K] {P : Set K} {E : Type*} [TopologicalSpace E]
  {G C ι : Type*} [T2Space K] [Group G] [CircularOrder C] [MulAction G C]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : K // x ∉ P}} {cusp : C → Filter E}
  {u : Ioo (0 : ℝ) 1 → E} {a b : C}

/-- The end at `x` of a lifted homotopy of arcs runs into one cusp. -/
theorem tendsto_cusp_of_homotopy (T : IdealTriangulation G p cusp ι) (H : C(I × I, K)) {e : I}
    {l : Filter (Ioo (0 : ℝ) 1)} [l.NeBot] (hb : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t)
    (hl : Tendsto toUnitInterval l (𝓝 e)) {m : K} (hm : m ∈ P) (he : ∀ s, H (s, e) = m)
    {U : I × Ioo (0 : ℝ) 1 → E} (hU : Continuous U)
    (hpU : ∀ q, (p (U q)).1 = H (q.1, toUnitInterval q.2)) {c : C} {s₀ : I}
    (hc : Tendsto (fun t => U (s₀, t)) l (cusp c)) (s : I) :
    Tendsto (fun t => U (s, t)) l (cusp c) := by
  have hb' : ∀ S ∈ comap (Prod.snd : I × Ioo (0 : ℝ) 1 → _) l,
      ∃ t ∈ comap (Prod.snd : I × Ioo (0 : ℝ) 1 → _) l, t ⊆ S ∧ IsPreconnected t := by
    intro S hS
    obtain ⟨V, hV, hVS⟩ := mem_comap.1 hS
    obtain ⟨t, ht, htV, htc⟩ := hb V hV
    refine ⟨univ ×ˢ t, mem_comap.2 ⟨t, ht, fun q hq => ⟨trivial, hq⟩⟩,
      fun q hq => hVS (htV hq.2), isPreconnected_univ.prod htc⟩
  have hslice : ∀ s : I, Tendsto (fun t => (s, t)) l (comap (Prod.snd : I × Ioo (0 : ℝ) 1 → _) l) :=
    fun s => tendsto_comap_iff.2 tendsto_id
  have : (comap (Prod.snd : I × Ioo (0 : ℝ) 1 → _) l).NeBot := (hslice 0).neBot
  have hco : Tendsto (fun q => p (U q)) (comap Prod.snd l) (cocompact {x : K // x ∉ P}) := by
    refine tendsto_cocompact_of_tendsto hm ?_
    simp only [hpU]
    intro N hN
    obtain ⟨V, hVN, hV, hmV⟩ := mem_nhds_iff.1 hN
    obtain ⟨A, B, hA, hB, hAu, heB, hAB⟩ := generalized_tube_lemma (isCompact_univ (X := I))
      (isCompact_singleton (x := e)) (hV.preimage H.continuous) (by
        rintro ⟨s, t⟩ ⟨-, rfl⟩
        exact mem_preimage.2 ((he s).symm ▸ hmV))
    refine mem_comap.2 ⟨_, hl (hB.mem_nhds (heB rfl)), fun q hq => hVN ?_⟩
    exact hAB ⟨hAu trivial, hq⟩
  obtain ⟨d, hd, -⟩ := T.existsUnique_tendsto_cusp hb' hU hco
  rw [T.eq_of_tendsto_cusp hc (hd.comp (hslice s₀))]
  exact hd.comp (hslice s)

/-- **A homotopy of arcs between marked points keeps the cusps of a lifted arc.** -/
theorem exists_isLiftedArc_homotopy (T : IdealTriangulation G p cusp ι) (hP : P.Finite)
    (H : C(I × I, K)) (h0 : ∀ s, H (s, 0) ∈ P) (h1 : ∀ s, H (s, 1) ∈ P)
    (hint : ∀ s t, t ≠ 0 → t ≠ 1 → H (s, t) ∉ P)
    (hu : IsLiftedArc p cusp (fun t => H (0, t)) u a b) :
    ∃ u', IsLiftedArc p cusp (fun t => H (1, t)) u' a b := by
  have hconst : ∀ e : I, (∀ s, H (s, e) ∈ P) → ∀ s, H (s, e) = H (0, e) := fun e he s =>
    isPreconnected_univ.constant_of_mapsTo (f := fun s => H (s, e)) (T := P)
      hP.isDiscrete (by fun_prop) (fun s _ => he s) trivial trivial
  let F : C(I × Ioo (0 : ℝ) 1, {x : K // x ∉ P}) :=
    ⟨fun q => ⟨H (q.1, toUnitInterval q.2), hint _ _ (toUnitInterval_ne_zero _)
      (toUnitInterval_ne_one _)⟩, by
        refine Continuous.subtype_mk (H.continuous.comp ?_) _
        exact continuous_fst.prodMk (continuous_toUnitInterval.comp continuous_snd)⟩
  have hF0 : ∀ t, F (0, t) = p ((⟨u, hu.continuous⟩ : C(Ioo (0 : ℝ) 1, E)) t) := fun t =>
    Subtype.ext (hu.proj_eq t).symm
  have cov := T.isQuotientCoveringMap.isCoveringMap
  let U := cov.liftHomotopy F ⟨u, hu.continuous⟩ hF0
  have hpU : ∀ q, (p (U q)).1 = H (q.1, toUnitInterval q.2) := fun q =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts F ⟨u, hu.continuous⟩ hF0) q)
  have hU0 : (fun t => U (0, t)) = u :=
    funext fun t => cov.liftHomotopy_zero F ⟨u, hu.continuous⟩ hF0 t
  have := neBot_comap_zero
  have := neBot_comap_one
  exact ⟨fun t => U (1, t), by fun_prop, fun t => hpU (1, t),
    T.tendsto_cusp_of_homotopy H (fun _ => exists_isPreconnected_comap_zero)
      tendsto_toUnitInterval_zero (h0 0) (hconst 0 h0) U.continuous hpU (s₀ := 0)
      (hU0.symm ▸ hu.tendsto_zero) 1,
    T.tendsto_cusp_of_homotopy H (fun _ => exists_isPreconnected_comap_one)
      tendsto_toUnitInterval_one (h1 0) (hconst 1 h1) U.continuous hpU (s₀ := 0)
      (hU0.symm ▸ hu.tendsto_one) 1⟩

end FareySet.IdealTriangulation

namespace Checks

open Surface Teichmuller FareySet

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **Ideal arcs are isotopic exactly when they are homotopic**, as paths `t ↦ H (s, t)` in the
closed surface whose ends are punctures and which meet no puncture in between. -/
theorem isotopyClass_mk_eq_iff_homotopic (hS : IsPuncturedSurface ι g n) (hn : 0 < n)
    (hχ : 2 < 2 * g + n) {A B : Set S} (hA : IsIdealArc ι A) (hB : IsIdealArc ι B) :
    IsotopyClass.mk A = IsotopyClass.mk B ↔ ∃ H : C(I × I, Sbar),
      (∀ s t, H (s, t) ∈ range ι ↔ t ∈ Ioo 0 1) ∧
        InjOn (fun t => H (0, t)) (Ioo 0 1) ∧ (fun t => H (0, t)) '' Ioo 0 1 = ι '' A ∧
        InjOn (fun t => H (1, t)) (Ioo 0 1) ∧ (fun t => H (1, t)) '' Ioo 0 1 = ι '' B := by
  obtain ⟨hc⟩ := hS.1.nonempty_chartedSpace
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  have : LocallyConnectedSpace Sbar :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Sbar
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := IsotopyClass.isotopicArcs_of_mk_eq h
    obtain ⟨K, hK, K0, hfix, K1⟩ := Published2.ArcGraph.exists_isotopy_extension
      hS.2.1.isEmbedding hS.2.2.1 hk
    obtain ⟨P, Q, γ, hP, hQ, hinj, himg, -⟩ :=
      (isIdealArc_iff_exists_path hS.2.1.isEmbedding A).1 hA
    have hKr : ∀ s x, K s x ∈ range ι ↔ x ∈ range ι := fun s x => not_iff_not.1
      ⟨fun h => (K s).injective (hfix s _ h) ▸ h, fun h => (hfix s x h).symm ▸ h⟩
    have hγ : ∀ t, γ t ∈ range ι ↔ t ∈ Ioo 0 1 := fun t => by
      refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
      · exact unitInterval.pos_iff_ne_zero.2 fun h0 => hP (by rwa [h0, γ.source] at h)
      · exact unitInterval.lt_one_iff_ne_one.2 fun h1 => hQ (by rwa [h1, γ.target] at h)
      · exact image_subset_range ι A (himg ▸ mem_image_of_mem γ h)
    refine ⟨⟨fun q => K q.1 (γ q.2), hK.comp (continuous_fst.prodMk (γ.continuous.comp
      continuous_snd))⟩, fun s t => (hKr s _).trans (hγ t), ?_, ?_, ?_, ?_⟩
    · simpa [K0] using hinj
    · simpa [K0] using himg
    · exact fun s hs t ht h => hinj hs ht ((K 1).injective h)
    · calc (fun t => K 1 (γ t)) '' Ioo 0 1 = K 1 '' (γ '' Ioo 0 1) := image_comp _ _ _
        _ = ι '' (k '' A) := by
          rw [himg, image_image, image_image]
          exact image_congr fun x _ => K1 x
  · rintro ⟨H, hH, hi0, h0, hi1, h1⟩
    have := hS.1.boundarylessManifold (𝓡∂ 2)
    set M : Finset Sbar := hS.2.2.1.toFinset
    have hset : range ι = {x : Sbar | x ∉ (↑M : Set Sbar)} := Set.ext fun x => by
      rw [Set.mem_ofPred_eq, Set.Finite.coe_toFinset, Set.notMem_compl_iff]
    let e : S ≃ₜ {x : Sbar // x ∉ (↑M : Set Sbar)} :=
      hS.2.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hset)
    have hM : n = M.card := by rw [← hS.2.2.2, Set.ncard_eq_toFinset_card _ hS.2.2.1]
    have hS' : IsOfType {x : Sbar // x ∉ (↑M : Set Sbar)} g 0 M.card :=
      hM ▸ hS.isOfType.of_homeomorph e
    obtain ⟨ε, T₀, -⟩ := hS.isOfType.exists_idealTriangulation_glued hn hχ
    have : ConnectedSpace {x : Sbar // x ∉ (↑M : Set Sbar)} := hS'.connectedSpace
    obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, -⟩ :=
      FareySet.IdealTriangulation.exists_lift_of_surface (T₀.congr e)
    have hmem : ∀ x, x ∈ M ↔ x ∉ range ι := fun x => by
      rw [hset]
      exact not_not.symm
    have hends : ∀ s t, t ∉ Ioo 0 1 → H (s, t) ∈ M := fun s t ht => (hmem _).2 fun h =>
      ht ((hH s t).1 h)
    have hin : ∀ s t : I, t ≠ 0 → t ≠ 1 → H (s, t) ∉ M := fun s t h0 h1 h => (hmem _).1 h
      ((hH s t).2 ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩)
    -- the closed arcs with the cusps of their lifts
    have key : ∀ {s : I} {D : Set S}, IsIdealArc ι D → InjOn (fun t => H (s, t)) (Ioo 0 1) →
        (fun t => H (s, t)) '' Ioo 0 1 = ι '' D → ∀ {u a b},
        IsLiftedArc p cusp (fun t => H (s, t)) u a b →
        ∃ hX : MarkedSurface.IsSimpleArcCurve (𝓡∂ 2) M (closure (Subtype.val '' (e '' D))),
          IsClosed (e '' D) ∧ ∃ hi hs, MarkedSurface.arcOrbit T (.mk _ hX) = .mk s(a, b) hi hs := by
      intro s D hD hinj himg u a b hu
      obtain ⟨hX, hXD⟩ :
          MarkedSurface.IsSimpleArcCurve (𝓡∂ 2) M (closure (Subtype.val '' (e '' D))) ∧
            Subtype.val ⁻¹' closure (Subtype.val '' (e '' D)) = e '' D :=
        Published2.ArcGraph.isSimpleArcCurve_closure _ (ArcFamily.isIdealArc_image e hD)
      let δ : Path (H (s, 0)) (H (s, 1)) := ⟨⟨fun t => H (s, t), by fun_prop⟩, rfl, rfl⟩
      have hr : range (fun t => H (s, t)) = closure (Subtype.val '' (e '' D)) := by
        refine (range_eq_closure_image δ).trans ?_
        rw [image_image]
        exact congrArg closure himg
      have hpair : MarkedSurface.HasCuspPair p cusp (closure (Subtype.val '' (e '' D)))
          s(a, b) := by
        refine ⟨fun t => H (s, t), by fun_prop, hr, hends s 0 (by simp), hends s 1 (by simp),
          fun x y hxy => ?_, fun t h0 h1 => ⟨hin s t h0 h1, ?_⟩, u, a, b, hu, rfl⟩
        swap
        · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
          exact notMem_empty _
        have hxy' : x ∈ Ioo 0 1 ↔ y ∈ Ioo 0 1 := by
          rw [← hH s x, ← hH s y, show H (s, x) = H (s, y) from hxy]
        by_cases hx : x ∈ Ioo 0 1
        · exact .inl (hinj hx (hxy'.1 hx) hxy)
        · have hend : ∀ t : I, t ∉ Ioo 0 1 → t = 0 ∨ t = 1 := fun t ht => by
            by_contra! h
            exact ht ⟨unitInterval.pos_iff_ne_zero.2 h.1, unitInterval.lt_one_iff_ne_one.2 h.2⟩
          rcases hend x hx with rfl | rfl <;>
            rcases hend y (fun h => hx (hxy'.2 h)) with rfl | rfl <;> simp
      obtain ⟨hi, hs, h⟩ := MarkedSurface.arcOrbit_eq_mk T (a := .mk _ hX) ⟨hX, rfl⟩ hpair
      exact ⟨hX, hXD ▸ isClosed_closure.preimage continuous_subtype_val, hi, hs, h⟩
    let t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := T.isQuotientCoveringMap.surjective ⟨H (0, toUnitInterval t₀),
      hin _ _ (toUnitInterval_ne_zero t₀) (toUnitInterval_ne_one t₀)⟩
    obtain ⟨u, a, b, -, hu⟩ := T.exists_isLiftedArc (γ := fun t => H (0, t)) (by fun_prop)
      (hends 0 0 (by simp)) (hends 0 1 (by simp)) (hin 0) t₀ z (congrArg Subtype.val hz)
    obtain ⟨u', hu'⟩ := T.exists_isLiftedArc_homotopy M.finite_toSet H
      (fun s => hends s 0 (by simp)) (fun s => hends s 1 (by simp)) hin hu
    obtain ⟨hX, hXc, hi, hs, hXo⟩ := key hA hi0 h0 hu
    obtain ⟨hY, hYc, _, _, hYo⟩ := key hB hi1 h1 hu'
    obtain ⟨h, hh, him⟩ := (MarkedSurface.ambientIsotopic_closure_iff hXc hYc).1
      (MarkedSurface.Arc.mk_eq_mk_iff.1
        (MarkedSurface.arcOrbit_injective T (hXo.trans hYo.symm)))
    refine Quot.sound ⟨(e.trans h).trans e.symm, hh.conj e, ?_⟩
    calc (fun x => e.symm (h (e x))) '' A = e.symm '' (h '' (e '' A)) := by simp only [image_image]
      _ = B := him.symm ▸ e.toEquiv.symm_image_image B

end Checks
