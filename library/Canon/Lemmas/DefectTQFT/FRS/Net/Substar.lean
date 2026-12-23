/-
Concentric circles and parts of a star.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Generic

/-!
# Stars and their parts

* `DefectTQFT.Net.IsStar.cutsCleanly_shrink`: a star crosses every smaller concentric circle
  cleanly.
* `DefectTQFT.Net.IsStar.hasStar_of_mem_openPart`: it is a star at each of its inner points.
* `DefectTQFT.Net.HasStar.of_subset`: a closed part of a star that is near each other point all of
  it or none of it is a star.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X]

omit [T2Space X] in
/-- At a point on one of its rays a star crosses the concentric circle cleanly. -/
theorem IsStar.exists_crossing {n : ℕ} {G : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ}
    (h : IsStar G D θ) {p : X} (hp : p ∈ G ∩ D.openPart) (hne : D.coord p ≠ D.centre) :
    ∃ (F : Disc X) (η : Fin 2 → ℝ → ℝ), F.chart = D.chart ∧ F.centrePt = p ∧ IsStar G F η ∧
      0 < ⟪dir (η 0 0), D.coord p - D.centre⟫ ∧ ⟪dir (η 1 0), D.coord p - D.centre⟫ < 0 := by
  have hpc := D.openPart_subset_carrier hp.2
  obtain ⟨j, ρ, hρ, heq⟩ := mem_iUnion.1
    ((mem_insert_iff.1 ((h.mem_iff hpc).1 hp.1)).resolve_left hne)
  have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun h0 => hne (by rw [← heq, ← h0]; exact polar_zero _ _)
  have hρR : ρ < D.radius := by
    have h1 := mem_ball.1 hp.2.2
    rwa [← heq, dist_polar, abs_of_pos hρ0] at h1
  have hdom : ρ ∈ rayDomain D D θ j := by
    refine ⟨⟨hρ0, hρR⟩, ?_, ?_⟩ <;> simp only [mem_preimage, heq]
    · exact D.coord.map_source (by rw [D.coord_source]; exact hp.2.1)
    · rw [D.coord.left_inv (by rw [D.coord_source]; exact hp.2.1)]
      exact hp.2.1
  refine exists_crossing_of_ray (D := D) h hdom hp.2 heq.symm ?_
  have hev : (fun t => ‖readRay D D θ j t - D.centre‖ ^ 2) =ᶠ[𝓝 ρ] fun t => t ^ 2 := by
    filter_upwards [(isOpen_rayDomain D h j).1.mem_nhds hdom] with t ht
    show ‖D.coord (D.coord.symm (polar D.centre t (θ j t))) - D.centre‖ ^ 2 = t ^ 2
    rw [D.coord.right_inv ht.2.1, ← dist_eq_norm, dist_polar, sq_abs]
  rw [hev.deriv_eq]
  simp [hρ0.ne']

/-- **A star crosses every smaller concentric circle cleanly.** -/
theorem IsStar.cutsCleanly_shrink {n : ℕ} {M G : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ}
    (h : IsStar G D θ) (hG : IsClosed G) (hM : M ∩ D.carrier ⊆ {D.centrePt}) {r : ℝ} (hr : 0 < r)
    (hlt : r < D.radius) : CutsCleanly M G (D.shrink r hr hlt.le) := by
  have hd : ∀ {p}, p ∈ (D.shrink r hr hlt.le).rim → p ∈ D.openPart ∧ D.coord p ≠ D.centre :=
    fun {p} hp => by
      have h1 : dist (D.coord p) D.centre = r := mem_sphere.1 hp.2
      refine ⟨⟨hp.1, show dist (D.coord p) D.centre < D.radius by rw [h1]; exact hlt⟩,
        fun he => ?_⟩
      rw [he, dist_self] at h1
      exact hr.ne h1
  refine CutsCleanly.of_crossing hG (fun p hp hpM => ?_) fun p hp =>
    h.exists_crossing ⟨hp.1, (hd hp.2).1⟩ (hd hp.2).2
  have hpc : p = D.centrePt := hM ⟨hpM, D.openPart_subset_carrier (hd hp.2).1⟩
  exact (hd hp.2).2 (hpc ▸ D.coord_centrePt)

omit [T2Space X] in
/-- A star is a star at each of its points in the open disc. -/
theorem IsStar.hasStar_of_mem_openPart {n : ℕ} {G : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ}
    (h : IsStar G D θ) {p : X} (hp : p ∈ G ∩ D.openPart) : HasStar G p := by
  by_cases hne : D.coord p = D.centre
  · refine ⟨D, n, θ, ?_, h⟩
    exact D.coord.injOn (by rw [D.coord_source]; exact D.centrePt_mem_source)
      (by rw [D.coord_source]; exact hp.2.1) (D.coord_centrePt.trans hne.symm)
  · obtain ⟨F, η, -, hF, hs, -, -⟩ := h.exists_crossing hp hne
    exact ⟨F, 2, η, hF, hs⟩

omit [T2Space X] in
/-- **A part of a star.** A closed part of a star through its point, not isolated there, and near
each other point either all of the star or none of it, is a star. -/
theorem HasStar.of_subset {G G' : Set X} {p : X} (h : HasStar G p) (hsub : G' ⊆ G)
    (hc : IsClosed G') (hp : p ∈ G') (hne : ∃ᶠ y in 𝓝[≠] p, y ∈ G')
    (hopen : ∀ᶠ y in 𝓝[≠] p, y ∈ G' → G' ∈ 𝓝[G] y) : HasStar G' p := by
  classical
  obtain ⟨E, n, θ, rfl, hs⟩ := h
  obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hopen
  obtain ⟨r, hr, hrE, hrsub⟩ := E.exists_shrink_subset hU
  set E' := E.shrink r hr hrE
  have hs' : IsStar G E' θ := hs.shrink hr hrE
  set s : Fin n → Set X := fun j =>
    (fun ρ => E.coord.symm (polar E.centre ρ (θ j ρ))) '' Ioc 0 r
  have hray : ∀ j, ∀ ρ ∈ Icc 0 r, polar E.centre ρ (θ j ρ) ∈ closedBall E.centre r ∩ upper := by
    intro j ρ hρ
    have hm : polar E.centre ρ (θ j ρ) ∈ rays E.centre θ r :=
      mem_insert_of_mem _ (mem_iUnion.2 ⟨j, ρ, hρ, rfl⟩)
    exact ⟨rays_subset_closedBall _ _ hr.le hm, hs'.rays_subset_upper hm⟩
  have hsG : ∀ j, s j ⊆ G ∩ E'.carrier ∩ {E.centrePt}ᶜ := by
    rintro j _ ⟨ρ, hρ, rfl⟩
    obtain ⟨hb, hu⟩ := hray j ρ (Ioc_subset_Icc_self hρ)
    have ht := E'.mem_target hb hu
    have hm : E.coord.symm (polar E.centre ρ (θ j ρ)) ∈ G ∩ E'.carrier := by
      rw [hs'.inter_carrier_eq]
      exact mem_image_of_mem _ (mem_insert_of_mem _
        (mem_iUnion.2 ⟨j, ρ, Ioc_subset_Icc_self hρ, rfl⟩))
    refine ⟨hm, fun he => ?_⟩
    have h1 := congrArg E.coord (he : _ = E.centrePt)
    rw [E.coord.right_inv ht, E.coord_centrePt] at h1
    have h2 := dist_polar E.centre ρ (θ j ρ)
    rw [h1, dist_self, abs_of_pos hρ.1] at h2
    exact hρ.1.ne h2
  have hsc : ∀ j, IsPreconnected (s j) := fun j => by
    refine isPreconnected_Ioc.image _ (E'.continuousOn_coord_symm.comp
      (continuous_polar _ continuous_id (hs.continuous j)).continuousOn fun ρ hρ => ?_)
    exact hray j ρ (Ioc_subset_Icc_self hρ)
  have hrel : ∀ y ∈ G' ∩ E'.carrier ∩ {E.centrePt}ᶜ, G' ∈ 𝓝[G] y := fun y hy =>
    hUsub ⟨hrsub r hr hrE le_rfl hy.1.2, hy.2⟩ hy.1.1
  -- a ray is in the part or does not meet it
  have hall : ∀ j, (s j ∩ G').Nonempty → s j ⊆ G' := by
    intro j hj
    set O := {y | G' ∈ 𝓝[G] y} with hO
    have hOU : ∀ y ∈ O, ∃ V, IsOpen V ∧ y ∈ V ∧ V ∩ G ⊆ G' := fun y hy =>
      let ⟨V, hVo, hVy, hV⟩ := mem_nhdsWithin.1 hy
      ⟨V, hVo, hVy, hV⟩
    choose! V hVo hVy hV using hOU
    intro y hy
    by_contra hyG
    obtain ⟨z, hzs, hz1, hz2⟩ := hsc j (⋃ y ∈ O, V y) G'ᶜ (isOpen_biUnion hVo) hc.isOpen_compl
      (fun w hw => by
        by_cases hw' : w ∈ G'
        · have hwO := hrel w ⟨⟨hw', (hsG j hw).1.2⟩, (hsG j hw).2⟩
          exact Or.inl (mem_biUnion hwO (hVy w hwO))
        · exact Or.inr hw')
      (let ⟨w, hw, hw'⟩ := hj
       have hwO := hrel w ⟨⟨hw', (hsG j hw).1.2⟩, (hsG j hw).2⟩
       ⟨w, hw, mem_biUnion hwO (hVy w hwO)⟩)
      ⟨y, hy, hyG⟩
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz1
    exact hz2 (hV w hw ⟨hzw, (hsG j hzs).1.1⟩)
  have hcases : ∀ y ∈ G ∩ E'.carrier, y = E.centrePt ∨ ∃ j, y ∈ s j := by
    intro y hy
    have hyl : E.coord.symm (E.coord y) = y :=
      E.coord.left_inv (by rw [E.coord_source]; exact hy.2.1)
    rcases mem_insert_iff.1 ((hs'.mem_iff hy.2).1 hy.1) with hm | hm
    · exact Or.inl (hyl.symm.trans (congrArg E.coord.symm hm))
    · obtain ⟨j, ρ, hρ, heq⟩ := mem_iUnion.1 hm
      rcases hρ.1.eq_or_lt with h0 | h0
      · exact Or.inl (hyl.symm.trans (congrArg E.coord.symm
          (heq.symm.trans (by simp only [← h0, polar_zero]; rfl))))
      · exact Or.inr ⟨j, ρ, ⟨h0, hρ.2⟩, (congrArg E.coord.symm heq).trans hyl⟩
  set S := Finset.univ.filter fun j => s j ⊆ G'
  obtain ⟨y, hyG, hyE⟩ := (hne.and_eventually ((eventually_mem_set.2
    (mem_nhdsWithin_of_mem_nhds (E'.isOpen_openPart.mem_nhds E'.centrePt_mem_openPart))).and
    eventually_mem_nhdsWithin)).exists
  obtain ⟨j₀, hj₀⟩ := (hcases y ⟨hsub hyG, E'.openPart_subset_carrier hyE.1⟩).resolve_left hyE.2
  have hpos : 0 < S.card := Finset.card_pos.2
    ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hall j₀ ⟨y, hj₀, hyG⟩⟩⟩
  set e := S.equivFin.symm
  refine ⟨E', S.card, fun i => θ (e i), rfl, hpos, fun i => hs.continuous _,
    fun i => hs'.smooth _,
    fun ρ hρ i i' he => e.injective (Subtype.ext (hs'.separated ρ hρ he)), ?_⟩
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨w, ⟨hwG, hw⟩, rfl⟩
    rcases hcases w ⟨hsub hwG, hw⟩ with rfl | ⟨j, hj⟩
    · exact mem_insert_iff.2 (Or.inl E'.coord_centrePt)
    · have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hall j ⟨w, hj, hwG⟩⟩
      obtain ⟨ρ, hρ, rfl⟩ := hj
      refine mem_insert_of_mem _
        (mem_iUnion.2 ⟨S.equivFin ⟨j, hjS⟩, ρ, Ioc_subset_Icc_self hρ, ?_⟩)
      obtain ⟨hb, hu⟩ := hray j ρ (Ioc_subset_Icc_self hρ)
      show polar E.centre ρ _ = E'.coord _
      simp only [e, Equiv.symm_apply_apply]
      exact (E'.coord.right_inv (E'.mem_target hb hu)).symm
  · rcases mem_insert_iff.1 hz with rfl | hz
    · exact ⟨E.centrePt, ⟨hp, E'.openPart_subset_carrier E'.centrePt_mem_openPart⟩,
        E'.coord_centrePt⟩
    · obtain ⟨i, ρ, hρ, rfl⟩ := mem_iUnion.1 hz
      rcases hρ.1.eq_or_lt with h0 | h0
      · refine ⟨E.centrePt, ⟨hp, E'.openPart_subset_carrier E'.centrePt_mem_openPart⟩, ?_⟩
        simp only [← h0, polar_zero]
        exact E'.coord_centrePt
      · have hm : E.coord.symm (polar E.centre ρ (θ (e i) ρ)) ∈ s (e i) :=
          ⟨ρ, ⟨h0, hρ.2⟩, rfl⟩
        obtain ⟨hb, hu⟩ := hray (e i) ρ hρ
        exact ⟨_, ⟨(Finset.mem_filter.1 (e i).2).2 hm, (hsG _ hm).1.2⟩,
          E'.coord.right_inv (E'.mem_target hb hu)⟩

end

end DefectTQFT.Net
