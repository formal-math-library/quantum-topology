/-
The ends of segments run along the rays of stars.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence

/-!
# Tails of segments

At an end in the centre of a star, with no other chosen point in the disc, a segment runs out
along one ray up to the circle, with increasing radius, and every ray is such a tail of the
segment through it.

## Main definitions

* `DefectTQFT.Net.IsTail D θ γ j T`: the tail of an arc along a ray, `T` the time by the radius.

## Main results

* `DefectTQFT.Net.IsStar.exists_tail`, `DefectTQFT.Net.IsStar.exists_tail_of_ray`.
* `DefectTQFT.Net.IsTail.exists_velocity`: along a tail the arc moves outwards.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The same arc run backwards. -/
theorem IsRegularArc.reverse {γ : ℝ → X} (hγ : IsRegularArc γ) :
    IsRegularArc fun s => γ (1 - s) := by
  have hmap : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨hγ.smooth.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmap,
    fun s hs hz => ?_, fun s hs t ht h => ?_, fun s hs t ht h => ?_⟩
  · refine hγ.regular (1 - s) (hmap hs) ?_
    have := (mfderivWithin_comp_apply_one (μ := γ) (ψ := fun s : ℝ => 1 - s) (J := Icc 0 1)
      ((hγ.smooth _ (hmap hs)).mdifferentiableWithinAt (by simp))
      ((hasDerivWithinAt_id s (Icc 0 1)).const_sub 1)
      (mem_of_superset self_mem_nhdsWithin hmap) (uniqueDiffOn_Icc zero_lt_one s hs)).symm.trans hz
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  · linarith [hγ.injOn_Ioc (x₁ := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (x₂ := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ h]
  · linarith [hγ.injOn_Ico (x₁ := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (x₂ := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ h]

/-- Near its start the arc `γ` runs out along the ray `j`: at the radius `ρ` at the time `T ρ`. -/
structure IsTail (D : Disc X) {n : ℕ} (θ : Fin n → ℝ → ℝ) (γ : ℝ → X) (j : Fin n)
    (T : ℝ → ℝ) : Prop where
  continuous : ContinuousOn T (Icc 0 D.radius)
  strictMono : StrictMonoOn T (Icc 0 D.radius)
  start : T 0 = 0
  mapsTo : MapsTo T (Ioc 0 D.radius) (Ioo 0 1)
  apply_eq : ∀ ρ ∈ Icc 0 D.radius, γ (T ρ) = D.rayCurve θ j ρ

namespace IsStar

variable {n : ℕ} {G P : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ} (h : IsStar G D θ)
include h

/-- The ray parameter of a ray. -/
theorem dist_rayCurve {j : Fin n} {ρ : ℝ} (hρ : ρ ∈ Icc 0 D.radius) :
    dist (D.coord (D.rayCurve θ j ρ)) D.centre = ρ := by
  rw [h.coord_rayCurve hρ, dist_polar, abs_of_nonneg hρ.1]

/-- A positive radius is not the centre. -/
theorem rayCurve_ne_centrePt {j : Fin n} {ρ : ℝ} (hρ : ρ ∈ Ioc 0 D.radius) :
    D.rayCurve θ j ρ ≠ D.centrePt := fun e => by
  have := h.dist_rayCurve (j := j) (Ioc_subset_Icc_self hρ)
  rw [e, D.coord_centrePt, dist_self] at this
  exact hρ.1.ne this

/-- Rays meet only at the centre. -/
theorem rayCurve_injective {i j : Fin n} {ρ σ : ℝ} (hρ : ρ ∈ Ioc 0 D.radius)
    (hσ : σ ∈ Icc 0 D.radius) (e : D.rayCurve θ i ρ = D.rayCurve θ j σ) : i = j ∧ ρ = σ := by
  obtain rfl : ρ = σ := by
    rw [← h.dist_rayCurve (j := i) (Ioc_subset_Icc_self hρ), e, h.dist_rayCurve hσ]
  have hv := congrArg D.coord e
  rw [h.coord_rayCurve (Ioc_subset_Icc_self hρ), h.coord_rayCurve hσ] at hv
  exact ⟨h.separated ρ hσ (smul_right_injective Plane hρ.1.ne' (add_left_cancel hv)), rfl⟩

/-- A point of the net in the disc, other than the centre, is on a ray. -/
theorem exists_rayCurve_eq {x : X} (hx : x ∈ G ∩ D.carrier) (hne : x ≠ D.centrePt) :
    ∃ j, ∃ ρ ∈ Ioc 0 D.radius, D.rayCurve θ j ρ = x := by
  rw [h.inter_carrier_eq] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rcases mem_insert_iff.1 hz with rfl | hz
  · exact absurd rfl hne
  obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hz
  refine ⟨j, ρ, ⟨hρ.1.lt_of_ne fun h0 => hne ?_, hρ.2⟩, rfl⟩
  simp [← h0, Disc.centrePt]

variable (hsep : ∀ p ∈ P, p ∈ D.carrier → p = D.centrePt)
include hsep

/-- A ray without the centre avoids the chosen points. -/
theorem rayCurve_image_subset (j : Fin n) :
    D.rayCurve θ j '' Ioc 0 D.radius ⊆ G \ P := by
  rintro _ ⟨ρ, hρ, rfl⟩
  have hm := h.rayCurve_mem (j := j) (Ioc_subset_Icc_self hρ)
  exact ⟨hm.1, fun hp => h.rayCurve_ne_centrePt hρ (hsep _ hp hm.2)⟩

/-- The ray lies in one component. -/
theorem rayCurve_mem_component {j : Fin n} {ρ σ : ℝ} (hρ : ρ ∈ Ioc 0 D.radius)
    (hσ : σ ∈ Ioc 0 D.radius) :
    D.rayCurve θ j σ ∈ connectedComponentIn (G \ P) (D.rayCurve θ j ρ) :=
  (isPreconnected_Ioc.image _ ((h.continuousOn_rayCurve j).mono Ioc_subset_Icc_self))
    |>.subset_connectedComponentIn (mem_image_of_mem _ hρ) (h.rayCurve_image_subset hsep j)
      (mem_image_of_mem _ hσ)

variable [T2Space X] {γ : ℝ → X} {x : X} (hγ : IsRegularArc γ)
  (hrange : γ '' Ioo 0 1 = connectedComponentIn (G \ P) x) (h0 : γ 0 ∈ P) (h1 : γ 1 ∈ P)
include hγ hrange h0 h1

/-- The time of an arc at a point of a ray in its component depends continuously on the radius. -/
theorem exists_time_of_ray {j : Fin n}
    (hj : D.rayCurve θ j D.radius ∈ connectedComponentIn (G \ P) x) :
    ∃ T : ℝ → ℝ, ContinuousOn T (Ioc 0 D.radius) ∧ MapsTo T (Ioc 0 D.radius) (Ioo 0 1) ∧
      InjOn T (Ioc 0 D.radius) ∧ ∀ ρ ∈ Ioc 0 D.radius, γ (T ρ) = D.rayCurve θ j ρ := by
  have hR : D.radius ∈ Ioc 0 D.radius := right_mem_Ioc.2 D.radius_pos
  have hmem : ∀ ρ ∈ Ioc 0 D.radius, ∃ s ∈ Ioo (0 : ℝ) 1, γ s = D.rayCurve θ j ρ := fun ρ hρ => by
    have := h.rayCurve_mem_component hsep (j := j) hR hρ
    rw [← _root_.connectedComponentIn_eq hj, ← hrange] at this
    exact this
  choose! T hT hTe using hmem
  refine ⟨T, fun ρ hρ => ?_, hT, fun ρ hρ σ hσ e => ?_, hTe⟩
  · have hsub : ∀ᶠ σ in 𝓝[Ioc 0 D.radius] ρ, T σ ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact Ioo_subset_Icc_self (hT σ hσ)
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hsub fun s hs hcl => ?_
    obtain ⟨U, hU, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    have hs' : Tendsto (fun σ => γ (T σ)) U (𝓝 (γ s)) :=
      (hγ.smooth.continuousOn s hs).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hUt, (hsub.filter_mono hU)⟩)
    have hρ' : Tendsto (fun σ => γ (T σ)) U (𝓝 (D.rayCurve θ j ρ)) := by
      refine ((((h.continuousOn_rayCurve j).mono Ioc_subset_Icc_self) ρ hρ).tendsto.mono_left
        hU).congr' ?_
      filter_upwards [hU self_mem_nhdsWithin] with σ hσ
      exact (hTe σ hσ).symm
    have he : γ s = γ (T ρ) := (tendsto_nhds_unique hs' hρ').trans (hTe ρ hρ).symm
    have hnP : γ (T ρ) ∉ P := by
      rw [hTe ρ hρ]
      exact (h.rayCurve_image_subset hsep j (mem_image_of_mem _ hρ)).2
    refine hγ.injOn_Ico ⟨hs.1, hs.2.lt_of_ne fun e1 => hnP ?_⟩
      (Ioo_subset_Ico_self (hT ρ hρ)) he
    rwa [← he, e1]
  · exact (h.rayCurve_injective hρ (Ioc_subset_Icc_self hσ)
      (by rw [← hTe ρ hρ, e, hTe σ hσ])).2

/-- **Tails.** At an end in the centre an arc runs out along a ray. -/
theorem exists_tail (hc : γ 0 = D.centrePt) : ∃ j T, IsTail D θ γ j T := by
  have hγc := hγ.smooth.continuousOn
  have hcont : ContinuousWithinAt γ (Icc 0 1) 0 := hγc 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 (hcont.preimage_mem_nhdsWithin
    (D.isOpen_openPart.mem_nhds (by rw [hc]; exact D.centrePt_mem_openPart)))
  set m := min (ε / 2) (1 / 2) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hopen : ∀ s ∈ Icc 0 m, γ s ∈ D.openPart := fun s hs => hεU ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2, min_le_left (ε / 2) (1 / 2 : ℝ)], hs.1, hs.2.trans hm1.le⟩
  have hGP : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ G \ P := fun s hs =>
    connectedComponentIn_subset _ _ (hrange ▸ mem_image_of_mem γ hs)
  have hray : ∀ s ∈ Ioc 0 m, ∃ i, ∃ ρ ∈ Ioc 0 D.radius, D.rayCurve θ i ρ = γ s := fun s hs => by
    refine h.exists_rayCurve_eq ⟨(hGP s ⟨hs.1, hs.2.trans_lt hm1⟩).1,
      D.openPart_subset_carrier (hopen s (Ioc_subset_Icc_self hs))⟩ fun e => ?_
    have := hγ.injOn_Ico ⟨hs.1.le, hs.2.trans_lt hm1⟩ ⟨le_rfl, zero_lt_one⟩ (e.trans hc.symm)
    exact hs.1.ne' this
  obtain ⟨j, ρm, hρm, hjm⟩ := hray m ⟨hm0, le_rfl⟩
  have hmC : D.rayCurve θ j ρm ∈ connectedComponentIn (G \ P) x :=
    hjm ▸ hrange ▸ mem_image_of_mem γ ⟨hm0, hm1⟩
  have hjR : D.rayCurve θ j D.radius ∈ connectedComponentIn (G \ P) x := by
    rw [_root_.connectedComponentIn_eq hmC]
    exact h.rayCurve_mem_component hsep hρm (right_mem_Ioc.2 D.radius_pos)
  obtain ⟨T, hTc, hTm, hTi, hTe⟩ := h.exists_time_of_ray hsep hγ hrange h0 h1 hjR
  have hnear : ∀ s ∈ Ioc 0 m, ∃ ρ ∈ Ioc 0 D.radius, γ s = D.rayCurve θ j ρ ∧ T ρ = s := by
    intro s hs
    obtain ⟨i, ρ, hρ, hi⟩ := hray s hs
    obtain rfl : i = j := by
      by_contra hij
      have hconn : IsPreconnected (γ '' Ioc 0 m) := isPreconnected_Ioc.image _
        (hγc.mono fun t ht => ⟨ht.1.le, ht.2.trans hm1.le⟩)
      set K : Fin n → Set X := fun i => D.rayCurve θ i '' Icc 0 D.radius with hK
      have hKc : ∀ s : Set (Fin n), IsClosed (⋃ i ∈ s, K i) := fun s =>
        (s.toFinite).isClosed_biUnion fun i _ =>
          (isCompact_Icc.image_of_continuousOn (h.continuousOn_rayCurve i)).isClosed
      obtain ⟨y, ⟨u, hu, rfl⟩, hy, hy'⟩ := isPreconnected_closed_iff.1 hconn
        (⋃ i' ∈ ({i} : Set (Fin n)), K i') (⋃ i' ∈ ({i}ᶜ : Set (Fin n)), K i') (hKc _) (hKc _)
        (by
          rintro _ ⟨u, hu, rfl⟩
          obtain ⟨l, σ, hσ, hl⟩ := hray u hu
          by_cases hli : l = i
          · exact Or.inl (mem_biUnion hli ⟨σ, Ioc_subset_Icc_self hσ, hl⟩)
          · exact Or.inr (mem_biUnion hli ⟨σ, Ioc_subset_Icc_self hσ, hl⟩))
        ⟨γ s, mem_image_of_mem γ hs,
          mem_biUnion (mem_singleton i) ⟨ρ, Ioc_subset_Icc_self hρ, hi⟩⟩
        ⟨γ m, mem_image_of_mem γ ⟨hm0, le_rfl⟩,
          mem_biUnion (show j ∈ ({i}ᶜ : Set (Fin n)) from Ne.symm hij)
            ⟨ρm, Ioc_subset_Icc_self hρm, hjm⟩⟩
      obtain ⟨l, σ, hσ, hl⟩ := hray u hu
      obtain ⟨i₁, hi₁, σ₁, hσ₁, h₁⟩ := mem_iUnion₂.1 hy
      obtain ⟨i₂, hi₂, σ₂, hσ₂, h₂⟩ := mem_iUnion₂.1 hy'
      have e₁ := (h.rayCurve_injective hσ hσ₁ (hl.trans h₁.symm)).1
      have e₂ := (h.rayCurve_injective hσ hσ₂ (hl.trans h₂.symm)).1
      exact hi₂ ((e₂.symm.trans e₁).trans hi₁)
    exact ⟨ρ, hρ, hi.symm, hγ.injOn_Ico (Ioo_subset_Ico_self (hTm hρ))
      ⟨hs.1.le, hs.2.trans_lt hm1⟩ ((hTe ρ hρ).trans hi)⟩
  -- the radius along the start of the arc
  set ρ : ℝ → ℝ := fun s => dist (D.coord (γ s)) D.centre with hρdef
  have hρc : ContinuousOn ρ (Icc 0 m) := by
    refine continuous_dist.comp_continuousOn ((D.continuousOn_coord.comp
      (hγc.mono (Icc_subset_Icc_right hm1.le)) fun s hs => D.openPart_subset_carrier (hopen s hs)).prodMk
        continuousOn_const)
  have hρ0 : ρ 0 = 0 := by simp [hρdef, hc, D.coord_centrePt]
  have hρT : ∀ s ∈ Ioc 0 m, ρ s ∈ Ioc 0 D.radius ∧ T (ρ s) = s := fun s hs => by
    obtain ⟨σ, hσ, hσe, hTσ⟩ := hnear s hs
    have : ρ s = σ := by
      simp only [hρdef, hσe]
      exact h.dist_rayCurve (Ioc_subset_Icc_self hσ)
    exact ⟨this ▸ hσ, this ▸ hTσ⟩
  set r := ρ m with hr
  obtain ⟨hr0, hrR⟩ := (hρT m ⟨hm0, le_rfl⟩).1
  classical
  set T₀ : ℝ → ℝ := fun σ => if σ ≤ 0 then 0 else T σ with hT₀
  have hT₀e : ∀ σ ∈ Ioc 0 D.radius, T₀ σ = T σ := fun σ hσ => by simp [hT₀, not_le.2 hσ.1]
  have hlow : ∀ σ ∈ Icc 0 r, T₀ σ ∈ Icc 0 m ∧ ρ (T₀ σ) = σ := by
    intro σ hσ
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc hm0.le hρc (show σ ∈ Icc (ρ 0) (ρ m) from
      ⟨hρ0.symm ▸ hσ.1, hσ.2⟩)
    have : T₀ σ = s := by
      rcases hs.1.eq_or_lt with rfl | hs0
      · rw [← hse, hρ0]
        simp [hT₀]
      · rw [← hse, hT₀e _ (hρT s ⟨hs0, hs.2⟩).1, (hρT s ⟨hs0, hs.2⟩).2]
    exact this ▸ ⟨hs, hse⟩
  have hT₀c : ContinuousOn T₀ (Icc 0 D.radius) := by
    have h₁ : ContinuousOn T₀ (Icc 0 r) := by
      intro σ hσ
      refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
        (eventually_nhdsWithin_of_forall fun u hu => (hlow u hu).1) fun s hs hcl => ?_
      obtain ⟨U, hU, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hcl
      have h2 : Tendsto (fun u => ρ (T₀ u)) U (𝓝 σ) := by
        refine Tendsto.congr' ?_ (tendsto_id'.2 (hU.trans nhdsWithin_le_nhds))
        filter_upwards [hU self_mem_nhdsWithin] with u hu
        exact (hlow u hu).2.symm
      have h3 : Tendsto (fun u => ρ (T₀ u)) U (𝓝 (ρ s)) := (hρc s hs).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hUt, (eventually_nhdsWithin_of_forall
          fun u hu => (hlow u hu).1).filter_mono hU⟩)
      have hsσ : ρ s = σ := tendsto_nhds_unique h3 h2
      rcases hs.1.eq_or_lt with h' | hs0
      · rw [← hsσ, ← h', hρ0]
        simp [hT₀]
      · rw [← hsσ, hT₀e _ (hρT s ⟨hs0, hs.2⟩).1, (hρT s ⟨hs0, hs.2⟩).2]
    have h₂ : ContinuousOn T₀ (Icc r D.radius) :=
      (hTc.mono fun u hu => ⟨hr0.trans_le hu.1, hu.2⟩).congr
        fun u hu => hT₀e u ⟨hr0.trans_le hu.1, hu.2⟩
    rw [← Icc_union_Icc_eq_Icc hr0.le hrR]
    exact h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc
  refine ⟨j, T₀, hT₀c, ?_, by simp [hT₀], fun σ hσ => hT₀e σ hσ ▸ hTm hσ, fun σ hσ => ?_⟩
  · refine hT₀c.strictMonoOn_of_injOn_Icc D.radius_pos.le ?_ fun u hu v hv e => ?_
    · rw [hT₀e _ (right_mem_Ioc.2 D.radius_pos)]
      simpa [hT₀] using (hTm (right_mem_Ioc.2 D.radius_pos)).1.le
    · rcases hu.1.eq_or_lt with rfl | hu0 <;> rcases hv.1.eq_or_lt with rfl | hv0
      · rfl
      · rw [hT₀e v ⟨hv0, hv.2⟩] at e
        simp only [hT₀, le_refl, if_true] at e
        linarith [(hTm ⟨hv0, hv.2⟩).1]
      · rw [hT₀e u ⟨hu0, hu.2⟩] at e
        simp only [hT₀, le_refl, if_true] at e
        linarith [(hTm ⟨hu0, hu.2⟩).1]
      · rw [hT₀e u ⟨hu0, hu.2⟩, hT₀e v ⟨hv0, hv.2⟩] at e
        exact hTi ⟨hu0, hu.2⟩ ⟨hv0, hv.2⟩ e
  · rcases hσ.1.eq_or_lt with rfl | hσ0
    · simp [hT₀, hc, Disc.rayCurve, Disc.centrePt]
    · rw [hT₀e σ ⟨hσ0, hσ.2⟩]
      exact hTe σ ⟨hσ0, hσ.2⟩

/-- **Rays are tails.** A ray in the component of an arc is the tail of one of its ends. -/
theorem exists_tail_of_ray {j : Fin n} (hcen : D.centrePt ∈ P)
    (hj : D.rayCurve θ j D.radius ∈ connectedComponentIn (G \ P) x) :
    (γ 0 = D.centrePt ∧ ∃ T, IsTail D θ γ j T) ∨
      (γ 1 = D.centrePt ∧ ∃ T, IsTail D θ (fun s => γ (1 - s)) j T) := by
  obtain ⟨T, -, hTm, -, hTe⟩ := h.exists_time_of_ray hsep hγ hrange h0 h1 hj
  have hR := D.radius_pos
  -- times at small radii cluster at an end in the centre
  have hne : (𝓝[Ioc 0 D.radius] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hR.ne]
    exact left_mem_Icc.2 hR.le
  obtain ⟨s, hs, hcl⟩ := isCompact_Icc.exists_mapClusterPt (f := 𝓝[Ioc 0 D.radius] (0 : ℝ)) (u := T)
    (le_principal_iff.2 (mem_map.2 (mem_of_superset self_mem_nhdsWithin
      fun σ hσ => Ioo_subset_Icc_self (hTm hσ))))
  obtain ⟨U, hU, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hsub : ∀ᶠ σ in (U : Filter ℝ), σ ∈ Ioc 0 D.radius := hU self_mem_nhdsWithin
  have hγs : γ s = D.centrePt := by
    refine tendsto_nhds_unique ((hγ.smooth.continuousOn s hs).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hUt, hsub.mono fun σ hσ => Ioo_subset_Icc_self (hTm hσ)⟩)) ?_
    have h' := ((h.continuousOn_rayCurve j) 0 (left_mem_Icc.2 hR.le)).mono
      (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := D.radius))
    have h'' := h'.tendsto.mono_left hU
    rw [show D.rayCurve θ j 0 = D.centrePt by simp [Disc.rayCurve, Disc.centrePt]] at h''
    refine h''.congr' ?_
    filter_upwards [hsub] with σ hσ
    exact (hTe σ hσ).symm
  have hGP : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ G \ P := fun t ht =>
    connectedComponentIn_subset _ _ (hrange ▸ mem_image_of_mem γ ht)
  have hcP : s = 0 ∨ s = 1 := by
    by_contra! hne'
    exact (hGP s ⟨hs.1.lt_of_ne hne'.1.symm, hs.2.lt_of_ne hne'.2⟩).2 (hγs.symm ▸ hcen)
  -- times close to an end lie on the tail there
  have hfin : ∀ {γ' : ℝ → X} {T' : ℝ → ℝ} {j'}, IsTail D θ γ' j' T' →
      ∀ {τ : ℝ → ℝ}, (∀ σ ∈ Ioc 0 D.radius, γ' (τ σ) = D.rayCurve θ j σ) →
      Tendsto τ U (𝓝 0) → (∀ σ ∈ Ioc 0 D.radius, τ σ ∈ Ioo (0 : ℝ) 1) → j = j' := by
    intro γ' T' j' hT' τ hτ hlim hτI
    have hTR := hT'.mapsTo (right_mem_Ioc.2 hR)
    obtain ⟨σ, hσ, hσs⟩ := (hsub.and (hlim.eventually (gt_mem_nhds hTR.1))).exists
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hR.le hT'.continuous
      (show τ σ ∈ Icc (T' 0) (T' D.radius) from ⟨by rw [hT'.start]; exact (hτI σ hσ).1.le, hσs.le⟩)
    have hu' : D.rayCurve θ j σ = D.rayCurve θ j' u := by
      rw [← hτ σ hσ, ← hue, hT'.apply_eq u hu]
    exact (h.rayCurve_injective hσ hu hu').1
  by_cases hs0 : s = 0
  · subst hs0
    obtain ⟨j', T', hT'⟩ := h.exists_tail hsep hγ hrange h0 h1 hγs
    obtain rfl := hfin hT' hTe hUt hTm
    exact Or.inl ⟨hγs, T', hT'⟩
  · have hs1 : s = 1 := hcP.resolve_left hs0
    subst hs1
    have hrev : (fun t => γ (1 - t)) '' Ioo 0 1 = connectedComponentIn (G \ P) x := by
      rw [← hrange, ← image_image γ fun t => 1 - t, image_const_sub_Ioo]
      norm_num
    obtain ⟨j', T', hT'⟩ := h.exists_tail hsep hγ.reverse hrev (by simpa using h1)
      (by simpa using h0) (by simpa using hγs)
    obtain rfl := hfin hT' (τ := fun σ => 1 - T σ) (fun σ hσ => by simpa using hTe σ hσ)
      (by simpa using hUt.const_sub (1 : ℝ))
      (fun σ hσ => ⟨by linarith [(hTm hσ).2], by linarith [(hTm hσ).1]⟩)
    exact Or.inr ⟨hγs, T', hT'⟩

end IsStar

namespace IsTail

variable {n : ℕ} {G : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ} {γ : ℝ → X} {j : Fin n}
  {T : ℝ → ℝ}

/-- The two ends of an arc have different rays. -/
theorem ne_of_reverse (hT : IsTail D θ γ j T) (hγ : IsRegularArc γ) {i : Fin n} {T' : ℝ → ℝ}
    (hT' : IsTail D θ (fun s => γ (1 - s)) i T') : i ≠ j := by
  rintro rfl
  have hR := D.radius_pos
  have he : ∀ ρ ∈ Ioc 0 D.radius, T ρ + T' ρ = 1 := fun ρ hρ => by
    have := hγ.injOn_Ico (Ioo_subset_Ico_self (hT.mapsTo hρ))
      (x₂ := 1 - T' ρ) ⟨by linarith [(hT'.mapsTo hρ).2], by linarith [(hT'.mapsTo hρ).1]⟩
      ((hT.apply_eq ρ (Ioc_subset_Icc_self hρ)).trans
        (hT'.apply_eq ρ (Ioc_subset_Icc_self hρ)).symm)
    linarith
  have hne : (𝓝[Ioc 0 D.radius] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hR.ne]
    exact left_mem_Icc.2 hR.le
  have h₀ := (((hT.continuous.add hT'.continuous) 0 (left_mem_Icc.2 hR.le)).mono
    (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := D.radius))).tendsto
  have := tendsto_nhds_unique (h₀.congr' (eventually_nhdsWithin_of_forall he)) tendsto_const_nhds
  simp [hT.start, hT'.start] at this

/-- **Along a tail the arc moves outwards.** -/
theorem exists_velocity [T2Space X] (h : IsStar G D θ) (hT : IsTail D θ γ j T)
    (hγ : IsRegularArc γ) (hG : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ G) {a : ℝ}
    (ha : a ∈ Ioo 0 D.radius) :
    ∃ c > (0 : ℝ), (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) (T a) 1 :
        EuclideanSpace ℝ (Fin 2)) =
      c • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.rayCurve θ j) (Icc 0 D.radius) a (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) := by
  have hC := h.arcChart j
  have ha' := Ioo_subset_Icc_self ha
  set t := T a with ht
  have htI : t ∈ Ioo (0 : ℝ) 1 := hT.mapsTo (Ioo_subset_Ioc_self ha)
  set φ : ℝ → ℝ := fun s => dist (D.coord (γ s)) D.centre with hφ
  have hO : γ t ∈ D.rayDomain θ j := by
    rw [hT.apply_eq a ha']
    exact (hC.map_mem ha).2
  have hφd : HasDerivAt φ (derivWithin φ (Icc 0 1) t) t := by
    have := ((contMDiffWithinAt_iff_contDiffWithinAt.1
      ((hC.smooth_inv.contMDiffAt (hC.isOpen.mem_nhds hO)).comp_contMDiffWithinAt t
        (hγ.smooth t (Ioo_subset_Icc_self htI)))).differentiableWithinAt (by simp)).hasDerivWithinAt
    exact this.hasDerivAt (Icc_mem_nhds htI.1 htI.2)
  -- near `t` the radius inverts the time
  have hinv : ∀ s ∈ Icc (T 0) (T D.radius), ∃ ρ ∈ Icc 0 D.radius, T ρ = s ∧ φ s = ρ := by
    intro s hs
    obtain ⟨ρ, hρ, rfl⟩ := intermediate_value_Icc D.radius_pos.le hT.continuous hs
    exact ⟨ρ, hρ, rfl, by rw [hφ]; simp only [hT.apply_eq ρ hρ]; exact h.dist_rayCurve hρ⟩
  have hnhds : Icc (T 0) (T D.radius) ∈ 𝓝 t :=
    Icc_mem_nhds (hT.strictMono (left_mem_Icc.2 D.radius_pos.le) ha' ha.1)
      (hT.strictMono ha' (right_mem_Icc.2 D.radius_pos.le) ha.2)
  have hmono : MonotoneOn φ (Icc (T 0) (T D.radius)) := by
    intro s hs u hu hsu
    obtain ⟨ρ, hρ, rfl, e₁⟩ := hinv s hs
    obtain ⟨σ, hσ, rfl, e₂⟩ := hinv u hu
    rw [e₁, e₂]
    exact (hT.strictMono.le_iff_le hρ hσ).1 hsu
  have hd0 : 0 ≤ derivWithin φ (Icc 0 1) t := by
    rw [← hφd.deriv, ← derivWithin_of_mem_nhds hnhds]
    exact hmono.derivWithin_nonneg
  have hne : derivWithin φ (Icc 0 1) t ≠ 0 :=
    hC.deriv_ne_zero hγ hG (Ioo_subset_Ioc_self htI) hO
  refine ⟨_, hd0.lt_of_ne hne.symm, ?_⟩
  have hφa : φ t = a := by
    rw [hφ]
    simp only [ht, hT.apply_eq a ha', h.dist_rayCurve ha']
  have hev : γ =ᶠ[𝓝[Icc 0 1] t] D.rayCurve θ j ∘ φ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds] with s hs
    obtain ⟨ρ, hρ, rfl, e⟩ := hinv s hs
    rw [Function.comp_apply, e]
    exact hT.apply_eq ρ hρ
  rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin (Ioo_subset_Icc_self htI)), ← hφa]
  refine mfderivWithin_comp_apply_one (J := Icc 0 D.radius)
    ((hC.smooth _ (hφa.symm ▸ ha')).mdifferentiableWithinAt (by simp)) hφd.hasDerivWithinAt ?_
    (uniqueDiffOn_Icc zero_lt_one t (Ioo_subset_Icc_self htI))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds] with s hs
  obtain ⟨ρ, hρ, -, e⟩ := hinv s hs
  rw [mem_preimage, e]
  exact hρ

end IsTail

end

end DefectTQFT.Net
