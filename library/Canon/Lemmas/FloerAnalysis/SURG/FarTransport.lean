/-
Far data carried by diffeomorphisms that preserve orientation.
-/
import Canon.Lemmas.FloerAnalysis.HS.FarData
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# Far data carried by diffeomorphisms

A diffeomorphism of surfaces with positive Jacobian carries the right side of a curve to the right
side of the image curve.  So a function locally constant off a closed set has, read back, the same
jumps, and far data go to far data.

## Main results

* `FloerAnalysis.HS.hasJump_comp_diffeomorph`: jumps are read back.
* `FloerAnalysis.HS.IsFarData.map_diffeomorph`: far data are carried.
-/

open Set Filter Topology Function Complex Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The complement of the image of a set, and its components, are the images. -/
theorem connectedComponentIn_image_compl (C : Set S) {u : S} (hu : u ∈ Cᶜ) :
    connectedComponentIn (e '' C)ᶜ (e u) = e '' connectedComponentIn Cᶜ u := by
  rw [← image_compl_eq (f := ⇑e) e.bijective]
  exact (e.toHomeomorph.image_connectedComponentIn hu).symm

/-- **Jumps are read back** by a diffeomorphism with positive Jacobian, for functions constant on
the components of the complement of a closed set that is, near the point, the curve. -/
theorem hasJump_comp_diffeomorph {C : Set S} (hC : IsClosed C) {f : S' → ℤ}
    (hf : ∀ u ∈ (e '' C)ᶜ, ∀ v ∈ connectedComponentIn (e '' C)ᶜ u, f v = f u) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hv : ∀ s, velocity c s ≠ 0) {θ : ℝ}
    (hpos : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (c (Circle.exp θ)) : ℂ →L[ℝ] ℂ).det)
    (hloc : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∈ C → y ∈ range c) {n : ℤ}
    (hn : HasJump f (e ∘ c) θ n) : HasJump (f ∘ e) c θ n := by
  set p := c (Circle.exp θ) with hp
  set v := velocity c (Circle.exp θ) with hvdef
  have hinj : Injective c := hc.isEmbedding.injective
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ) :=
    (hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)
  have hc1' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => (e ∘ c) (Circle.exp θ) :=
    (e.contMDiff.of_le (by simp)).comp hc1
  have hv' : ∀ s, velocity (e ∘ c) s ≠ 0 := fun s h0 => hv s (MOV.injective_mfderiv e _
    (((MOV.velocity_comp hc.contMDiff e.contMDiff s).symm.trans h0).trans (map_zero _).symm))
  have hs0 : sidePoint c θ 0 = p := by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  -- the points beside the curve are off `C`
  obtain ⟨L, R, hLR⟩ := exists_sides hinj hc1 hv (mem_chart_source ℂ p) (f := fun _ => (0 : ℤ))
    (Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl)
  obtain ⟨hsrc, hσ⟩ := hLR.self_of_nhds
  have hcont : ContinuousAt (sidePoint c θ) 0 := by
    rw [ContinuousAt, hs0]
    exact tendsto_sidePoint _ _
  have hside : 0 < (conj (coordVelocity c p (Circle.exp θ)) *
      (I * coordVelocity c p (Circle.exp θ))).im := by
    rw [mul_left_comm, ← normSq_eq_conj_mul_self, I_mul_im, ofReal_re]
    exact normSq_pos.2 (coordVelocity_ne_zero (hv _) hsrc)
  have hneg : Tendsto (fun ε : ℝ => sidePoint c θ (-ε)) (𝓝[>] 0) (𝓝 p) :=
    (tendsto_sidePoint _ _).comp
      ((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds)
  have hoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sidePoint c θ ε ∉ C ∧ sidePoint c θ (-ε) ∉ C := by
    filter_upwards [hσ _ hs0 hcont _ (hasDerivAt_chartAt_sidePoint hsrc) hside,
      ((tendsto_sidePoint c θ).mono_left nhdsWithin_le_nhds).eventually hloc,
      hneg.eventually hloc] with ε ⟨h1, h2, _, _⟩ h3 h4
    exact ⟨fun h => h1 (h3 h), fun h => h2 (h4 h)⟩
  obtain ⟨δ, hδ, hδC⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hoff)
  -- the line of the side points stays in the chart
  set line : ℝ → ℂ := fun t => chartAt ℂ p p + (t : ℂ) * (I * v) with hline
  have hl : HasDerivAt line (I * v) 0 :=
    (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (I * v)).const_add (chartAt ℂ p p)).congr_deriv (by simp)
  have hlc : Continuous line := by fun_prop
  obtain ⟨η, hη, hηt⟩ := Metric.eventually_nhds_iff.1 (hlc.continuousAt.eventually_mem
    ((chartAt ℂ p).open_target.mem_nhds (show line 0 ∈ (chartAt ℂ p).target by
      simp [hline, (chartAt ℂ p).map_source (mem_chart_source ℂ p)])))
  -- its image crosses the image curve from the right to the left
  set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p with hA
  have hw : HasDerivAt (fun t => chartAt ℂ (e p) (e (sidePoint c θ t))) (A (I * v)) 0 := by
    have hF := (e.mdifferentiable (by simp) p).hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at hF
    exact (hF.hasFDerivAt univ_mem).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp [hp])
  have hcv : coordVelocity (e ∘ c) (e p) (Circle.exp θ) = A v := by
    rw [coordVelocity, comp_apply, ← hp, tangentCoordChange_self (mem_extChartAt_source (e p)),
      MOV.velocity_comp hc.contMDiff e.contMDiff]
    rfl
  have hright : 0 < (conj (coordVelocity (e ∘ c) (e p) (Circle.exp θ)) * A (I * v)).im := by
    rw [hcv, MOV.im_conj_mul_apply, mul_left_comm, ← normSq_eq_conj_mul_self, I_mul_im, ofReal_re]
    exact mul_pos hpos (normSq_pos.2 (hv _))
  have hloc' : ∀ᶠ y in 𝓝 ((e ∘ c) (Circle.exp θ)), y ∈ e '' C → y ∈ range (e ∘ c) := by
    have h1 : ∀ᶠ y in 𝓝 (e p), e.symm y ∈ C → e.symm y ∈ range c :=
      (e.symm.continuous.tendsto' (e p) p (e.symm_apply_apply p)).eventually hloc
    filter_upwards [h1] with y hy
    rintro ⟨x, hx, rfl⟩
    rw [e.symm_apply_apply] at hy
    exact range_comp e c ▸ mem_image_of_mem e (hy hx)
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2
    ⟨min δ η, lt_min hδ hη, fun ε hε (hε0 : 0 < ε) => ?_⟩)
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0, lt_min_iff] at hε
  refine (sub_eq_of_crossing_path (e.toHomeomorph.isClosedMap C hC) hf
    (e.injective.comp hinj) hc1' hv' hn hloc' (x₀ := e p) (mem_chart_source ℂ (e p)) hε0
    (σ := fun t => e (sidePoint c θ t)) ?_ (by simp [hs0, hp]) ?_ hw).1 hright
  · refine e.continuous.comp_continuousOn
      ((chartAt ℂ p).continuousOn_symm.comp hlc.continuousOn fun t ht => ?_)
    refine hηt ?_
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 ht).trans_lt hε.2
  · rintro t ht ht0 ⟨x, hx, hxe⟩
    obtain rfl := e.injective hxe
    rcases lt_or_gt_of_ne ht0 with hneg' | hpos'
    · refine (hδC (y := -t) ?_ (neg_pos.2 hneg')).2 (by rwa [neg_neg])
      rw [Real.dist_eq, sub_zero, abs_neg]
      exact (abs_le.2 ht).trans_lt hε.1
    · refine (hδC (y := t) ?_ hpos').1 hx
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.2 ht).trans_lt hε.1

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The union of the image circles. -/
theorem circleSet_diffeomorph_comp {n : ℕ} (a : Fin n → Circle → S) :
    circleSet (fun i => e ∘ a i) = e '' circleSet a := by
  simp only [circleSet, image_iUnion, range_comp]

/-- A chart of the whole of `S` carried to `S'`. -/
def mapChart (ch : OpenPartialHomeomorph (univ : Set S) ℂ) :
    OpenPartialHomeomorph (univ : Set S') ℂ :=
  ((Homeomorph.Set.univ S').trans
    (e.symm.toHomeomorph.trans (Homeomorph.Set.univ S).symm)).transOpenPartialHomeomorph ch

omit [RiemannSurface S] [RiemannSurface S'] in
/-- Its inverse is the image of the inverse. -/
theorem mapChart_symm_apply (ch : OpenPartialHomeomorph (univ : Set S) ℂ) (z : ℂ) :
    (((mapChart e ch).symm z : (univ : Set S')) : S') = e ((ch.symm z : (univ : Set S)) : S) :=
  rfl

variable {d d' : ℕ} {a : Fin d → Circle → S} {b : Fin d' → Circle → S} {Q K : Set S}
  {circ : S → Fin d} {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}
  {q : S → ZMod 4 → S}

/-- **Far data are carried** by a diffeomorphism with positive Jacobian. -/
theorem IsFarData.map_diffeomorph (h : IsFarData a b Q K circ lo hi ch q)
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hA : IsCurveFamily a) (hb : ∀ j, Continuous (b j))
    (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) :
    IsFarData (fun i => e ∘ a i) (fun j => e ∘ b j) (e '' Q) (e '' K) (circ ∘ e.symm)
      (lo ∘ e.symm) (hi ∘ e.symm) (fun x => mapChart e (ch (e.symm x)))
      (fun x j => e (q (e.symm x) j)) := by
  have hinj : Injective e := e.injective
  have hsurj : Surjective (⇑e) := e.surjective
  have hAB : circleSet (fun i => e ∘ a i) ∪ circleSet (fun j => e ∘ b j) =
      e '' (circleSet a ∪ circleSet b) := by
    rw [circleSet_diffeomorph_comp, circleSet_diffeomorph_comp, image_union]
  have hcr : ∀ p' ∈ circleSet (fun i => e ∘ a i) ∩ circleSet (fun j => e ∘ b j),
      ∃ p ∈ circleSet a ∩ circleSet b, e p = p' := by
    rw [circleSet_diffeomorph_comp, circleSet_diffeomorph_comp, ← image_inter hinj]
    exact fun p' hp' => hp'
  have hmem : ∀ x {A : Set S}, e x ∈ e '' A ↔ x ∈ A := fun x A => hinj.mem_set_image
  refine
    { isCompact := h.isCompact.image e.continuous
      disjoint := ?_, subset := image_mono h.subset, off := ?_, meets := ?_, join := ?_
      chart := ?_, quarter := ?_, window := ?_, separated := ?_, ends := ?_, passage := ?_ }
  · rw [circleSet_diffeomorph_comp]
    exact (disjoint_image_iff hinj).2 h.disjoint
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨trivial, fun hm => (h.off hx).2 (by rwa [hAB, hmem] at hm)⟩
  · intro y hy
    obtain ⟨x, rfl⟩ : ∃ x, e x = y := e.surjective y
    rw [← compl_eq_univ_sdiff] at hy ⊢
    rw [hAB] at hy ⊢
    have hx : x ∈ (circleSet a ∪ circleSet b)ᶜ := fun hm => hy (mem_image_of_mem e hm)
    rw [connectedComponentIn_image_compl e _ hx, ← image_inter hinj]
    have := h.meets x ⟨trivial, hx⟩
    rw [← compl_eq_univ_sdiff] at this
    exact this.image e
  · intro D hD u hu v hv hm
    obtain ⟨u, hu', rfl⟩ := hu
    obtain ⟨v, hv', rfl⟩ := hv
    have hD' : Disjoint (e ⁻¹' D) K := disjoint_left.2 fun x hx hk =>
      disjoint_left.1 hD hx (mem_image_of_mem e hk)
    have he : (univ : Set S') \ (circleSet (fun i => e ∘ a i) ∪ circleSet (fun j => e ∘ b j)) =
        e '' (univ \ (circleSet a ∪ circleSet b)) := by
      rw [hAB, image_sdiff hinj, image_univ, hsurj.range_eq]
    rw [he, show (⇑e) = ⇑e.toHomeomorph from rfl,
      ← e.toHomeomorph.image_connectedComponentIn (h.off hu')] at hm
    have hj := h.join _ hD' u hu' v hv' ((e.toHomeomorph.injective.mem_set_image).1 hm)
    have he' : e '' ((univ \ (circleSet a ∪ circleSet b)) \ e ⁻¹' D) =
        (univ \ (circleSet (fun i => e ∘ a i) ∪ circleSet (fun j => e ∘ b j))) \ D := by
      rw [image_sdiff hinj, image_preimage_eq D hsurj, he]
    rw [← he']
    exact (e.toHomeomorph.image_connectedComponentIn
      (connectedComponentIn_nonempty_iff.1 ⟨_, hj⟩)) ▸ mem_image_of_mem e hj
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := hcr p' hp'
    simp only [e.symm_apply_apply]
    obtain ⟨h1, h2, h3⟩ := h.chart p hp
    refine ⟨h1, by rw [mapChart_symm_apply, h2], fun z hz => ?_⟩
    simp only [mapChart_symm_apply, circleSet_diffeomorph_comp, hmem]
    exact h3 z hz
  · intro p' hp' j
    obtain ⟨p, hp, rfl⟩ := hcr p' hp'
    simp only [e.symm_apply_apply]
    obtain ⟨⟨z, hz, hzq⟩, hQ⟩ := h.quarter p hp j
    exact ⟨⟨z, hz, congrArg e hzq⟩, mem_image_of_mem e hQ⟩
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := hcr p' hp'
    simp only [comp_apply, e.symm_apply_apply]
    obtain ⟨h1, θ, hθ, h2⟩ := h.window p hp
    exact ⟨h1, θ, hθ, congrArg e h2⟩
  · intro p₁ hp₁ p₂ hp₂ hcc s hs t ht hst
    obtain ⟨p, hp, rfl⟩ := hcr p₁ hp₁
    obtain ⟨p', hp', rfl⟩ := hcr p₂ hp₂
    simp only [comp_apply, e.symm_apply_apply] at hcc hs ht
    exact congrArg e (h.separated p hp p' hp' hcc s hs t ht hst)
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := hcr p' hp'
    simp only [comp_apply, e.symm_apply_apply]
    exact ⟨mem_image_of_mem e (h.ends p hp).1, mem_image_of_mem e (h.ends p hp).2⟩
  · intro D hDc hDK f hf p' hp' m n hm hn
    obtain ⟨p, hp, rfl⟩ := hcr p' hp'
    simp only [comp_apply, e.symm_apply_apply] at hm hn ⊢
    set D₀ : Set S := e ⁻¹' D with hD₀
    have hDc₀ : IsClosed D₀ := hDc.preimage e.continuous
    have hDK₀ : Disjoint D₀ K := disjoint_left.2 fun x hx hk =>
      disjoint_left.1 hDK hx (mem_image_of_mem e hk)
    have hcl : ∀ {l : ℕ} (c : Fin l → Circle → S), (∀ i, Continuous (c i)) →
        IsClosed (circleSet c) := fun c hc =>
      isClosed_iUnion_of_finite fun i => (isCompact_range (hc i)).isClosed
    set C : Set S := circleSet a ∪ circleSet b ∪ D₀ with hC
    have hCc : IsClosed C := ((hcl a hA.continuous).union (hcl b hb)).union hDc₀
    have hCe : (univ \ (circleSet a ∪ circleSet b)) \ D₀ = Cᶜ := by
      ext x
      simp [hC]
    have hCe' : (univ \ (circleSet (fun i => e ∘ a i) ∪ circleSet (fun j => e ∘ b j))) \ D =
        (e '' C)ᶜ := by
      rw [hC, image_union, hD₀, image_preimage_eq D hsurj, ← hAB]
      ext x
      simp
    have hf' : ∀ u ∈ (e '' C)ᶜ, ∀ v ∈ connectedComponentIn (e '' C)ᶜ u, f v = f u := by
      rw [← hCe']
      exact hf
    have hf₀ : ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ D₀,
        ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ D₀) u,
          (f ∘ e) v = (f ∘ e) u := by
      rw [hCe]
      intro u hu v hv
      refine hf' (e u) (fun hm => hu ((hmem u).1 hm)) (e v) ?_
      rw [connectedComponentIn_image_compl e C hu]
      exact mem_image_of_mem e hv
    have hjump : ∀ θ : ℝ, a (circ p) (Circle.exp θ) ∈ K → ∀ l : ℤ,
        HasJump f (e ∘ a (circ p)) θ l → HasJump (f ∘ e) (a (circ p)) θ l := by
      intro θ hθ l hl
      refine hasJump_comp_diffeomorph e hCc hf' (ha _) (hA.velocity_ne_zero _) (hpos _) ?_ hl
      obtain ⟨U, hU, hθU, hUc⟩ := exists_isOpen_arc hA (circ p) θ (A := univ) univ_mem
      filter_upwards [hU.mem_nhds hθU, (hcl b hb).isOpen_compl.mem_nhds
          (fun hm => disjoint_left.1 h.disjoint hθ hm),
        hDc₀.isOpen_compl.mem_nhds (fun hm => disjoint_left.1 hDK₀ hm hθ)] with y hy hyb hyD hyC
      rcases hyC with (hya | hyb') | hyD'
      · obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hya
        exact ⟨u, by rw [(hUc k u hy).1]⟩
      · exact absurd hyb' hyb
      · exact absurd hyD' hyD
    exact h.passage D₀ hDc₀ hDK₀ (f ∘ e) hf₀ p hp m n (hjump _ (h.ends p hp).2 m hm)
      (hjump _ (h.ends p hp).1 n hn)

end FloerAnalysis.HS

end
