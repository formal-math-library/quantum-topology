/-
The branch set after Montesinos' move is again a set of smooth curves.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Move

/-!
# The moved branch set consists of smooth curves

Inside the slab of a standard slice the moved branch set is two disjoint smooth graphs over the
angle, and outside the core it is the old branch set.

## Main results

* `BranchedCover.IsSmoothCurves.exists_arc_subset`: arcs may be taken inside any neighbourhood.
* `BranchedCover.IsSmoothCurves.moveSet`: the moved branch set.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace BranchedCover

/-- An arc of a set of smooth curves may be taken inside any open neighbourhood of its point. -/
theorem IsSmoothCurves.exists_arc_subset {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [T2Space X] {K : Set X} (hK : IsSmoothCurves I K) {y : X} (hy : y ∈ K) {V : Set X}
    (hV : IsOpen V) (hyV : y ∈ V) :
    ∃ (U : Set X) (γ : ℝ → X), IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ (∀ t ∈ Ioo (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) ∧
      InjOn γ (Icc (-1) 1) ∧ γ '' Ioo (-1) 1 = K ∩ U := by
  obtain ⟨U, γ, hU, hyU, hγ, hne, hinj, him⟩ := hK.exists_arc y hy
  obtain ⟨t₀, ht₀, rfl⟩ : y ∈ γ '' Ioo (-1 : ℝ) 1 := by rw [him]; exact ⟨hy, hyU⟩
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀) (hγ.continuous.continuousAt.preimage_mem_nhds
      (hV.mem_nhds hyV)))
  rw [Real.closedBall_eq_Icc] at hrs
  set c : ℝ → ℝ := fun t => t₀ + r * t with hc
  have hcm : ∀ t ∈ Icc (-1 : ℝ) 1, c t ∈ Icc (t₀ - r) (t₀ + r) := fun t ht => by
    constructor <;> nlinarith [ht.1, ht.2]
  have hcd : ∀ t, HasDerivAt c r t := fun t => by
    simpa [hc] using (HasDerivAt.const_mul r (hasDerivAt_id t)).const_add t₀
  have hcim : c '' Ioo (-1) 1 = Ioo (t₀ - r) (t₀ + r) := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      constructor <;> nlinarith [ht.1, ht.2]
    · intro hu
      refine ⟨(u - t₀) / r, ⟨?_, ?_⟩, by simp [hc]; field_simp; ring⟩
      · rw [lt_div_iff₀ hr]; linarith [hu.1]
      · rw [div_lt_iff₀ hr]; linarith [hu.2]
  have hsub : Icc (t₀ - r) (t₀ + r) ⊆ Ioo (-1 : ℝ) 1 := fun u hu => (hrs hu).1
  set W := (U ∩ V) \ γ '' (Icc (-1) 1 \ Ioo (t₀ - r) (t₀ + r))
  have hW : IsOpen W := (hU.inter hV).sdiff
    ((isCompact_Icc.diff isOpen_Ioo).image hγ.continuous).isClosed
  have him' : (γ ∘ c) '' Ioo (-1) 1 = K ∩ W := by
    rw [image_comp, hcim]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' := hrs (Ioo_subset_Icc_self hu)
      have hx : γ u ∈ K ∩ U := him ▸ mem_image_of_mem γ hu'.1
      refine ⟨hx.1, ⟨hx.2, hu'.2⟩, ?_⟩
      rintro ⟨v, ⟨hv, hvn⟩, he⟩
      exact hvn (hinj hv (Ioo_subset_Icc_self hu'.1) he ▸ hu)
    · rintro ⟨hxK, ⟨hxU, -⟩, hn⟩
      obtain ⟨u, hu, rfl⟩ : x ∈ γ '' Ioo (-1 : ℝ) 1 := by rw [him]; exact ⟨hxK, hxU⟩
      exact ⟨u, by_contra fun h => hn ⟨u, ⟨Ioo_subset_Icc_self hu, h⟩, rfl⟩, rfl⟩
  refine ⟨W, γ ∘ c, hW, ?_, fun x hx => hx.1.2,
    hγ.comp (contMDiff_iff_contDiff.2 (by fun_prop)), fun t ht h0 => ?_, fun s hs t ht he => ?_,
    him'⟩
  · have : γ t₀ ∈ K ∩ W := him' ▸ ⟨0, by norm_num, by simp [hc]⟩
    exact this.2
  · refine hne (c t) (hsub (hcm t (Ioo_subset_Icc_self ht))) ?_
    have h1 := mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ)) (f := c) (g := γ) t
      ((hγ _).mdifferentiableAt (by simp)) ((hcd t).differentiableAt.mdifferentiableAt) (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c t (1 : ℝ) = r := by
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (f := c)).trans (hcd t).deriv
    rw [h0, h2] at h1
    refine ContinuousLinearMap.ext_ring ?_
    set D : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I γ (c t)
    have h4 : D r = 0 := h1.symm
    have h5 : D r = r • D 1 := by rw [← D.map_smul, smul_eq_mul, mul_one]
    exact (smul_eq_zero.1 (h5.symm.trans h4)).resolve_left hr.ne'
  · exact add_left_cancel (hinj (Ioo_subset_Icc_self (hsub (hcm s hs)))
      (Ioo_subset_Icc_self (hsub (hcm t ht))) he) |> mul_left_cancel₀ hr.ne'

variable {η : ℝ} (hη : 0 < η) {M : Type*} [TopologicalSpace M]
  {p : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {θ δ : ℝ} (hηδ : 2 * (Real.exp η - 1) < δ)

include hηδ in
/-- In the slab the moved branch set is the two new lines. -/
theorem axisPoint_mem_moveSet_iff_movePath (hs : IsStandardSlice p K θ δ) {q : ℂ × ℝ}
    (hq : q ∈ segmentSlab θ δ) :
    axisPoint q ∈ moveSet hη K θ δ ↔
      q.1 = movePath hη θ δ q.2 ∨ q.1 = -movePath hη θ δ q.2 := by
  set F := moveHomeo hη 3 θ δ
  rw [axisPoint_mem_moveSet_iff hη hηδ hs hq]
  have h2 : (F.symm q).2 = q.2 := rfl
  constructor
  · rintro (h | h)
    · left
      have := F.apply_symm_apply q
      rw [show F.symm q = (2, q.2) from Prod.ext h h2] at this
      exact congrArg Prod.fst this.symm
    · right
      have := F.apply_symm_apply q
      rw [show F.symm q = (-2, q.2) from Prod.ext h h2, moveHomeo_neg_two] at this
      exact congrArg Prod.fst this.symm
  · rintro (h | h)
    · left
      rw [show q = F (2, q.2) from Prod.ext h rfl, F.symm_apply_apply]
    · right
      rw [show q = F (-2, q.2) from (moveHomeo_neg_two hη q.2).symm ▸ Prod.ext h rfl,
        F.symm_apply_apply]
      rfl

/-- The moved branch set is closed. -/
theorem isClosed_moveSet (hK : IsClosed K) (hηδ : 2 * (Real.exp η - 1) < δ)
    (hs : IsStandardSlice p K θ δ) : IsClosed (moveSet hη K θ δ) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
  by_cases hys : y ∈ axisPoint '' segmentSlab θ δ
  · obtain ⟨q, hq, rfl⟩ := hys
    have hnot := mt (axisPoint_mem_moveSet_iff_movePath hη hηδ hs hq).2 hy
    have hc := (contDiff_movePath hη (θ := θ) (δ := δ)).continuous.comp
      (continuous_snd (X := ℂ) (Y := ℝ))
    have hopen : IsOpen {u : ℂ × ℝ | u ∈ segmentSlab θ δ ∧
        u.1 ≠ movePath hη θ δ u.2 ∧ u.1 ≠ -movePath hη θ δ u.2} :=
      (isOpen_segmentSlab θ δ).inter ((isOpen_ne_fun continuous_fst hc).inter
        (isOpen_ne_fun continuous_fst hc.neg))
    refine Filter.mem_of_superset
      ((isLocalDiffeomorph_axisPoint.isLocalHomeomorph.isOpenMap _ hopen).mem_nhds
        ⟨q, ⟨hq, fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩, rfl⟩) ?_
    rintro _ ⟨u, ⟨hu, h1, h2⟩, rfl⟩ hm
    exact ((axisPoint_mem_moveSet_iff_movePath hη hηδ hs hu).1 hm).elim h1 h2
  · have hAR : IsClosed (axisPoint '' moveCore η θ δ) :=
      ((isCompact_moveCore η θ δ).image continuous_axisPoint).isClosed
    have hy' : y ∉ axisPoint '' moveCore η θ δ := fun h =>
      hys (image_mono (moveCore_subset_segmentSlab hη hs.pos hηδ) h)
    filter_upwards [hAR.isOpen_compl.mem_nhds hy', hK.isOpen_compl.mem_nhds
      (fun h => hy ((mem_moveSet_iff_of_notMem hη hy').2 h))] with z hz hzK
    exact fun h => hzK ((mem_moveSet_iff_of_notMem hη hz).1 h)

include hηδ in
/-- **The moved branch set is a set of smooth curves.** -/
theorem IsSmoothCurves.moveSet (hK : IsSmoothCurves (𝓡 3) K) (hs : IsStandardSlice p K θ δ) :
    IsSmoothCurves (𝓡 3) (moveSet hη K θ δ) := by
  refine ⟨(isClosed_moveSet hη hK.isCompact.isClosed hηδ hs).isCompact, fun y hy => ?_⟩
  by_cases hys : y ∈ axisPoint '' segmentSlab θ δ
  · obtain ⟨⟨w, φ⟩, hq, rfl⟩ := hys
    obtain ⟨σ, hσ, hw⟩ : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ w = σ * movePath hη θ δ φ := by
      rcases (axisPoint_mem_moveSet_iff_movePath hη hηδ hs hq).1 hy with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    set P := movePath hη θ δ with hP
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds hq.2)
    rw [Real.closedBall_eq_Icc] at hrs
    set c : ℝ → ℝ := fun t => φ + r * t with hc
    set α : ℝ → ℂ × ℝ := fun t => (σ * P (c t), c t) with hα
    have hPs : ∀ ψ, σ * P ψ ∈ Metric.thickening δ (Complex.ofReal '' Icc (-2 : ℝ) 2) := by
      intro ψ
      refine focalDisc_subset_thickening hη.le hηδ ?_
      rcases hσ with rfl | rfl
      · simpa using movePath_mem hη ψ
      · have h := (moveHomeo_fst_mem_iff hη 3 (θ := θ) (δ := δ) (-2, ψ)).2 (two_mem_focalDisc η).2
        rw [moveHomeo_neg_two] at h
        simpa using h
    have hcm : ∀ t ∈ Icc (-1 : ℝ) 1, c t ∈ Icc (φ - r) (φ + r) := fun t ht => by
      constructor <;> nlinarith [ht.1, ht.2]
    have hαs : ∀ t ∈ Icc (-1 : ℝ) 1, α t ∈ segmentSlab θ δ := fun t ht =>
      mem_prod.2 ⟨hPs _, hrs (hcm t ht)⟩
    have hαd : ContDiff ℝ ∞ α :=
      (contDiff_const.mul ((contDiff_movePath hη).comp (by fun_prop))).prodMk (by fun_prop)
    have hne : ∀ ψ, σ * P ψ ≠ -(σ * P ψ) := by
      intro ψ h
      have h0 : σ * P ψ = 0 := by linear_combination h / 2
      rcases mul_eq_zero.1 h0 with h' | h'
      · rcases hσ with rfl | rfl <;> norm_num at h'
      · exact movePath_ne_zero hη ψ h'
    set S : Set (ℂ × ℝ) := {u | u ∈ segmentSlab θ δ ∧ u.2 ∈ Ioo (φ - r) (φ + r) ∧
      ‖u.1 - σ * P u.2‖ < ‖u.1 + σ * P u.2‖}
    have hP2 : Continuous fun u : ℂ × ℝ => σ * P u.2 :=
      continuous_const.mul ((contDiff_movePath hη).continuous.comp continuous_snd)
    have hS : IsOpen S := (isOpen_segmentSlab θ δ).inter
      ((isOpen_Ioo.preimage continuous_snd).inter
        (isOpen_lt (continuous_fst.sub hP2).norm (continuous_fst.add hP2).norm))
    have hαS : ∀ t ∈ Ioo (-1 : ℝ) 1, α t ∈ S := by
      intro t ht
      refine ⟨hαs t (Ioo_subset_Icc_self ht), ⟨?_, ?_⟩, ?_⟩
      · show φ - r < φ + r * t; nlinarith [ht.1]
      · show φ + r * t < φ + r; nlinarith [ht.2]
      · simp only [hα, sub_self, norm_zero, norm_pos_iff]
        exact fun h => hne _ (by linear_combination h)
    refine ⟨axisPoint '' S, fun t => axisPoint (α t),
      isLocalDiffeomorph_axisPoint.isLocalHomeomorph.isOpenMap _ hS,
      ⟨(w, φ), ?_, rfl⟩, contMDiff_axisPoint.comp (contMDiff_iff_contDiff.2 hαd),
      fun t ht h0 => ?_, fun s hs' t ht he => ?_, ?_⟩
    · have := hαS 0 (by norm_num)
      simpa [hα, hc, ← hw] using this
    · have hd : (deriv α t).2 = r := by
        have h1 : HasDerivAt c r t := by
          simpa [hc] using (HasDerivAt.const_mul r (hasDerivAt_id t)).const_add φ
        have h2 : deriv (fun s => (α s).2) t = (deriv α t).2 :=
          ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
            (hαd.differentiable (by simp) t).hasDerivAt).deriv
        rw [← h2]
        exact h1.deriv
      refine hr.ne' ?_
      rw [← hd]
      have h1 := mfderiv_comp_apply (I' := 𝓘(ℝ, ℂ × ℝ)) (f := α) (g := axisPoint) t
        ((contMDiff_axisPoint _).mdifferentiableAt (by simp))
        ((hαd.differentiable (by simp) t).mdifferentiableAt) (1 : ℝ)
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) α t (1 : ℝ) = deriv α t := by
        rw [mfderiv_eq_fderiv]
        exact fderiv_apply_one_eq_deriv (f := α)
      rw [h2, show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (axisPoint ∘ α) t = 0 from h0] at h1
      have h3 : deriv α t = 0 :=
        ((isLocalDiffeomorph_axisPoint (α t)).mfderivToContinuousLinearEquiv (by simp)).injective
          (h1.symm.trans (map_zero _).symm)
      rw [h3]
      rfl
    · have := injOn_axisPoint_segmentSlab hs.lt_pi (hαs s hs') (hαs t ht) he
      exact mul_left_cancel₀ hr.ne' (add_left_cancel (congrArg Prod.snd this))
    · ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨?_, mem_image_of_mem _ (hαS t ht)⟩
        rw [axisPoint_mem_moveSet_iff_movePath hη hηδ hs (hαs t (Ioo_subset_Icc_self ht))]
        rcases hσ with rfl | rfl <;> simp [hα, hP]
      · rintro ⟨hz, ⟨v, ψ⟩, ⟨hv, hψ, hlt⟩, rfl⟩
        have hv' : v = σ * P ψ := by
          refine (?_ : v = σ * P ψ ∨ v = -(σ * P ψ)).resolve_right fun h => ?_
          · rcases (axisPoint_mem_moveSet_iff_movePath hη hηδ hs hv).1 hz with h | h <;>
              rcases hσ with rfl | rfl <;> simp [show v = _ from h, hP]
          · simp only [h, neg_add_cancel, norm_zero] at hlt
            exact (norm_nonneg _).not_gt hlt
        refine ⟨(ψ - φ) / r, ⟨?_, ?_⟩, ?_⟩
        · rw [lt_div_iff₀ hr]; linarith [hψ.1]
        · rw [div_lt_iff₀ hr]; linarith [hψ.2]
        · have : c ((ψ - φ) / r) = ψ := by simp [hc]; field_simp; ring
          simp [hα, this, hv']
  · have hAR : IsClosed (axisPoint '' moveCore η θ δ) :=
      ((isCompact_moveCore η θ δ).image continuous_axisPoint).isClosed
    have hy' : y ∉ axisPoint '' moveCore η θ δ := fun h =>
      hys (image_mono (moveCore_subset_segmentSlab hη hs.pos hηδ) h)
    obtain ⟨U, γ, hU, hyU, hUV, hγ, hne, hinj, him⟩ :=
      hK.exists_arc_subset ((mem_moveSet_iff_of_notMem hη hy').1 hy) hAR.isOpen_compl hy'
    refine ⟨U, γ, hU, hyU, hγ, hne, hinj, ?_⟩
    rw [him]
    ext z
    exact and_congr_left fun hz => (mem_moveSet_iff_of_notMem hη (hUV hz)).symm

end BranchedCover
