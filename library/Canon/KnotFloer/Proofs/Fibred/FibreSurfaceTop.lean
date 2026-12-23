/-
Smoothing the first return of a sheet.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceTurn
import Canon.Manifold3.ThurstonNorm.Proofs.ForwardField
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibration
import Canon.Manifold3.ThurstonNorm.Proofs.SurfaceIsotopy

/-!
# A smooth first return

A homeomorphism of the sheet outside the tube of radius `3 / 4` that is the identity inside the
tube of radius one becomes a diffeomorphism after a motion fixed in the tube of radius `15 / 16`.
Read through the turning, it and its inverse are smooth maps of the sphere near the sheet.

## Main result

* `FarFloer.FibredDetection.IsSheetTurning.exists_smooth_top`
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Function

noncomputable section

namespace FarFloer.FibredDetection.IsSheetTurning

variable {σ : Circle × ℂ → Canon.SphereThree} {φ : Canon.SphereThree → ℂ}
  {Θ : ℝ → Canon.SphereThree → Canon.SphereThree} {ε : ℝ} {g : Canon.SphereThree → ℝ}

/-- The part of the sphere swept out by turning the sheet outside the closed tube of radius
`3 / 4` by less than `ε` is open. -/
theorem isOpen_swept (h : IsSheetTurning σ φ Θ ε) :
    IsOpen {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
      0 < (φ x).re ∧ |(φ x).im| < Real.sin ε} :=
  (((isCompact_univ.prod (isCompact_closedBall _ _)).image
      h.isOpenEmbedding.continuous).isClosed.isOpen_compl).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp h.contMDiff_map.continuous)).inter
      (isOpen_lt (Complex.continuous_im.comp h.contMDiff_map.continuous).abs continuous_const))

/-- A point outside the closed tube of radius `3 / 4` with value in the short arc is the turn of a
point of the sheet by the angle of its value. -/
theorem map_flow_neg_arcsin (h : IsSheetTurning σ φ Θ ε) {x : Canon.SphereThree}
    (hx : x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4))) (hre : 0 < (φ x).re)
    (him : |(φ x).im| < Real.sin ε) :
    |Real.arcsin (φ x).im| < ε ∧
      Θ (-Real.arcsin (φ x).im) x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
      φ (Θ (-Real.arcsin (φ x).im) x) = 1 ∧
      φ x = Complex.exp (Real.arcsin (φ x).im * Complex.I) := by
  have hε := h.pos
  have hε1 := h.lt_one
  have hπ := Real.pi_gt_three
  obtain ⟨hlo, hhi⟩ := abs_lt.1 him
  have hrange : |Real.arcsin (φ x).im| < ε := by
    rw [abs_lt, Real.lt_arcsin_iff_sin_lt' ⟨by linarith, by linarith⟩,
      Real.arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩, Real.sin_neg]
    exact ⟨hlo, hhi⟩
  have hn : ‖φ x‖ = 1 := h.norm_eq_one x fun h' =>
    hx (image_mono (prod_mono subset_rfl (closedBall_subset_closedBall (by norm_num))) h')
  have hsq : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
  have hφx : φ x = Complex.exp (Real.arcsin (φ x).im * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
      exact ((Real.sqrt_eq_iff_mul_self_eq_of_pos hre).2 (by nlinarith)).symm
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arcsin (by linarith [Real.sin_le_one ε])
        (by linarith [Real.sin_le_one ε])]
  refine ⟨hrange, fun h' => hx ((h.flow_mem_closedBall_iff (by norm_num) _ x).1 h'), ?_, hφx⟩
  rw [h.map_flow (fun h' => hx (image_mono (prod_mono subset_rfl ball_subset_closedBall) h'))
    hφx hrange.le (by rw [abs_neg]; exact hrange.le), neg_add_cancel]
  simp

/-- A turn of a point of the sheet has its angle as the arcsine of the imaginary part. -/
theorem arcsin_im_map_flow (h : IsSheetTurning σ φ Θ ε) {y : Canon.SphereThree}
    (hy : y ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4))) (hy1 : φ y = 1) {θ : ℝ} (hθ : |θ| < ε) :
    0 < (φ (Θ θ y)).re ∧ |(φ (Θ θ y)).im| < Real.sin ε ∧
      Real.arcsin (φ (Θ θ y)).im = θ := by
  have hε := h.pos
  have hε1 := h.lt_one
  have hπ := Real.pi_gt_three
  have he := h.map_flow hy (θ := 0) (t := θ) (by simpa using hy1) (by simp [hε.le]) hθ.le
  rw [add_zero] at he
  obtain ⟨h1, h2⟩ := abs_lt.1 hθ
  rw [he, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, abs_lt.2 ⟨?_, ?_⟩,
    Real.arcsin_sin (by linarith) (by linarith)⟩
  · rw [← Real.sin_neg]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
  · exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h2

/-- **A smooth first return.**  A homeomorphism of the sheet outside the tube of radius `3 / 4`
that fixes what is inside the tube of radius one is made a diffeomorphism by a motion fixed in
the tube of radius `15 / 16`: it and its inverse are read through the turning as maps of the
sphere that are smooth where the sheet is swept. -/
theorem exists_smooth_top (h : IsSheetTurning σ φ Θ ε) (hg : Canon.Chartwise.IsCompactSide g)
    (hgside : ∀ x, 0 ≤ g x ↔ x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)))
    (hgzero : ∀ x, g x = 0 ↔ x ∈ σ '' (univ ×ˢ sphere (0 : ℂ) (3 / 4)))
    (e : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1} ≃ₜ
      ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1})
    (he : ∀ y : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1},
      (y : Canon.SphereThree) ∈ σ '' (univ ×ˢ ball (0 : ℂ) 1) → e y = y) :
    ∃ (T : unitInterval → ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1} →
          ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1})
      (p q : Canon.SphereThree → Canon.SphereThree),
      Continuous (fun r : unitInterval × _ => T r.1 r.2) ∧ (∀ s, Bijective (T s)) ∧
      (∀ y, T 0 y = y) ∧
      (∀ s (y : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1}),
        (y : Canon.SphereThree) ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (15 / 16)) →
        T s y = y) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ p {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
        0 < (φ x).re ∧ |(φ x).im| < Real.sin ε} ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ q {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
        0 < (φ x).re ∧ |(φ x).im| < Real.sin ε} ∧
      ∀ (y : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1}) (θ : ℝ),
        (y : Canon.SphereThree) ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) → |θ| < ε →
        p (Θ θ y) = e (T 1 y) ∧ ∀ y', e (T 1 y') = y → q (Θ θ y) = y' := by
  classical
  obtain ⟨cs, hM, hval, hbdy, hinv⟩ := hg.exists_sideManifold
  have : CompactSpace {x // 0 ≤ g x} := isCompact_iff_compactSpace.1 hg.isCompact
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hout : ∀ x, 0 ≤ g x → x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) := fun x => (hgside x).1
  have hflow : ∀ (t : ℝ) x, 0 ≤ g x → 0 ≤ g (Θ t x) := fun t x hx =>
    (hgside _).2 fun h' => hout x hx ((h.flow_mem_ball_iff (by norm_num) t x).1 h')
  have hn : ∀ x : {x // 0 ≤ g x}, ‖φ x‖ = 1 := fun x => h.norm_eq_one _ fun h' =>
    hout x x.2 (image_mono (prod_mono subset_rfl (closedBall_subset_ball (by norm_num))) h')
  let G : C({x // 0 ≤ g x}, Circle) := ⟨fun x => ⟨φ x, mem_sphere_zero_iff_norm.2 (hn x)⟩,
    (h.contMDiff_map.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hG : ∀ x, (G x : ℂ) = φ x := fun x => rfl
  have hGs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G y : ℂ) := h.contMDiff_map.comp hval
  have hS := Circle.isSmoothTwoSidedSurface_fibre hGs 1 fun x hx =>
    h.exists_tangent_vector hinv hout hflow hG hGs (θ := 0) (by simp [h.pos.le]) x
      (by simpa using hx)
  obtain ⟨csS, hSM, hSv, hSlift⟩ := hS.exists_smoothAtlas
  let S := ↥(G ⁻¹' ({1} : Set Circle))
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1.isCompact
  let ι : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1} ≃ₜ S :=
    { toFun := fun y => ⟨⟨y, (hgside _).2 y.2.1⟩, Circle.ext (y.2.2.trans Circle.coe_one.symm)⟩
      invFun := fun s => ⟨s.1.1, hout _ s.1.2,
        (congrArg Subtype.val s.2).trans Circle.coe_one⟩
      left_inv := fun y => rfl
      right_inv := fun s => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let b : S ≃ₜ S := (ι.symm.trans e).trans ι
  let pos : S → Canon.SphereThree := fun s => s.1.1
  have hposc : Continuous pos := continuous_subtype_val.comp continuous_subtype_val
  have hposi : Injective pos := fun s t hst => Subtype.ext (Subtype.ext hst)
  have hclosed : ∀ r, IsClosed (σ '' (univ ×ˢ closedBall (0 : ℂ) r)) := fun r =>
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image h.isOpenEmbedding.continuous).isClosed
  have hopen : ∀ r, IsOpen (σ '' (univ ×ˢ ball (0 : ℂ) r)) := fun r =>
    h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hbfix : ∀ s, pos s ∈ σ '' (univ ×ˢ ball (0 : ℂ) 1) → b s = s := fun s hs => by
    show ι (e (ι.symm s)) = s
    rw [he (ι.symm s) hs, ι.apply_symm_apply]
  have hint : ∀ s, pos s ∉ σ '' (univ ×ˢ sphere (0 : ℂ) (3 / 4)) →
      (𝓡∂ 2).IsInteriorPoint s := fun s hs => by
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint s).resolve_right fun hb => hs ?_
    have hb' : s ∈ Canon.manifoldBoundary 2 S := Canon.manifoldBoundary_eq_boundary.ge hb
    exact (hgzero _).1 (hbdy.subset ((hS.mem_boundary_iff s).1 hb'))
  obtain ⟨T, hTc, hTb, hT0, hTU, hTd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡∂ 2) b
    (K := pos ⁻¹' (σ '' (univ ×ˢ closedBall (0 : ℂ) (31 / 32))))
    (C := pos ⁻¹' (σ '' (univ ×ˢ ball (0 : ℂ) (31 / 32)))ᶜ)
    (U := pos ⁻¹' (σ '' (univ ×ˢ closedBall (0 : ℂ) (15 / 16)))ᶜ)
    ((hclosed _).preimage hposc)
    (fun s hs => by
      refine ((Diffeomorph.refl (𝓡∂ 2) S ∞).isLocalDiffeomorph s).congr_of_eventuallyEq ?_
      filter_upwards [((hopen 1).preimage hposc).mem_nhds (image_mono (prod_mono subset_rfl
        (closedBall_subset_ball (by norm_num))) hs)] with t ht
      exact hbfix t ht)
    ((hopen _).isClosed_compl.preimage hposc).isCompact
    (fun s hs => by
      obtain ⟨Φ, hΦ⟩ := Canon.exists_planeDiffeomorph (hint s fun h' => hs (image_mono
        (prod_mono subset_rfl (sphere_subset_closedBall.trans
          (closedBall_subset_ball (by norm_num)))) h'))
      have hU : IsOpen (pos ⁻¹' (σ '' (univ ×ˢ closedBall (0 : ℂ) (15 / 16)))ᶜ) :=
        (hclosed _).isOpen_compl.preimage hposc
      let c := Φ.toOpenPartialHomeomorph.restr
        (pos ⁻¹' (σ '' (univ ×ˢ closedBall (0 : ℂ) (15 / 16)))ᶜ)
      refine ⟨{ toPartialEquiv := c.toPartialEquiv
                open_source := c.open_source
                open_target := c.open_target
                contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
                contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left },
        ⟨hΦ, ?_⟩, fun y hy => interior_subset hy.2⟩
      rw [hU.interior_eq]
      exact fun h' => hs (image_mono (prod_mono subset_rfl
        (closedBall_subset_ball (by norm_num))) h'))
    fun s hs => Canon.exists_planeDiffeomorph (hint _ fun h' => by
      have h1 : b (b s) = b s := hbfix _ (image_mono (prod_mono subset_rfl
        (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))) h')
      rw [b.injective h1] at h'
      exact hs (image_mono (prod_mono subset_rfl
        (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))) h'))
  have hd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ T 1) := fun s => hTd s (by
    by_cases hs : pos s ∈ σ '' (univ ×ˢ ball (0 : ℂ) (31 / 32))
    · exact .inl (image_mono (prod_mono subset_rfl ball_subset_closedBall) hs)
    · exact .inr hs)
  let d := hd.diffeomorphOfBijective (b.bijective.comp (hTb 1))
  have hdT : ∀ s, d s = b (T 1 s) := fun s => rfl
  -- the projection to the sheet
  rcases isEmpty_or_nonempty S with hemp | ⟨⟨s₀⟩⟩
  · refine ⟨fun _ y => y, id, id, continuous_snd, fun _ => bijective_id, fun y => rfl,
      fun _ y _ => rfl, contMDiffOn_id, contMDiffOn_id, fun y => (hemp.false (ι y)).elim⟩
  let Swept : Set Canon.SphereThree := {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
    0 < (φ x).re ∧ |(φ x).im| < Real.sin ε}
  let r : Canon.SphereThree → {x // 0 ≤ g x} := fun y => if hy : 0 ≤ g y then ⟨y, hy⟩ else s₀.1
  have hr : ∀ y : {x // 0 ≤ g x}, r y = y := fun y => dif_pos y.2
  let π' : {x // 0 ≤ g x} → S := fun x =>
    if hx : φ (Θ (-Real.arcsin (φ x).im) x) = 1 then
      ⟨⟨Θ (-Real.arcsin (φ x).im) x, hflow _ _ x.2⟩, Circle.ext (hx.trans Circle.coe_one.symm)⟩
    else s₀
  have hπ : ∀ x : {x // 0 ≤ g x}, (x : Canon.SphereThree) ∈ Swept →
      pos (π' x) = Θ (-Real.arcsin (φ x).im) x := fun x hx => by
    show ((π' x).1 : Canon.SphereThree) = _
    simp only [π', dif_pos (h.map_flow_neg_arcsin hx.1 hx.2.1 hx.2.2).2.2.1]
  have hSwept : IsOpen Swept := h.isOpen_swept
  have hπs : ContMDiffOn (𝓡∂ 3) (𝓡∂ 2) ∞ π' (Subtype.val ⁻¹' Swept) := by
    refine hSlift π' _ (hSwept.preimage continuous_subtype_val) ?_
    have h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => Θ (-Real.arcsin (φ x).im) x) Swept := by
      refine h.contMDiff_flow.comp_contMDiffOn (ContMDiffOn.prodMk ?_ contMDiffOn_id)
      intro x hx
      have ha : ContDiffAt ℝ ∞ Real.arcsin (φ x).im := Real.contDiffAt_arcsin
        (ne_of_gt (by linarith [(abs_lt.1 hx.2.2).1, Real.sin_le_one ε]))
        (ne_of_lt (by linarith [(abs_lt.1 hx.2.2).2, Real.sin_le_one ε]))
      exact ((ha.contMDiffAt.comp x
        ((Complex.imCLM.contDiff.contMDiff.comp h.contMDiff_map) x)).neg).contMDiffWithinAt
    have h2 := ((hinv r hr).comp (h1.mono fun x hx => hx) fun x hx => ?_).comp hval.contMDiffOn
      (Subset.refl (Subtype.val ⁻¹' Swept))
    · exact h2.congr fun x hx =>
        ((congrArg r (hπ x hx)).symm.trans (hr (π' x).1)).symm
    · exact (hgside _).2 fun h' =>
        hx.1 ((h.flow_mem_closedBall_iff (by norm_num) _ x).1
          (image_mono (prod_mono subset_rfl ball_subset_closedBall) h'))
  have hSg : Swept ⊆ {x | 0 ≤ g x} := fun x hx => (hgside x).2 fun h' =>
    hx.1 (image_mono (prod_mono subset_rfl ball_subset_closedBall) h')
  have hsm : ∀ f : S → S, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => pos (f (π' (r x)))) Swept := fun f hf =>
    ((hval.comp (hSv.comp hf)).comp_contMDiffOn hπs).comp ((hinv r hr).mono hSg) fun x hx => by
      show ((r x : {x // 0 ≤ g x}) : Canon.SphereThree) ∈ Swept
      rw [show r x = ⟨x, hSg hx⟩ from hr ⟨x, hSg hx⟩]
      exact hx
  refine ⟨fun s y => ι.symm (T s (ι y)), fun x => pos (d (π' (r x))),
    fun x => pos (d.symm (π' (r x))),
    ι.symm.continuous.comp (hTc.comp (continuous_fst.prodMk (ι.continuous.comp continuous_snd))),
    fun s => ι.symm.bijective.comp ((hTb s).comp ι.bijective),
    fun y => (congrArg ι.symm (hT0 _)).trans (ι.symm_apply_apply y),
    fun s y hy => (congrArg ι.symm (hTU s (ι y) fun h' => h' hy)).trans (ι.symm_apply_apply y),
    hsm d d.contMDiff, hsm d.symm d.symm.contMDiff, fun y θ hy hθ => ?_⟩
  have hy' : (y : Canon.SphereThree) ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) := y.2.1
  obtain ⟨hre, him, harc⟩ := h.arcsin_im_map_flow hy' y.2.2 hθ
  have hmem : Θ θ y ∈ Swept := ⟨fun h' => hy ((h.flow_mem_closedBall_iff (by norm_num) θ y).1 h'),
    hre, him⟩
  have hπy : π' (r (Θ θ y)) = ι y := hposi (by
    rw [show r (Θ θ y) = ⟨Θ θ y, hSg hmem⟩ from hr ⟨_, hSg hmem⟩, hπ _ hmem, harc,
      h.flow_neg_apply]
    rfl)
  refine ⟨?_, fun y' hy'' => ?_⟩
  · show pos (d (π' (r (Θ θ y)))) = _
    rw [hπy, hdT]
    rfl
  · show pos (d.symm (π' (r (Θ θ y)))) = _
    have hd' : d (ι y') = ι y := by
      rw [hdT, ← hy'']
      rfl
    rw [hπy, ← hd', d.symm_apply_apply]
    rfl

end FarFloer.FibredDetection.IsSheetTurning
