/-
A plane chart with a given rim and a given small circle as concentric circles.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.CircleBand
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandSide
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarSeparation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Segment
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height

/-!
# Discs with a small disc inside

* `Canon.SimpleClosedCurve.exists_planeChart_of_plane`: a curve in an open plane of a surface is
  the unit circle of a plane chart;
* `Canon.exists_chart_about_centre`: a small disc inside the unit disc of a chart is a concentric
  disc of another chart with the same unit circle and disc;
* `Canon.exists_side_of_rim`: the sides of a band about the rim lie inside and outside.
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff Real

namespace Canon

/-- A simple closed curve in an open plane of a connected surface is the unit circle of a plane
chart. -/
theorem SimpleClosedCurve.exists_planeChart_of_plane {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] (γ : SimpleClosedCurve (𝓡 2) S.carrier) {W : Set S.carrier}
    (hW : IsOpen W) (Θ : ℂ ≃ₜ W) (hγ : γ.range ⊆ W) :
    ∃ g : ℂ → S.carrier, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ g ∧ Injective g ∧
      g '' sphere 0 1 = γ.range := by
  obtain ⟨f, hf, hfi, hfr⟩ := γ.exists_circleMap
  have hfW : ∀ z, f z ∈ W := fun z => hγ (hfr ▸ mem_range_self z)
  let j : ℂ → S.carrier := fun z => Θ z
  have hj : IsOpenEmbedding j := hW.isOpenEmbedding_subtypeVal.comp Θ.isOpenEmbedding
  let f' : Circle → ℂ := fun z => Θ.symm ⟨f z, hfW z⟩
  have hjf : ∀ z, j (f' z) = f z := fun z => congrArg Subtype.val (Θ.apply_symm_apply _)
  obtain ⟨F, hFc, hFi, hFS, -⟩ := exists_jordan_disc (γ := f')
    (Θ.symm.continuous.comp (hf.subtype_mk hfW))
    fun a b h => hfi (by rw [← hjf, h, hjf])
  have hD : IsDiscMap (j ∘ F) :=
    ⟨hj.continuous.comp_continuousOn hFc, hj.injective.comp_injOn hFi⟩
  have hDS : (j ∘ F) '' sphere 0 1 = γ.range := by
    rw [image_comp, hFS, ← range_comp, ← hfr]
    exact congrArg Set.range (funext hjf)
  obtain ⟨g, hg, hgs, hgd, -, hgS⟩ := γ.exists_planeChart_of_isDiscMap hD hDS
  exact ⟨g, isLocalDiffeomorph_of_bijective_mfderiv hgs fun z =>
    bijective_mfderiv_of_injective (hgd z), hg.injective, hgS⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- The image of the circle of radius one in the open unit disc. -/
theorem univUnitBall_image_sphere :
    (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) '' sphere 0 1 = sphere 0 (√2)⁻¹ := by
  have h2 : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hval : ∀ x : ℂ, ‖x‖ = 1 → OpenPartialHomeomorph.univUnitBall x = (√2)⁻¹ • x :=
    fun x hx => by
    simp only [OpenPartialHomeomorph.univUnitBall_apply, hx]
    norm_num
  ext y
  simp only [mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hval x hx, norm_smul, hx, mul_one, Real.norm_of_nonneg h2.le]
  · intro hy
    refine ⟨√2 • y, ?_, ?_⟩
    · rw [norm_smul, hy, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_inv_cancel₀]
      positivity
    · rw [hval _ (by rw [norm_smul, hy, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_inv_cancel₀
        (Real.sqrt_ne_zero'.2 two_pos)]), smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- A small disc about a point inside the unit disc of a chart is a concentric disc of a chart
with the same unit circle and the same unit disc, and it avoids a given closed set. -/
theorem exists_chart_about_centre {g : ℂ → M} (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ g)
    (hgi : Injective g) {d : EuclideanSpace ℝ (Fin 2) → M}
    (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) (hdi : Injective d) (hd0 : d 0 ∈ g '' ball 0 1)
    {bad : Set M} (hbad : IsClosed bad) (hd0b : d 0 ∉ bad) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → M) (r : ℝ), 0 < r ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f ∧ Injective f ∧
      f '' sphere 0 1 = g '' sphere 0 1 ∧ f '' closedBall 0 1 = g '' closedBall 0 1 ∧
      f '' sphere 0 (√2)⁻¹ = d '' sphere 0 r ∧ Disjoint bad (f '' closedBall 0 (√2)⁻¹) ∧
      d 0 ∈ f '' ball 0 (√2)⁻¹ := by
  set Ψ : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall with hΨdef
  have hΨc : ContDiff ℝ ∞ Ψ := OpenPartialHomeomorph.contDiff_univUnitBall
  have hΨsrc : Ψ.source = univ := rfl
  have hΨtgt : Ψ.target = ball 0 1 := rfl
  have hΨl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ := fun x =>
    ⟨⟨Ψ.toPartialEquiv, Ψ.open_source, Ψ.open_target, hΨc.contMDiff.contMDiffOn,
      (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (E := ℂ)).contMDiffOn⟩,
      hΨsrc ▸ mem_univ x, fun _ _ => rfl⟩
  have hΨi : Injective Ψ := fun a b h => Ψ.injOn (hΨsrc ▸ mem_univ a) (hΨsrc ▸ mem_univ b) h
  have hΨr : range Ψ = ball 0 1 := by
    rw [← image_univ, ← hΨsrc, Ψ.image_source_eq_target, hΨtgt]
  set ψ : ℂ → M := g ∘ Ψ
  have hψ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ := fun x =>
    (hΨl x).comp (K := 𝓡 2) (P := M) (hg _)
  have hψi : Injective ψ := hgi.comp hΨi
  have hψo : IsOpenEmbedding ψ :=
    .of_continuous_injective_isOpenMap hψ.contMDiff.continuous hψi hψ.isOpenMap
  have hψr : range ψ = g '' ball 0 1 := by rw [range_comp, hΨr]
  have : Nonempty M := ⟨ψ 0⟩
  -- the radius
  obtain ⟨r, hr, hrd⟩ : ∃ r > 0, closedBall 0 r ⊆ d ⁻¹' (range ψ ∩ badᶜ) :=
    nhds_basis_closedBall.mem_iff.1 (((hψo.isOpen_range.inter hbad.isOpen_compl).preimage
      hd.contMDiff.continuous).mem_nhds ⟨hψr ▸ hd0, hd0b⟩)
  have hin : ∀ t, d (turnPolar (t, r)) ∈ range ψ := fun t =>
    (hrd (by rw [mem_closedBall_zero_iff, norm_turnPolar, abs_of_pos hr])).1
  set c : ℝ → ℂ := fun t => invFun ψ (d (turnPolar (t, r)))
  have hψc : ∀ t, ψ (c t) = d (turnPolar (t, r)) := fun t => invFun_eq (hin t)
  have hP : ContDiff ℝ ∞ fun t : ℝ => turnPolar (t, r) :=
    contDiff_turnPolar.comp (contDiff_id.prodMk contDiff_const)
  have hcs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ c := fun t =>
    (((contMDiffOn_invFun_of_isLocalDiffeomorph hψ hψi).contMDiffAt
      (hψo.isOpen_range.mem_nhds (hin t))).comp t
      (f := fun t : ℝ => d (turnPolar (t, r))) ((hd.contMDiff.comp hP.contMDiff) t))
  have hc : PlaneCurves.IsLoop c := by
    refine ⟨hcs.contDiff, fun t => ?_, fun s t h => ?_, fun t h => ?_⟩
    · show invFun ψ _ = invFun ψ _
      rw [turnPolar_add_one]
    · have h' := hdi ((hψc s).symm.trans ((congrArg ψ h).trans (hψc t)))
      exact (turnPolar_eq (p := (s, r)) (q := (t, r)) hr hr h').2
    · have h0 : HasDerivAt c 0 t := h ▸ (hcs.contDiff.differentiable (by simp) t).hasDerivAt
      have h1 : mfderiv 𝓘(ℝ) (𝓡 2) (ψ ∘ c) t (1 : ℝ) = 0 := by
        rw [mfderiv_comp t ((hψ _).mdifferentiableAt (by simp))
          ((hcs t).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
        show mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ (c t) (fderiv ℝ c t 1) = 0
        rw [show fderiv ℝ c t 1 = (0 : TangentSpace 𝓘(ℝ, ℂ) (c t)) from
          fderiv_apply_one_eq_deriv.trans h]
        exact map_zero _
      rw [show ψ ∘ c = d ∘ fun t : ℝ => turnPolar (t, r) from funext hψc,
        mfderiv_comp t ((hd _).mdifferentiableAt (by simp))
          (hP.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h1
      have h2 : fderiv ℝ (fun t : ℝ => turnPolar (t, r)) t 1 = 0 :=
        (bijective_differential (hd _) (by simp)).1 (h1.trans (map_zero _).symm)
      have hpd : HasFDerivAt (fun t : ℝ => turnPolar (t, r))
          ((fderiv ℝ turnPolar (t, r)).comp
            ((ContinuousLinearMap.id ℝ ℝ).prod 0)) t :=
        ((contDiff_turnPolar.differentiable (by simp) _).hasFDerivAt).comp t
          ((hasFDerivAt_id t).prodMk (hasFDerivAt_const r t))
      rw [hpd.fderiv] at h2
      have := (bijective_fderiv_turnPolar (q := (t, r)) hr).1
        (h2.trans (map_zero (fderiv ℝ turnPolar (t, r))).symm)
      exact one_ne_zero (congrArg Prod.fst this)
  obtain ⟨T, ⟨K, hK, hTK⟩, hT⟩ := hc.exists_motion_image_sphere
  -- the motion carried into the unit disc of the chart
  obtain ⟨Φ, -, hΦψ, -, hΦout⟩ := exists_diffeomorph_extend (I := 𝓡 2) (J := 𝓘(ℝ, ℂ)) (F := M)
    hψo hψ.contMDiff (fun z => ((hψ z).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (g := T.toFun)
    T.contMDiff_toFun
    (fun s => ⟨LeftInverse.injective (T.left_inv s), RightInverse.surjective (T.right_inv s)⟩)
    (fun s p => ((⟨⟨T.toFun s, T.invFun s, T.left_inv s, T.right_inv s⟩,
      T.contMDiff_toFun_apply s, T.contMDiff_invFun_apply s⟩ :
        ℂ ≃ₘ[ℝ] ℂ).mfderivToContinuousLinearEquiv (by simp) p).bijective) hK hTK
  set φ := Φ 1
  have hKsub : ψ '' K ⊆ g '' ball 0 1 := hψr ▸ image_subset_range _ _
  have hball : φ '' (g '' closedBall 0 1) = g '' closedBall 0 1 := by
    have h1 : ∀ x ∈ g '' closedBall 0 1, φ x ∈ g '' closedBall 0 1 := fun x hx => by
      by_cases h : x ∈ range ψ
      · obtain ⟨z, rfl⟩ := h
        rw [hΦψ]
        exact image_mono ball_subset_closedBall (hψr ▸ mem_range_self _)
      · rwa [hΦout 1 x fun h' => h (image_subset_range _ _ h')]
    refine Subset.antisymm (image_subset_iff.2 h1) fun y hy => ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    by_contra hn
    have he := hΦout 1 (φ.symm y) fun h => hn (image_mono ball_subset_closedBall (hKsub h))
    rw [φ.apply_symm_apply] at he
    exact hn (he ▸ hy)
  have hsphere : φ '' (g '' sphere 0 1) = g '' sphere 0 1 := by
    refine (image_congr fun x hx => hΦout 1 x fun h => ?_).trans (image_id _)
    obtain ⟨z, hz, rfl⟩ := hx
    exact sphere_disjoint_ball.le_bot ⟨hz, hgi.mem_set_image.1 (hKsub h)⟩
  set L := Complex.orthonormalBasisOneI.repr.symm
  have hL : ∀ s, L '' closedBall 0 s = closedBall 0 s ∧ L '' sphere 0 s = sphere 0 s := fun s =>
    ⟨by rw [L.image_closedBall, map_zero], by rw [L.image_sphere, map_zero]⟩
  refine ⟨φ ∘ g ∘ L, r, hr, fun v => ((L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
    v).comp (K := 𝓡 2) (P := M) (hg _)).comp (K := 𝓡 2) (P := M) (φ.isLocalDiffeomorph _),
    φ.injective.comp (hgi.comp L.injective), ?_, ?_, ?_, ?_⟩
  · rw [image_comp, image_comp, (hL 1).2, hsphere]
  · rw [image_comp, image_comp, (hL 1).1, hball]
  · rw [image_comp, image_comp, (hL _).2, ← univUnitBall_image_sphere, ← image_comp g,
      ← image_comp (φ : M → M)]
    rw [show (φ : M → M) ∘ g ∘ Ψ = ψ ∘ T.toFun 1 from funext fun z => hΦψ 1 z, image_comp, hT,
      ← range_comp, show ψ ∘ c = d ∘ fun t : ℝ => turnPolar (t, r) from funext hψc, range_comp]
    refine congrArg (d '' ·) (Subset.antisymm (range_subset_iff.2 fun t => ?_) fun v hv => ?_)
    · rw [mem_sphere_zero_iff_norm, norm_turnPolar, abs_of_pos hr]
    · exact ⟨(Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * π), by
        show turnPolar (_, r) = v
        rw [← mem_sphere_zero_iff_norm.1 hv, turnPolar_arg]⟩
  · -- the disc inside the moved circle is the small disc
    set A := ψ ⁻¹' (d '' closedBall 0 r)
    have hdsub : d '' closedBall 0 r ⊆ range ψ := image_subset_iff.2 fun v hv => (hrd hv).1
    have hAc : IsCompact A :=
      hψo.isEmbedding.isCompact_iff.2 (by
        rw [image_preimage_eq_of_subset hdsub]
        exact (isCompact_closedBall _ _).image hd.contMDiff.continuous)
    set Ai := ψ ⁻¹' (d '' ball 0 r)
    have hAi : IsOpen Ai := (hd.isOpenMap _ isOpen_ball).preimage hψo.continuous
    have hAiA : Ai ⊆ A := preimage_mono (image_mono ball_subset_closedBall)
    have hTi : Injective (T.toFun 1) := LeftInverse.injective (T.left_inv 1)
    have hTc : Continuous (T.toFun 1) := (T.contMDiff_toFun_apply 1).continuous
    have hcrim : ∀ z, z ∈ A → z ∉ Ai → z ∈ T.toFun 1 '' sphere 0 1 := fun z ⟨v, hv, hvz⟩ hn => by
      have hv' : ‖v‖ = r := (mem_closedBall_zero_iff.1 hv).eq_or_lt.resolve_right
        fun h => hn ⟨v, mem_ball_zero_iff.2 h, hvz⟩
      refine hT ▸ ⟨(Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * π), hψi ?_⟩
      rw [hψc, ← hv', turnPolar_arg, hvz]
    have hsplit : ∀ B : Set ℂ, IsPreconnected B → Disjoint B (sphere 0 1) →
        T.toFun 1 '' B ⊆ Ai ∨ T.toFun 1 '' B ⊆ Aᶜ := fun B hB hBs =>
      IsPreconnected.subset_or_subset hAi hAc.isClosed.isOpen_compl
        (disjoint_left.2 fun z hz hz' => hz' (hAiA hz))
        (fun z hz => by
          by_contra hn
          simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
          obtain ⟨b, hb, rfl⟩ := hz
          exact disjoint_left.1 hBs hb (hTi.mem_set_image.1 (hcrim _ hn.2 hn.1)))
        (hB.image _ hTc.continuousOn)
    have hO : IsPreconnected {z : ℂ | 1 < ‖z‖} := by
      have : {z : ℂ | 1 < ‖z‖} = (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioi 1 ×ˢ univ) := by
        ext z
        refine ⟨fun hz => ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, ?_⟩, ?_⟩
        · simp only [circleMap, zero_add, Complex.norm_mul_exp_arg_mul_I]
        rintro ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩
        show 1 < ‖circleMap 0 a b‖
        rw [norm_circleMap_zero, abs_of_pos (one_pos.trans ha)]
        exact ha
      rw [this]
      exact (isPreconnected_Ioi.prod isPreconnected_univ).image _
        (by simp only [circleMap]; fun_prop :
          Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2).continuousOn
    have hout : T.toFun 1 '' {z | 1 < ‖z‖} ⊆ Aᶜ := by
      refine (hsplit _ hO (disjoint_left.2 fun z hz hz' => hz.ne'
        (mem_sphere_zero_iff_norm.1 hz'))).resolve_left fun h => ?_
      obtain ⟨R, hR⟩ := (hK.union hAc).isBounded.subset_closedBall 0
      have hbig : ∀ x : ℝ, max R 1 < x → (x : ℂ) ∉ A := fun x hx hxA => by
        have := mem_closedBall_zero_iff.1 (hR (.inr hxA))
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        linarith [le_max_left R 1, le_abs_self x]
      set x := max R 1 + 1
      have hx1 : 1 < x := lt_of_le_of_lt (le_max_right R 1) (lt_add_one _)
      have hxK : (x : ℂ) ∉ K := fun hxK => by
        have := mem_closedBall_zero_iff.1 (hR (.inl hxK))
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        linarith [le_max_left R 1, le_abs_self x]
      refine hbig x (lt_add_one _) (hAiA (h ⟨x, ?_, hTK 1 x hxK⟩))
      show 1 < ‖(x : ℂ)‖
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_pos.trans hx1)]
    -- the centre of the small disc comes from inside the circle
    obtain ⟨w₀, hw₀, hw₀Ai, hw₀d⟩ :
        ∃ w, ‖w‖ < 1 ∧ T.toFun 1 w ∈ Ai ∧ ψ (T.toFun 1 w) = d 0 := by
      obtain ⟨z, hz⟩ : ∃ z, ψ z = d 0 := hdsub ⟨0, mem_closedBall_self hr.le, rfl⟩
      obtain ⟨w, rfl⟩ : ∃ w, T.toFun 1 w = z := ⟨_, T.right_inv 1 z⟩
      have hzA : T.toFun 1 w ∈ Ai := by
        show ψ _ ∈ d '' ball 0 r
        exact hz ▸ mem_image_of_mem d (mem_ball_self hr)
      refine ⟨w, ?_, hzA, hz⟩
      rcases lt_trichotomy ‖w‖ 1 with hw | hw | hw
      · exact hw
      · obtain ⟨t, ht⟩ := hT ▸ mem_image_of_mem (T.toFun 1) (mem_sphere_zero_iff_norm.2 hw)
        have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = turnPolar (t, r) :=
          hdi (hz.symm.trans (ht ▸ hψc t))
        have := congrArg norm h0
        rw [norm_zero, norm_turnPolar, abs_of_pos hr] at this
        exact absurd this hr.ne
      · exact absurd (hAiA hzA) (hout ⟨w, hw, rfl⟩)
    have hins : T.toFun 1 '' ball 0 1 ⊆ A :=
      ((hsplit _ (convex_ball 0 1).isPreconnected sphere_disjoint_ball.symm).resolve_right
        fun h => h ⟨w₀, mem_ball_zero_iff.2 hw₀, rfl⟩ (hAiA hw₀Ai)).trans hAiA
    refine ⟨disjoint_right.2 ?_, ?_⟩
    swap
    · refine ⟨L.symm (Ψ w₀), mem_ball_zero_iff.2 ?_, ?_⟩
      · rw [L.symm.norm_map, hΨdef, OpenPartialHomeomorph.univUnitBall_apply, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have hs : (0 : ℝ) < √(1 + ‖w₀‖ ^ 2) := by positivity
        have hlt : ‖w₀‖ * √2 < √(1 + ‖w₀‖ ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg w₀), ← Real.sqrt_mul (by positivity),
            Real.sqrt_sq (norm_nonneg w₀)]
          exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [norm_nonneg w₀])
        rw [inv_mul_eq_div, div_lt_iff₀ hs, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
        exact hlt
      · simp only [comp_apply, L.apply_symm_apply]
        exact (hΦψ 1 w₀).trans hw₀d
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff, ← L.norm_map v] at hv
    have h2 : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by simp [Real.lt_sqrt])
    have hlt : L v ∈ range Ψ := hΨr ▸ mem_ball_zero_iff.2 (hv.trans_lt h2)
    obtain ⟨w, hw⟩ := hlt
    have hw1 : ‖w‖ ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      rw [← hw, hΨdef, OpenPartialHomeomorph.univUnitBall_apply, norm_smul,
        Real.norm_of_nonneg (by positivity)] at hv
      have hs : (0 : ℝ) < √(1 + ‖w‖ ^ 2) := by positivity
      rw [inv_mul_eq_div, div_le_iff₀ hs, inv_mul_eq_div,
        le_div_iff₀ (by positivity)] at hv
      have := mul_self_le_mul_self (by positivity) hv
      rw [Real.mul_self_sqrt (by positivity), mul_mul_mul_comm,
        Real.mul_self_sqrt (by norm_num)] at this
      nlinarith
    show φ (g (L v)) ∉ bad
    rw [← hw, show g (Ψ w) = ψ w from rfl, hΦψ]
    have hwA : T.toFun 1 w ∈ A := by
      rcases hw1.eq_or_lt with h | h
      · obtain ⟨t, ht⟩ := hT ▸ mem_image_of_mem (T.toFun 1) (mem_sphere_zero_iff_norm.2 h)
        exact ⟨_, by rw [mem_closedBall_zero_iff, norm_turnPolar, abs_of_pos hr],
          ht ▸ (hψc t).symm⟩
      · exact hins ⟨w, mem_ball_zero_iff.2 h, rfl⟩
    obtain ⟨u, hu, hueq⟩ := hwA
    exact hueq ▸ (hrd hu).2

omit [IsManifold (𝓡 2) ∞ M] in
/-- A band about the unit circle of a chart has one side inside the disc and the other outside
the closed disc. -/
theorem exists_side_of_rim {f : EuclideanSpace ℝ (Fin 2) → M}
    (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hfi : Injective f) {e : ℝ × ℝ → M}
    (he : IsAnnularBand (𝓡 2) e) (hcore : range (fun x => e (x, 0)) = f '' sphere 0 1) :
    ∃ b : Bool, ∀ q : ℝ × ℝ, (0 < coreSide b * q.2 → e q ∈ f '' ball 0 1) ∧
      (0 < coreSide (!b) * q.2 → e q ∉ f '' closedBall 0 1) := by
  have hU : IsOpen (f '' ball 0 1) := hf.isOpenMap _ isOpen_ball
  have hV : IsOpen (f '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall _ _).image hf.contMDiff.continuous).isClosed.isOpen_compl
  have hoff : ∀ q : ℝ × ℝ, q.2 ≠ 0 → e q ∉ f '' sphere 0 1 := fun q hq h => by
    rw [← hcore] at h
    obtain ⟨x, hx⟩ := h
    exact hq (he.injective_mod _ _ hx).1.symm
  have hS : ∀ b : Bool, e '' {q | 0 < coreSide b * q.2} ⊆ f '' ball 0 1 ∨
      e '' {q | 0 < coreSide b * q.2} ⊆ (f '' closedBall 0 1)ᶜ := fun b => by
    refine IsPreconnected.subset_or_subset hU hV
      (disjoint_left.2 fun y hy hy' => hy' (image_mono ball_subset_closedBall hy)) ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      by_contra hn
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
      obtain ⟨v, hv, hvq⟩ := hn.2
      refine hoff q (right_ne_zero_of_mul hq.ne') ⟨v, mem_sphere_zero_iff_norm.2 ?_, hvq⟩
      exact (mem_closedBall_zero_iff.1 hv).eq_or_lt.resolve_right
        fun h => hn.1 ⟨v, mem_ball_zero_iff.2 h, hvq⟩
    · refine (Convex.isPreconnected ?_).image e he.contMDiff.continuous.continuousOn
      have hl : IsLinearMap ℝ fun q : ℝ × ℝ => coreSide b * q.2 :=
        ⟨fun x y => by simp [mul_add], fun t x => by simp [mul_left_comm]⟩
      exact convex_halfSpace_gt hl 0
  -- the band covers points on both sides of the circle
  set v₀ := turnPolar (0, 1)
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀, norm_turnPolar]
  have hmem : f v₀ ∈ range e := by
    obtain ⟨x, hx⟩ : f v₀ ∈ range fun x => e (x, 0) :=
      hcore ▸ mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hv₀)
    exact ⟨_, hx⟩
  have hev : ∀ᶠ l : ℝ in 𝓝 1, f (l • v₀) ∈ range e :=
    ((hf.contMDiff.continuous.comp (continuous_id.smul continuous_const)).tendsto 1).eventually
      (he.isOpen_range.mem_nhds (by simpa using hmem))
  obtain ⟨ε, hε, hεe⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ' : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hnorm : ∀ l : ℝ, 0 ≤ l → ‖l • v₀‖ = l := fun l hl => by
    rw [norm_smul, hv₀, mul_one, Real.norm_of_nonneg hl]
  obtain ⟨qi, hqi⟩ : f ((1 - δ) • v₀) ∈ range e :=
    hεe (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨qo, hqo⟩ : f ((1 + δ) • v₀) ∈ range e :=
    hεe (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hqi' : e qi ∈ f '' ball 0 1 := hqi ▸ mem_image_of_mem f
    (mem_ball_zero_iff.2 (by rw [hnorm _ (by linarith)]; linarith))
  have hqo' : e qo ∉ f '' closedBall 0 1 := fun h => by
    rw [hqo, hfi.mem_set_image, mem_closedBall_zero_iff, hnorm _ (by linarith)] at h
    linarith
  have hsign : ∀ q : ℝ × ℝ, e q ∉ f '' sphere 0 1 → ∃ b : Bool, 0 < coreSide b * q.2 :=
    fun q hq => by
      have hq0 : q.2 ≠ 0 := fun h => hq (hcore ▸ ⟨q.1, by simp [← h]⟩)
      rcases hq0.lt_or_gt with h | h
      · exact ⟨false, by simpa [coreSide] using h⟩
      · exact ⟨true, by simpa [coreSide] using h⟩
  obtain ⟨bi, hbi⟩ := hsign qi fun h => by
    obtain ⟨v, hv, hvq⟩ := h
    obtain ⟨w, hw, hwq⟩ := hqi'
    exact sphere_disjoint_ball.le_bot ⟨hfi (hvq.trans hwq.symm) ▸ hv, hw⟩
  obtain ⟨bo, hbo⟩ := hsign qo fun h => hqo' (image_mono sphere_subset_closedBall h)
  have hI : e '' {q | 0 < coreSide bi * q.2} ⊆ f '' ball 0 1 :=
    (hS bi).resolve_right fun h => h ⟨qi, hbi, rfl⟩ (image_mono ball_subset_closedBall hqi')
  have hO : e '' {q | 0 < coreSide bo * q.2} ⊆ (f '' closedBall 0 1)ᶜ :=
    (hS bo).resolve_left fun h => hqo' (image_mono ball_subset_closedBall (h ⟨qo, hbo, rfl⟩))
  have hne : bo = !bi := by
    rcases Bool.eq_or_eq_not bo bi with rfl | h
    · exact absurd (image_mono ball_subset_closedBall (hI ⟨qi, hbi, rfl⟩))
        (hO ⟨qi, hbi, rfl⟩)
    · exact h
  exact ⟨bi, fun q => ⟨fun h => hI ⟨q, h, rfl⟩, fun h => hO ⟨q, hne ▸ h, rfl⟩⟩⟩

end Canon

end
