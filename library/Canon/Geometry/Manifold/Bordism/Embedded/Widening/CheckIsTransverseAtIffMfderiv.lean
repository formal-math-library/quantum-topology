import Canon.Geometry.Manifold.Bordism.Embedded
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real

universe u

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The local form of the height of an embedded submanifold `M ⊆ V × ℝ` near a point `x₀ ∈ M`:
an open set `U ⊆ ℝⁿ` with a smooth parametrisation `Φ : U → M` through `x₀ = Φ u₀`, and a smooth
retraction `p` on an open neighbourhood `O` of `x₀` in `V × ℝ` with `Φ (p y) = y` for `y ∈ M ∩ O`.
The differential of the height of `M` at `x₀` vanishes exactly when that of `u ↦ (Φ u).2` at `u₀`
does.
Catalogue: qt-con-simplicial-space-precob-n-v-of-possibly-noncompact-embedded. -/
theorem exists_localForm_height {n : ℕ} {M : Set (V × ℝ)}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (hemb : IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, V × ℝ) ∞ (Subtype.val : M → V × ℝ)) (xm : M) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (O : Set (V × ℝ))
      (Φ : EuclideanSpace ℝ (Fin n) → V × ℝ) (p : V × ℝ → EuclideanSpace ℝ (Fin n))
      (u₀ : EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ IsOpen O ∧ u₀ ∈ U ∧ xm.1 ∈ O ∧ ContDiffOn ℝ ∞ Φ U ∧ ContDiffOn ℝ ∞ p O ∧
      Φ u₀ = xm.1 ∧ p xm.1 = u₀ ∧ (∀ u ∈ U, Φ u ∈ M) ∧
      (∀ y ∈ M, y ∈ O → p y ∈ U ∧ Φ (p y) = y) ∧
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y : M ↦ y.1.2) xm = 0 ↔
        fderiv ℝ (fun u ↦ (Φ u).2) u₀ = 0) := by
  have hI := hemb.isImmersion.isImmersionAt xm
  have hφmax := hI.domChart_mem_maximalAtlas
  have hψmax := hI.codChart_mem_maximalAtlas
  have hxφ := hI.mem_domChart_source
  have hxψ := hI.mem_codChart_source
  have hsrc := hI.source_subset_preimage_source
  have hw := hI.writtenInCharts
  have htt := hI.target_subset_preimage_target
  set φ := hI.domChart with hφ
  set ψ := hI.codChart with hψ
  set L := hI.equiv with hL
  set e := φ.extend (𝓡 n) with he
  set f := ψ.extend 𝓘(ℝ, V × ℝ) with hf
  set Φ : EuclideanSpace ℝ (Fin n) → V × ℝ := fun u ↦ f.symm (L (u, 0)) with hΦ
  set p : V × ℝ → EuclideanSpace ℝ (Fin n) := fun y ↦ (L.symm (f y)).1 with hp
  have hfsrc : f.source = ψ.source := ψ.extend_source
  have hesrc : e.source = φ.source := φ.extend_source
  have hΦι : ∀ u ∈ e.target, Φ u = (e.symm u : V × ℝ) := by
    intro u hu
    have h1 : e.symm u ∈ φ.source := hesrc ▸ e.map_target hu
    have h2 : (e.symm u : V × ℝ) ∈ f.source := hfsrc ▸ hsrc h1
    have h3 := hw hu
    simp only [Function.comp_apply] at h3
    show f.symm (L (u, 0)) = _
    rw [← h3]
    exact f.left_inv h2
  have hUo : IsOpen e.target := φ.isOpen_extend_target
  have hu₀U : e xm ∈ e.target := e.map_source (hesrc ▸ hxφ)
  have hesymm : e.symm (e xm) = xm := φ.extend_left_inv hxφ
  have hlin : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin n) ↦ L (u, 0)) :=
    L.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hfs : ContDiffOn ℝ ∞ f.symm f.target := by
    have h := contMDiffOn_iff_contDiffOn.mp (contMDiffOn_extend_symm hψmax)
    rw [← ψ.extend_target'] at h
    exact h
  have hΦc : ContDiffOn ℝ ∞ Φ e.target :=
    hfs.comp hlin.contDiffOn fun u hu ↦ htt hu
  have hfc : ContDiffOn ℝ ∞ f ψ.source :=
    contMDiffOn_iff_contDiffOn.mp (ψ.contMDiffOn_extend hψmax)
  have hpc : ContDiffOn ℝ ∞ p ψ.source :=
    (contDiff_fst.comp L.symm.contDiff).comp_contDiffOn hfc
  have hret : ∀ ym : M, ym ∈ φ.source → p ym.1 = e ym := by
    intro ym hym
    have h3 := hw (e.map_source (hesrc ▸ hym))
    have hl : e.symm (e ym) = ym := φ.extend_left_inv hym
    simp only [Function.comp_apply, hl] at h3
    show (L.symm (f ym.1)).1 = e ym
    rw [h3, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨O', hO'o, hO'⟩ := isOpen_induced_iff.mp φ.open_source
  have hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y : M ↦ y.1.2) :=
    (contDiff_snd.contMDiff).comp hemb.contMDiff
  have hgd : DifferentiableAt ℝ (fun u ↦ (Φ u).2) (e xm) :=
    ((contDiff_snd.comp_contDiffOn hΦc).contDiffAt (hUo.mem_nhds hu₀U)).differentiableAt
      (by simp)
  have he_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e xm :=
    (φ.contMDiffAt_extend hφmax hxφ).mdifferentiableAt (by simp)
  have hes_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm (e xm) := by
    have hmem : (𝓡 n) '' φ.target ∈ 𝓝 (e xm) := by
      rw [← φ.extend_target']
      exact hUo.mem_nhds hu₀U
    exact ((contMDiffOn_extend_symm hφmax).contMDiffAt hmem).mdifferentiableAt (by simp)
  have hev1 : (fun y : M ↦ y.1.2) =ᶠ[𝓝 xm] (fun u ↦ (Φ u).2) ∘ e := by
    filter_upwards [φ.open_source.mem_nhds hxφ] with y hy
    have h1 := hΦι (e y) (e.map_source (hesrc ▸ hy))
    have hl : e.symm (e y) = y := φ.extend_left_inv hy
    simp only [Function.comp_apply, h1, hl]
  have hev2 : (fun u ↦ (Φ u).2) =ᶠ[𝓝 (e xm)] (fun y : M ↦ y.1.2) ∘ e.symm := by
    filter_upwards [hUo.mem_nhds hu₀U] with u hu
    simp only [Function.comp_apply, hΦι u hu]
  refine ⟨e.target, O' ∩ ψ.source, Φ, p, e xm, hUo, hO'o.inter ψ.open_source, hu₀U, ?_, hΦc,
    hpc.mono inter_subset_right, ?_, hret xm hxφ, ?_, ?_, ?_⟩
  · refine ⟨?_, hxψ⟩
    have : xm ∈ (Subtype.val ⁻¹' O' : Set M) := hO' ▸ hxφ
    exact this
  · rw [hΦι _ hu₀U, hesymm]
  · intro u hu
    rw [hΦι u hu]
    exact (e.symm u).2
  · intro y hy hyO
    have hym : (⟨y, hy⟩ : M) ∈ φ.source := by
      rw [← hO']
      exact hyO.1
    have h1 := hret ⟨y, hy⟩ hym
    have hl : e.symm (e ⟨y, hy⟩) = ⟨y, hy⟩ := φ.extend_left_inv hym
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact e.map_source (hesrc ▸ hym)
    · rw [h1, hΦι _ (e.map_source (hesrc ▸ hym)), hl]
  · constructor
    · intro h0
      have h0' : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y : M ↦ y.1.2) (e.symm (e xm)) = 0 := by
        rw [hesymm]
        exact h0
      rw [← mfderiv_eq_fderiv, hev2.mfderiv_eq,
        mfderiv_comp (e xm) (hh.mdifferentiableAt (by simp)) hes_md, h0']
      exact ContinuousLinearMap.zero_comp _
    · intro h0
      rw [hev1.mfderiv_eq, mfderiv_comp xm (mdifferentiableAt_iff_differentiableAt.mpr hgd) he_md,
        mfderiv_eq_fderiv, h0]
      exact ContinuousLinearMap.zero_comp _

/-- For `M ∈ ψ_n(V × ℝ)` and any atlas witnessing it (a chart structure modelled on `ℝⁿ`, smooth,
for which the inclusion `M → V × ℝ` is a smooth embedding), `M` is transverse to the level
`V × {c}` in the sense of `IsTransverseAt` if and only if the height `y ↦ y.2` of `M` has nonzero
differential at every point of `M` of height `c`: `c` is not a critical value of the height.
So `IsTransverseAt` recovers the source's transversality condition, phrased through the height.
The membership `M ∈ ψ_n(V × ℝ)` is carried as in the source; the proof uses only the atlas and
the embedding.
Catalogue: qt-con-simplicial-space-precob-n-v-of-possibly-noncompact-embedded. -/
theorem isTransverseAt_iff_mfderiv_height_ne_zero {n : ℕ} {M : Set (V × ℝ)}
    (_hM : M ∈ embeddedSubmanifolds 𝓘(ℝ, V × ℝ) (V × ℝ) n)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (hemb : IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, V × ℝ) ∞ (Subtype.val : M → V × ℝ)) (c : ℝ) :
    IsTransverseAt V M c ↔
      ∀ x : M, x.1.2 = c → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y : M ↦ y.1.2) x ≠ 0 := by
  constructor
  · intro hT xm hc h0
    obtain ⟨U, O, Φ, p, u₀, hUo, hOo, hu₀, hxO, hΦc, hpc, hΦx, hpx, -, hret, hiff⟩ :=
      exists_localForm_height hemb xm
    have hg0 := hiff.mp h0
    obtain ⟨γ, hγ, hγ0, hγM, hγd⟩ := hT xm.1 xm.2 hc
    have hγD : HasDerivAt γ (deriv γ 0) 0 :=
      ((hγ.differentiable (by simp)).differentiableAt).hasDerivAt
    have h1' : HasDerivAt (fun s ↦ (γ s).2) (deriv γ 0).2 0 :=
      (ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγD
    have h1 : HasDerivWithinAt (fun s ↦ (γ s).2) (deriv γ 0).2 (Ici 0) 0 :=
      h1'.hasDerivWithinAt
    have hgd : HasFDerivAt (fun u ↦ (Φ u).2) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (p (γ 0)) := by
      have hd : DifferentiableAt ℝ (fun u ↦ (Φ u).2) u₀ :=
        ((contDiff_snd.comp_contDiffOn hΦc).contDiffAt (hUo.mem_nhds hu₀)).differentiableAt
          (by simp)
      rw [hγ0, hpx, ← hg0]
      exact hd.hasFDerivAt
    have hpd : DifferentiableAt ℝ p (γ 0) := by
      rw [hγ0]
      exact (hpc.contDiffAt (hOo.mem_nhds hxO)).differentiableAt (by simp)
    have h2 : HasDerivAt (fun s ↦ (Φ (p (γ s))).2) 0 0 := by
      have := (hgd.comp (γ 0) hpd.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγD
      simp only [ContinuousLinearMap.zero_comp, zero_apply] at this
      exact this
    have hO : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ O :=
      hγ.continuous.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hOo.mem_nhds hxO)
    have h3 : (fun s ↦ (γ s).2) =ᶠ[𝓝[Ici 0] 0] (fun s ↦ (Φ (p (γ s))).2) := by
      filter_upwards [hγM, nhdsWithin_le_nhds hO] with s hs1 hs2
      rw [(hret _ hs1 hs2).2]
    have h4 : HasDerivWithinAt (fun s ↦ (γ s).2) 0 (Ici 0) 0 :=
      h2.hasDerivWithinAt.congr_of_eventuallyEq h3 (by rw [hγ0, hpx, hΦx])
    exact hγd (UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0) h1 h4)
  · intro hN x hx hc
    obtain ⟨U, O, Φ, p, u₀, hUo, -, hu₀, -, hΦc, -, hΦx, -, hΦM, -, hiff⟩ :=
      exists_localForm_height hemb (⟨x, hx⟩ : M)
    have hg : fderiv ℝ (fun u ↦ (Φ u).2) u₀ ≠ 0 := fun h ↦ hN ⟨x, hx⟩ hc (hiff.mpr h)
    obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ (fun u ↦ (Φ u).2) u₀ w ≠ 0 := by
      by_contra hcon
      simp only [not_exists, ne_eq, not_not] at hcon
      exact hg (ContinuousLinearMap.ext hcon)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo u₀ hu₀
    set a : ℝ := r / (‖w‖ + 1) with ha
    have hw1 : 0 < ‖w‖ + 1 := by positivity
    have ha0 : 0 < a := div_pos hr hw1
    have haw : a * ‖w‖ < r := by
      rw [ha, div_mul_eq_mul_div, div_lt_iff₀ hw1]
      nlinarith
    set β : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ u₀ + (a * Real.sin s) • w with hβ
    have hβU : ∀ s, β s ∈ U := by
      intro s
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [hβ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ha0]
      calc a * |Real.sin s| * ‖w‖ ≤ a * 1 * ‖w‖ := by
            gcongr
            exact Real.abs_sin_le_one s
        _ < r := by simpa using haw
    have hβd : HasDerivAt β (a • w) 0 := by
      have := (((Real.hasDerivAt_sin 0).const_mul a).smul_const w).const_add u₀
      simp only [Real.cos_zero, mul_one] at this
      exact this
    have hβ0 : β 0 = u₀ := by simp [hβ]
    refine ⟨Φ ∘ β, ?_, ?_, ?_, ?_⟩
    · exact hΦc.comp_contDiff
        (contDiff_const.add ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)) hβU
    · show Φ (β 0) = x
      rw [hβ0, hΦx]
    · exact Eventually.of_forall fun s ↦ hΦM _ (hβU s)
    · have hΦd0 : HasFDerivAt Φ (fderiv ℝ Φ u₀) u₀ :=
        ((hΦc.contDiffAt (hUo.mem_nhds hu₀)).differentiableAt (by simp)).hasFDerivAt
      have hΦd : HasFDerivAt Φ (fderiv ℝ Φ u₀) (β 0) := by
        rw [hβ0]
        exact hΦd0
      have hcomp : HasDerivAt (Φ ∘ β) (fderiv ℝ Φ u₀ (a • w)) 0 := hΦd.comp_hasDerivAt 0 hβd
      have hs : HasFDerivAt (fun u ↦ (Φ u).2)
          ((ContinuousLinearMap.snd ℝ V ℝ).comp (fderiv ℝ Φ u₀)) u₀ :=
        hasFDerivAt_snd.comp u₀ hΦd0
      have key : fderiv ℝ (fun u ↦ (Φ u).2) u₀ w = (fderiv ℝ Φ u₀ w).2 := by
        rw [hs.fderiv]
        rfl
      rw [hcomp.deriv, map_smul, Prod.smul_snd, smul_eq_mul, ← key]
      exact mul_ne_zero ha0.ne' hw

end Manifold
