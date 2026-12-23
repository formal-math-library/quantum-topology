/-
Bands along smooth closed curves of a regular level.
-/
import Canon.Bridge.Proofs.Waldhausen.BandMoves
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Topology.DiscCone
import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar

/-!
# Bands along curves

In an oriented three-manifold a smooth embedded closed curve of a regular zero set is the core of
a band.  The flow across the zero set gives a strip along the curve, the strip extends to a tube,
and in tube coordinates the zero set is straightened by reading `h` as the height.  A band pushed
along its own annulus is a band with disjoint core and a freely homotopic loop.

## Main results

* `WaldhausenSphere.exists_band_of_curve`: the band along a curve.
* `WaldhausenSphere.Band.exists_pushed`: the pushed band.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

/-- Tube coordinates of a logarithm of a point of the punctured plane and a height. -/
private def tubeCoord (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1.im / (2 * π), p.2, p.1.re / (2 * π)]

/-- The point of the punctured plane and the height with given tube coordinates. -/
private def tubePoint (q : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (Complex.exp (((2 * π : ℝ) : ℂ) * ((q 2 : ℂ) + (q 0 : ℂ) * Complex.I)), q 1)

/-- Tube coordinates of a logarithm give back the exponential and the height. -/
private theorem tubePoint_tubeCoord (p : ℂ × ℝ) :
    tubePoint (tubeCoord p) = (Complex.exp p.1, p.2) := by
  have : (2 * π) ≠ 0 := by positivity
  have h0 : tubeCoord p 0 = p.1.im / (2 * π) := rfl
  have h1 : tubeCoord p 1 = p.2 := rfl
  have h2 : tubeCoord p 2 = p.1.re / (2 * π) := rfl
  rw [tubePoint, h0, h1, h2]
  refine Prod.ext (congrArg Complex.exp ?_) rfl
  apply Complex.ext <;> simp [-Complex.ofReal_div] <;> field_simp

/-- The tube coordinates are smooth. -/
private theorem contDiff_tubeCoord : ContDiff ℝ ∞ tubeCoord := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (Complex.imCLM.contDiff.comp contDiff_fst).div_const _
  · exact contDiff_snd
  · exact (Complex.reCLM.contDiff.comp contDiff_fst).div_const _

/-- The point with given tube coordinates depends smoothly on them. -/
private theorem contDiff_tubePoint : ContDiff ℝ ∞ tubePoint := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (contDiff_euclidean.1 contDiff_id) i
  exact ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (hp 2)).add
    ((Complex.ofRealCLM.contDiff.comp (hp 0)).mul contDiff_const))).cexp).prodMk (hp 1)

/-- A periodic map does not see which logarithm is taken. -/
private theorem apply_tubeCoord_of_exp_eq {X : Type*} {Ψ : EuclideanSpace ℝ (Fin 3) → X}
    (hper : ∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q) {l l' : ℂ}
    (hl : Complex.exp l = Complex.exp l') (t : ℝ) :
    Ψ (tubeCoord (l, t)) = Ψ (tubeCoord (l', t)) := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 hl
  have : (2 * π) ≠ 0 := by positivity
  rw [← Skein.CoreTube.apply_add_int_smul hper n (tubeCoord (l', t))]
  congr 1
  ext i
  fin_cases i <;> simp [tubeCoord, add_div]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- A smooth embedded closed curve of a regular zero set is the core of a band lying in any given
neighbourhood of it. -/
theorem exists_band_of_curve [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {γ : ℝ → N}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : ∀ t, γ (t + 1) = γ t)
    (hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) ≠ 0) (h0 : ∀ t, h (γ t) = 0)
    (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, s = t + n) {W : Set N} (hW : IsOpen W)
    (hγW : range γ ⊆ W) :
    ∃ a : Band h, (∀ t : ℝ, a.toFun (Circle.exp (2 * π * t)) = γ t) ∧ a.core = range γ ∧
      MapsTo a.toFun {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} W := by
  classical
  have : Nonempty N := ⟨γ 0⟩
  have hC : IsCompact (range γ) := by
    rw [← (show Periodic γ 1 from hper).image_Icc one_pos 0]
    exact isCompact_Icc.image hγ.continuous
  obtain ⟨Φ, X, δ₀, Ω, hc, hCΩ, -, hδ₀⟩ := Canon.exists_isFlowCollar isOpen_univ
    hh.contMDiffOn hC (subset_univ _) (by rintro _ ⟨t, rfl⟩; exact hreg _ (h0 t))
    (by rintro _ ⟨t, rfl⟩; exact h0 t)
  -- the strip along the curve
  set b : ℝ × ℝ → N := fun p => Φ p.2 (γ p.1) with hb'
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b :=
    hc.contMDiff_flow.comp (contDiff_snd.contMDiff.prodMk (hγ.comp contDiff_fst.contMDiff))
  have hb0 : ∀ s, b (s, 0) = γ s := fun s => hc.zero _
  have hheight : ∀ s u, |u| < δ₀ → h (b (s, u)) = u := fun s u hu =>
    (hc.flow_mem (hCΩ (mem_range_self s)) (h0 s) hu).2.1
  have hbinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) b (s, 0)) := fun s => by
    set D : ℝ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) b (s, 0)
    have hev : h ∘ b =ᶠ[𝓝 (s, 0)] Prod.snd := by
      filter_upwards [(continuous_snd.abs.tendsto ((s, 0) : ℝ × ℝ)).eventually_lt_const
        (show |(0 : ℝ)| < δ₀ by simpa using hδ₀)] with p hp
      exact hheight p.1 p.2 hp
    have h1 : ∀ v : ℝ × ℝ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (b (s, 0)) (D v) = v.2 := fun v => by
      have hcomp := mfderiv_comp ((s, 0) : ℝ × ℝ) (hh.mdifferentiableAt (by simp))
        (hb.mdifferentiableAt (by simp))
      rw [hev.mfderiv_eq, mfderiv_eq_fderiv, fderiv_snd] at hcomp
      exact (DFunLike.congr_fun hcomp v).symm
    have h2 : D (1, 0) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ) := by
      have hd : HasFDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
        (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt
      have hcomp := (hb.mdifferentiableAt (by simp) (x := (s, 0))).hasMFDerivAt.comp s
        hd.hasMFDerivAt
      have he : b ∘ (fun t : ℝ => ((t, 0) : ℝ × ℝ)) = γ := funext hb0
      rw [he] at hcomp
      exact (DFunLike.congr_fun hcomp.mfderiv (1 : ℝ)).symm
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv2 : v.2 = 0 := by
      rw [← h1 v, show D v = 0 from hv]
      exact map_zero _
    have hv1 : D v = v.1 • D (1, 0) := by
      rw [← map_smul]
      exact congrArg D (Prod.ext (by simp) (by simpa using hv2))
    rw [show D v = 0 from hv, h2] at hv1
    exact Prod.ext ((smul_eq_zero.1 hv1.symm).resolve_right (hd s)) hv2
  -- the tube
  obtain ⟨Ψ, hΨ, hΨper, hΨb, hΨo⟩ := Skein.CoreTube.exists_preservesAt_axis o
    (by simp) hb (fun s t => by simp only [b, hper]) hbinj
    (fun s => BoundarylessManifold.isInteriorPoint)
  set F : ℂ × ℝ → N := fun p => Ψ (tubeCoord (Complex.log p.1, p.2))
  have hlog : ∀ w₀ : ℂ, w₀ ≠ 0 → ∃ g : ℂ → ℂ, ContDiffAt ℝ ∞ g w₀ ∧ g w₀ = Complex.log w₀ ∧
      ∀ᶠ w in 𝓝 w₀, Complex.exp (g w) = w ∧ w ≠ 0 := fun w₀ hw₀ => by
    refine ⟨fun w => Complex.log (w / w₀) + Complex.log w₀, ?_, by simp [hw₀], ?_⟩
    · exact (ContDiffAt.comp (g := Complex.log) w₀
        ((Complex.contDiffAt_log (n := ∞) (by simp [hw₀])).restrict_scalars ℝ)
        (contDiffAt_id.div_const w₀)).add contDiffAt_const
    · filter_upwards [isOpen_ne.mem_nhds hw₀] with w hw
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero hw hw₀), Complex.exp_log hw₀,
        div_mul_cancel₀ _ hw₀]
      exact ⟨rfl, hw⟩
  have hFloc : ∀ p₀ : ℂ × ℝ, p₀.1 ≠ 0 → ∃ g : ℂ → ℂ, ContDiffAt ℝ ∞ g p₀.1 ∧
      g p₀.1 = Complex.log p₀.1 ∧ (∀ᶠ p in 𝓝 p₀, Complex.exp (g p.1) = p.1) ∧
      F =ᶠ[𝓝 p₀] Ψ ∘ fun p => tubeCoord (g p.1, p.2) := fun p₀ hp₀ => by
    obtain ⟨g, hg, hg0, hge⟩ := hlog p₀.1 hp₀
    have hge' := (continuous_fst.tendsto p₀).eventually hge
    refine ⟨g, hg, hg0, hge'.mono fun p hp => hp.1, hge'.mono fun p hp => ?_⟩
    exact apply_tubeCoord_of_exp_eq hΨper ((Complex.exp_log hp.2).trans hp.1.symm) p.2
  set U : Set (ℂ × ℝ) := {p | p.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage continuous_fst
  have hF : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ F U := fun p₀ hp₀ => by
    obtain ⟨g, hg, -, -, heq⟩ := hFloc p₀ hp₀
    exact ((hΨ.contMDiffAt.comp p₀ ((contDiff_tubeCoord.contDiffAt.comp p₀
      ((hg.comp p₀ contDiffAt_fst).prodMk contDiffAt_snd)).contMDiffAt)).congr_of_eventuallyEq
        heq).contMDiffWithinAt
  -- the axis
  set K : Set (ℂ × ℝ) := sphere (0 : ℂ) 1 ×ˢ {0}
  have hKU : K ⊆ U := fun p hp h0 => by
    have : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 hp.1
    simp [show p.1 = 0 from h0] at this
  have hlogK : ∀ w : ℂ, ‖w‖ = 1 →
      tubeCoord (Complex.log w, 0) = !₂[(Complex.log w).im / (2 * π), 0, 0] := fun w hw => by
    simp [tubeCoord, Complex.log_re, hw]
  have hFK : ∀ w : ℂ, ‖w‖ = 1 → F (w, 0) = γ ((Complex.log w).im / (2 * π)) := fun w hw => by
    rw [show F (w, 0) = Ψ (tubeCoord (Complex.log w, 0)) from rfl, hlogK w hw,
      hΨb _ (by simp), show ((!₂[(Complex.log w).im / (2 * π), 0, 0] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[(Complex.log w).im / (2 * π), 0, 0] : EuclideanSpace ℝ (Fin 3)) 1) =
        ((Complex.log w).im / (2 * π), (0 : ℝ)) from rfl, hb0]
  have hFK0 : ∀ p ∈ K, h (F p) = 0 := fun p hp => by
    rw [show p = (p.1, 0) from Prod.ext rfl hp.2, hFK _ (mem_sphere_zero_iff_norm.1 hp.1), h0]
  have hFinj : InjOn F K := fun p hp q hq hpq => by
    have hp1 := mem_sphere_zero_iff_norm.1 hp.1
    have hq1 := mem_sphere_zero_iff_norm.1 hq.1
    rw [show p = (p.1, 0) from Prod.ext rfl hp.2, show q = (q.1, 0) from Prod.ext rfl hq.2,
      hFK _ hp1, hFK _ hq1] at hpq
    obtain ⟨n, hn⟩ := hinj _ _ hpq
    refine Prod.ext ?_ (hp.2.trans hq.2.symm)
    have hpi : (2 * π) ≠ 0 := by positivity
    field_simp at hn
    have he : Complex.log p.1 = Complex.log q.1 + n * (2 * π * Complex.I) := by
      apply Complex.ext
      · simp [Complex.log_re, hp1, hq1]
      · simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat]
        linarith
    rw [← Complex.exp_log (hKU hp), ← Complex.exp_log (hKU hq), he, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hlocΨ : ∀ s : ℝ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ !₂[s, 0, 0] := fun s => by
    obtain ⟨A, hA, -⟩ := hΨo s
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hΨ.contMDiffAt) ?_
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) Ψ !₂[s, 0, 0]) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective
  have hFleft : ∀ p ∈ K, ∃ L : N → ℂ × ℝ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ L (F p) ∧ ∀ᶠ q in 𝓝 p, L (F q) = q := fun p hp => by
    obtain ⟨g, hg, hg0, hge, heq⟩ := hFloc p (hKU hp)
    obtain ⟨d, hdp, hdΨ⟩ := hlocΨ ((Complex.log p.1).im / (2 * π))
    have hcoord : tubeCoord (g p.1, p.2) ∈ d.source := by
      rw [hg0, show p.2 = 0 from hp.2, hlogK _ (mem_sphere_zero_iff_norm.1 hp.1)]
      exact hdp
    have hFp : F p = d (tubeCoord (g p.1, p.2)) := heq.self_of_nhds.trans (hdΨ hcoord)
    refine ⟨tubePoint ∘ d.symm, ?_, ?_⟩
    · rw [hFp]
      exact (contDiff_tubePoint.contMDiff.contMDiffAt).comp _
        (d.symm.contMDiffOn.contMDiffAt (d.open_target.mem_nhds (d.map_source' hcoord)))
    · have hct : ContinuousAt (fun q : ℂ × ℝ => tubeCoord (g q.1, q.2)) p :=
        contDiff_tubeCoord.continuous.continuousAt.comp
          ((hg.continuousAt.comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt)
      filter_upwards [heq, hge, hct.eventually_mem (d.open_source.mem_nhds hcoord)]
        with q hq hqe hqd
      rw [comp_apply, hq, comp_apply, hdΨ hqd]
      show tubePoint (d.toPartialEquiv.symm (d.toPartialEquiv _)) = q
      rw [d.toPartialEquiv.left_inv hqd, tubePoint_tubeCoord, hqe]
  have hKc : IsCompact K := (isCompact_sphere (0 : ℂ) 1).prod isCompact_singleton
  have hdim : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  obtain ⟨β, hKβ, hβU, hβF, -, hβs⟩ := Canon.exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) hdim hKc hU hKU hF hFinj hFleft
  -- straightening the height
  set Θ : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, h (F p))
  have hΘK : ∀ p ∈ K, Θ p = p := fun p hp =>
    Prod.ext rfl ((hFK0 p hp).trans (show p.2 = 0 from hp.2).symm)
  have hhF : ContDiffOn ℝ ∞ (fun p => h (F p)) U :=
    (hh.comp_contMDiffOn hF).contDiffOn
  have hΘ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ Θ U :=
    (contDiff_fst.contDiffOn.prodMk hhF).contMDiffOn
  have hΘleft : ∀ p ∈ K, ∃ L : ℂ × ℝ → ℂ × ℝ,
      ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ L (Θ p) ∧ ∀ᶠ q in 𝓝 p, L (Θ q) = q := fun p hp => by
    have hat : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ Θ q :=
      eventually_of_mem (hU.mem_nhds (hKU hp)) fun q hq => hΘ.contMDiffAt (hU.mem_nhds hq)
    have hd1 : DifferentiableAt ℝ (fun q => h (F q)) p :=
      (hhF.contDiffAt (hU.mem_nhds (hKU hp))).differentiableAt (by simp)
    -- the height grows at unit speed along the axis of heights
    have hone : fderiv ℝ (fun q => h (F q)) p (0, 1) = 1 := by
      have hline : HasDerivAt (fun t : ℝ => ((p.1, t) : ℂ × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have hp' : p = (p.1, 0) := Prod.ext rfl hp.2
      have hcomp := hd1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hp'
      refine hcomp.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [(continuous_abs.tendsto (0 : ℝ)).eventually_lt_const
        (show |(0 : ℝ)| < δ₀ by simpa using hδ₀)] with t ht
      have hq : tubeCoord (Complex.log p.1, t) 2 = 0 := by
        simp [tubeCoord, Complex.log_re, mem_sphere_zero_iff_norm.1 hp.1]
      show h (Ψ (tubeCoord (Complex.log p.1, t))) = t
      rw [hΨb _ hq]
      exact hheight _ t ht
    set A : ℂ × ℝ →L[ℝ] ℝ := fderiv ℝ (fun q => h (F q)) p
    have hi : Injective ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod A) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
      have hv' : v = v.2 • ((0 : ℂ), (1 : ℝ)) := Prod.ext (by simpa using hv1) (by simp)
      have : v.2 = 0 := by
        have h3 : A v = 0 := hv2
        rwa [hv', map_smul, hone, smul_eq_mul, mul_one] at h3
      exact Prod.ext hv1 this
    have hbij : Bijective (fderiv ℝ Θ p) := by
      rw [DifferentiableAt.fderiv_prodMk differentiableAt_fst hd1, fderiv_fst]
      exact ⟨hi, LinearMap.injective_iff_surjective.1
        (show Injective ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod A).toLinearMap from hi)⟩
    obtain ⟨d, hdp, hdΘ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ × ℝ)) (x := p)) hat
      (by rw [mfderiv_eq_fderiv]; exact hbij)
    refine ⟨d.symm, ?_, ?_⟩
    · rw [hdΘ hdp]
      exact d.symm.contMDiffOn.contMDiffAt (d.open_target.mem_nhds (d.map_source' hdp))
    · filter_upwards [d.open_source.mem_nhds hdp] with q hq
      rw [hdΘ hq]
      exact d.left_inv' hq
  obtain ⟨θ, hKθ, hθβ, hθΘ, -, hθs⟩ := Canon.exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓘(ℝ, ℂ × ℝ)) rfl hKc β.open_source hKβ (hΘ.mono hβU)
    (fun p hp q hq hpq => by rwa [hΘK p hp, hΘK q hq] at hpq) hΘleft
  -- the surface in the new coordinates
  set f : ℂ → N := fun z => β (θ.symm (z, 0))
  set ι : ℂ → ℂ × ℝ := fun z => (z, 0)
  have hι : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  set V₀ : Set ℂ := ι ⁻¹' θ.target
  have hV₀ : IsOpen V₀ := θ.open_target.preimage hι.continuous
  have hin : ∀ z ∈ V₀, θ.symm (ι z) ∈ θ.source ∧ θ.symm (ι z) ∈ β.source := fun z hz =>
    ⟨θ.map_target hz, hθβ (θ.map_target hz)⟩
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f V₀ := by
    refine (hF.mono subset_rfl).comp ((hθs.comp hι.contMDiff.contMDiffOn fun z hz => hz))
      (fun z hz => hβU (hin z hz).2) |>.congr fun z _ => ?_
    exact congrFun hβF _
  set V : Set ℂ := V₀ ∩ f ⁻¹' W
  have hsph : ∀ z : ℂ, ‖z‖ = 1 → z ∈ V₀ ∧ f z = γ ((Complex.log z).im / (2 * π)) := fun z hz => by
    have hzK : ((z, 0) : ℂ × ℝ) ∈ K := ⟨mem_sphere_zero_iff_norm.2 hz, rfl⟩
    have hθz : θ (z, 0) = (z, 0) := by rw [hθΘ, hΘK _ hzK]
    refine ⟨?_, ?_⟩
    · have h1 := θ.map_source (hKθ hzK)
      rw [hθz] at h1
      exact h1
    · show β (θ.symm (z, 0)) = _
      conv_lhs => rw [← hθz, θ.left_inv (hKθ hzK)]
      rw [congrFun hβF, hFK z hz]
  obtain ⟨a, ha, haV⟩ := Band.exists_of_nhds (h := h) (f := f) (W := V)
    (hf.continuousOn.isOpen_inter_preimage hV₀ hW)
    (fun z hz => by
      obtain ⟨h1, h2⟩ := hsph z (mem_sphere_zero_iff_norm.1 hz)
      exact ⟨h1, show f z ∈ W from h2 ▸ hγW (mem_range_self _)⟩)
    (hf.mono inter_subset_left)
    (fun z hz w hw hzw => by
      have h1 := β.injOn (hin z hz.1).2 (hin w hw.1).2 hzw
      exact congrArg Prod.fst (θ.symm.injOn hz.1 hw.1 h1))
    (fun z hz => by
      refine ⟨fun y => (Θ (β.symm y)).1, ?_, ?_⟩
      · show ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (Prod.fst ∘ β.symm) (f z)
        exact contDiff_fst.contMDiff.contMDiffAt.comp _
          (hβs.contMDiffAt (β.open_target.mem_nhds (β.map_source (hin z hz.1).2)))
      · filter_upwards [hV₀.mem_nhds hz.1] with v hv
        show (β.symm (β (θ.symm (ι v)))).1 = v
        rw [β.left_inv (hin v hv).2]
        have h1 := θ.right_inv hv
        rw [hθΘ] at h1
        exact congrArg Prod.fst h1)
    (fun z hz => by
      have h1 := θ.right_inv hz.1
      rw [hθΘ] at h1
      show h (β (θ.symm (ι z))) = 0
      rw [congrFun hβF]
      exact congrArg Prod.snd h1)
  have hpar : ∀ t : ℝ, a.toFun (Circle.exp (2 * π * t)) = γ t := fun t => by
    set z : ℂ := (Circle.exp (2 * π * t) : ℂ)
    rw [ha (mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)), (hsph z (Circle.norm_coe _)).2]
    have he : Complex.exp (Complex.log z) = Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
      rw [Complex.exp_log (norm_ne_zero_iff.1 (by simp [z])), show z = _ from Circle.coe_exp _]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hpi : (2 * π) ≠ 0 := by positivity
    have him := congrArg Complex.im hn
    simp at him
    rw [show (Complex.log z).im / (2 * π) = t + n by rw [him]; field_simp]
    simpa using (show Periodic γ 1 from hper).int_mul n t
  refine ⟨a, hpar, ?_, fun z hz => ?_⟩
  · refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      rw [ha hz, (hsph z (mem_sphere_zero_iff_norm.1 hz)).2]
      exact mem_range_self _
    · rintro ⟨t, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), hpar t⟩
  · obtain ⟨w, hw, e⟩ := haV hz
    exact e ▸ hw.2

namespace Band

/-- A band pushed along its annulus to radius `c`: a band inside the annulus, off the core when
`c ≠ 1`, with the circle of radius `c` as core and a freely homotopic loop. -/
theorem exists_pushed (a : Band h) {c : ℝ} (hc : c ∈ Ioo (1 / 2 : ℝ) 2) :
    ∃ b : Band h, (∀ z : ℂ, ‖z‖ = 1 → b.toFun z = a.toFun (c • z)) ∧
      MapsTo b.toFun {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}
        (a.toFun '' {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}) ∧
      (c ≠ 1 → Disjoint (b.toFun '' {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}) a.core) ∧
      a.loop.Homotopic b.loop := by
  classical
  have hc0 : 0 < c := by linarith [hc.1]
  set A : Set ℂ := {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}
  have hn : ∀ z : ℂ, ‖c • z‖ = c * ‖z‖ := fun z => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
  set V : Set ℂ := {z | c • z ∈ A ∧ (c ≠ 1 → ‖c • z‖ ≠ 1)}
  have hV : IsOpen V := by
    have h1 : Continuous fun z : ℂ => ‖c • z‖ := (continuous_const_smul c).norm
    refine (isOpen_Ioo.preimage h1).inter ?_
    by_cases hc1 : c = 1
    · show IsOpen {z : ℂ | c ≠ 1 → ‖c • z‖ ≠ 1}
      simp [hc1]
    · show IsOpen {z : ℂ | c ≠ 1 → ‖c • z‖ ≠ 1}
      have he : {z : ℂ | c ≠ 1 → ‖c • z‖ ≠ 1} = (fun z => ‖c • z‖) ⁻¹' {1}ᶜ :=
        Set.ext fun z => ⟨fun h => h hc1, fun h _ => h⟩
      rw [he]
      exact isOpen_compl_singleton.preimage h1
  obtain ⟨b, hb, hbV⟩ := exists_of_nhds (h := h) (f := fun z => a.toFun (c • z)) hV
    (fun z hz => by
      have h1 : ‖c • z‖ = c := by rw [hn, mem_sphere_zero_iff_norm.1 hz, mul_one]
      exact ⟨show ‖c • z‖ ∈ Ioo _ _ from h1.symm ▸ hc, fun h => h1.symm ▸ h⟩)
    (a.contMDiffOn.comp ((contDiff_id.const_smul c).contMDiff.contMDiffOn) fun z hz => hz.1)
    (fun z hz w hw hzw => smul_right_injective ℂ hc0.ne' (a.injOn hz.1 hw.1 hzw))
    (fun z hz => by
      obtain ⟨P, hP, hPa⟩ := a.exists_leftInverse _ hz.1
      refine ⟨fun x => c⁻¹ • P x,
        ((contDiff_id.const_smul c⁻¹).contMDiff.contMDiffAt).comp _ hP, ?_⟩
      filter_upwards [((continuous_const_smul c).tendsto z).eventually hPa] with v hv
      rw [hv, inv_smul_smul₀ hc0.ne'])
    fun z hz => a.map_eq_zero _ hz.1
  have hbs : ∀ z : ℂ, ‖z‖ = 1 → b.toFun z = a.toFun (c • z) := fun z hz =>
    hb (mem_sphere_zero_iff_norm.2 hz)
  refine ⟨b, hbs, fun z hz => ?_, fun hc1 => ?_, ?_⟩
  · obtain ⟨w, hw, e⟩ := hbV hz
    exact ⟨c • w, hw.1, e⟩
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨u, hu, hua⟩
    obtain ⟨w, hw, e⟩ := hbV hz
    rw [← e] at hua
    have hu1 := mem_sphere_zero_iff_norm.1 hu
    exact hw.2 hc1 (a.injOn (norm_mem hu1) hw.1 hua ▸ hu1)
  · have hmem : ∀ p : unitInterval × Circle, (1 + (p.1 : ℝ) * (c - 1)) • (p.2 : ℂ) ∈ A :=
        fun p => by
      have h1 := p.1.2.1
      have h2 := p.1.2.2
      show _ ∈ Ioo _ _
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_pos (by nlinarith [hc.1])]
      constructor <;> nlinarith [hc.1, hc.2]
    refine ⟨⟨⟨fun p => ⟨a.toFun ((1 + (p.1 : ℝ) * (c - 1)) • (p.2 : ℂ)), a.map_eq_zero _ (hmem p)⟩,
      (a.contMDiffOn.continuousOn.comp_continuous (by fun_prop) hmem).subtype_mk _⟩,
      fun u => ?_, fun u => ?_⟩⟩
    · refine Subtype.ext ?_
      show a.toFun ((1 + (0 : ℝ) * (c - 1)) • (u : ℂ)) = a.toFun u
      rw [zero_mul, add_zero, one_smul]
    · refine Subtype.ext ?_
      show a.toFun ((1 + (1 : ℝ) * (c - 1)) • (u : ℂ)) = b.toFun u
      rw [one_mul, add_sub_cancel, hbs _ (Circle.norm_coe u)]

/-- A band is null in a set containing the surface when its loop is null-homotopic there. -/
theorem isNullIn_iff_nullhomotopic (a : Band h) {A : Set N} (hA : {x | h x = 0} ⊆ A) :
    a.IsNullIn A ↔ ((⟨inclusion hA, continuous_inclusion hA⟩ :
      C({x // h x = 0}, A)).comp a.loop).Nullhomotopic := by
  classical
  rw [Circle.nullhomotopic_iff_exists_extension_closedBall]
  constructor
  · rintro ⟨F, hF, hFA, hFa⟩
    refine ⟨⟨fun z => ⟨F z, hFA z.2⟩, (hF.comp_continuous continuous_subtype_val fun z => z.2)
      |>.subtype_mk _⟩, fun u => Subtype.ext ?_⟩
    exact hFa (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))
  · rintro ⟨g, hg⟩
    refine ⟨fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then (g ⟨z, hz⟩ : N) else a.toFun z,
      ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp g.continuous).congr fun z => ?_
      simp [Set.domRestrict, z.2]
    · simp only [dif_pos hz]
      exact (g ⟨z, hz⟩).2
    · simp only [dif_pos (sphere_subset_closedBall hz)]
      exact congrArg Subtype.val (hg ⟨z, hz⟩)

end Band

end WaldhausenSphere
