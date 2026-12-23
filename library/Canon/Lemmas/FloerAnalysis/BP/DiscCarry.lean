/-
Carrying one disc of a surface to another inside a connected open set.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCircles

/-!
# Carrying discs

In a connected open set of a surface a point is pushed to any other by an orientation preserving
diffeomorphism supported in the set, a disc is carried to its round shrinkings, and so any disc
inside the set is carried to any other.

## Main results

* `FloerAnalysis.BP.exists_disc_within`: discs about a point in any of its neighbourhoods.
* `FloerAnalysis.BP.exists_diffeomorph_shrink`: a disc is carried to its shrinkings.
* `FloerAnalysis.BP.exists_diffeomorph_carrying_disc`: one disc is carried to another.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- The derivative of a composite of maps between surfaces has positive determinant when both
have. -/
theorem det_mfderiv_comp_pos {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [TopologicalSpace S''] [ChartedSpace ℂ S'']
    {f : S → S'} {g : S' → S''} {x : S} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x))
    (hf' : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det)
    (hg' : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x) : ℂ →L[ℝ] ℂ).det) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ f) x : ℂ →L[ℝ] ℂ).det := by
  have h := mfderiv_comp x hg hf
  calc 0 < _ * _ := mul_pos hg' hf'
    _ = ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x) : ℂ →L[ℝ] ℂ).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ)).det := (det_comp _ _).symm
    _ = _ := congrArg ContinuousLinearMap.det h.symm

/-- The inverse of an orientation-preserving diffeomorphism preserves orientation. -/
theorem det_mfderiv_symm_pos {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S']
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) (y : S') :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm y : ℂ →L[ℝ] ℂ).det := by
  have hid : (e : S → S') ∘ e.symm = id := funext e.apply_symm_apply
  have h := mfderiv_comp y (e.contMDiff.mdifferentiable (by simp) (e.symm y))
    (e.symm.contMDiff.mdifferentiable (by simp) y)
  rw [hid, mfderiv_id] at h
  have h1 : (ContinuousLinearMap.id ℝ ℂ).det =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm y) : ℂ →L[ℝ] ℂ).det *
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm y : ℂ →L[ℝ] ℂ).det :=
    (congrArg ContinuousLinearMap.det h).trans (det_comp _ _)
  rw [show (ContinuousLinearMap.id ℝ ℂ).det = 1 by simp [ContinuousLinearMap.det]] at h1
  exact pos_of_mul_pos_right (h1 ▸ one_pos) (he _).le

/-- A map with injective complex derivative has positive real Jacobian determinant. -/
theorem det_mfderiv_pos_of_complex {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] {f : S → S'} {x : S}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) (hinj : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) f x)) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := by
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f x
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x f) L (range 𝓘(ℂ))
      (extChartAt 𝓘(ℂ) x x) := hf.hasMFDerivAt.2
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (L.restrictScalars ℝ) :=
    ⟨hf.continuousAt, h2.restrictScalars ℝ⟩
  have hne : L 1 ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) ((show Injective L from hinj) (h.trans (map_zero L).symm))
  refine lt_of_lt_of_eq (b := (L.restrictScalars ℝ).det) ?_
    (congrArg ContinuousLinearMap.det h3.mfderiv).symm
  rw [det_eq_im_conj_mul]
  have hI : L Complex.I = Complex.I * L 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [ContinuousLinearMap.coe_restrictScalars', hI]
  have : 0 < Complex.normSq (L 1) := Complex.normSq_pos.2 hne
  simp only [Complex.normSq_apply] at this
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im]
  linarith

/-- The chart of a Riemann surface, read backwards, has positive real Jacobian determinant. -/
theorem det_mfderiv_chartAt_symm_pos {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] (x : S) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x).symm z : ℂ →L[ℝ] ℂ).det :=
  det_mfderiv_pos_of_complex ((mdifferentiable_chart x).mdifferentiableAt_symm hz)
    ((mdifferentiable_chart x).symm.mfderiv_injective hz)

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- **Discs exist** about every point, inside any of its neighbourhoods. -/
theorem exists_disc_within [IsManifold 𝓘(ℂ) ω S] (p : S) {W : Set S} (hW : W ∈ 𝓝 p) :
    ∃ ψ O, IsDisc ψ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧ ψ 0 = p ∧ ψ '' closedBall (0 : ℂ) 2 ⊆ W := by
  set κ := chartAt ℂ p
  have hs : p ∈ κ.source := mem_chart_source ℂ p
  have hmem : κ.target ∩ κ.symm ⁻¹' W ∈ 𝓝 (κ p) :=
    inter_mem (κ.open_target.mem_nhds (κ.map_source hs))
      ((κ.continuousAt_symm (κ.map_source hs)).preimage_mem_nhds (by rw [κ.left_inv hs]; exact hW))
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 hmem
  set ε : ℝ := ρ / 4
  have hε : 0 < ε := by positivity
  set θ : ℂ → ℂ := fun z => κ p + ε • z
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.add (contDiff_id.const_smul ε)
  have hθsub : ∀ z ∈ closedBall (0 : ℂ) 2, θ z ∈ ball (κ p) ρ := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, show θ z - κ p = ε • z by simp [θ], norm_smul,
      Real.norm_of_nonneg hε.le]
    have : ε * ‖z‖ ≤ ε * 2 := by gcongr
    linarith [show ε * 4 = ρ by simp [ε]]
  refine ⟨κ.symm ∘ θ, θ ⁻¹' κ.target, ⟨κ.open_target.preimage hθ.continuous,
    contMDiffOn_chart_symm.comp hθ.contMDiff.contMDiffOn fun _ hz => hz,
    κ.symm.injOn.comp (fun a _ b _ h => smul_right_injective ℂ hε.ne' (add_left_cancel h))
      fun _ hz => hz,
    fun z hz => ?_⟩, fun z hz => (hρsub (hθsub z hz)).1, by simp [θ, κ.left_inv hs], ?_⟩
  · refine det_mfderiv_comp_pos (hθ.contMDiff.mdifferentiableAt (by simp))
      ((contMDiffOn_chart_symm.contMDiffAt (κ.open_target.mem_nhds hz)).mdifferentiableAt
        (n := ∞) (by simp)) ?_ (det_mfderiv_chartAt_symm_pos p hz)
    have hd : fderiv ℝ θ z = ε • ContinuousLinearMap.id ℝ ℂ :=
      (((hasFDerivAt_id z).const_smul ε).const_add (κ p)).fderiv
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det
      (mfderiv_eq_fderiv.trans hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ z = _)).symm
    show 0 < (ε • ContinuousLinearMap.id ℝ ℂ).det
    rw [det_eq_im_conj_mul]
    simp [hε]
  · rintro _ ⟨z, hz, rfl⟩
    exact (hρsub (hθsub z hz)).2

variable [T2Space S] {U : Set S}

/-- Two points are joined by a push when an orientation preserving diffeomorphism that fixes the
complement of `U` carries the first to the second. -/
def IsPushed (U : Set S) (x y : S) : Prop :=
  ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
    (∀ q, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e q : ℂ →L[ℝ] ℂ).det) ∧ (∀ q ∉ U, e q = q) ∧ e x = y

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] in
/-- Pushes compose. -/
theorem IsPushed.trans {x y z : S} (h : IsPushed U x y) (h' : IsPushed U y z) :
    IsPushed U x z := by
  obtain ⟨e, he, hfix, hxy⟩ := h
  obtain ⟨e', he', hfix', hyz⟩ := h'
  refine ⟨e.trans e', fun q => det_mfderiv_comp_pos (f := e) (g := e')
    (e.contMDiff.mdifferentiable (by simp) q) (e'.contMDiff.mdifferentiable (by simp) _)
    (he q) (he' _), fun q hq => ?_, by simp [hxy, hyz]⟩
  show e' (e q) = q
  rw [hfix q hq, hfix' q hq]

omit [T2Space S] in
/-- Pushes can be run backwards. -/
theorem IsPushed.symm {x y : S} (h : IsPushed U x y) : IsPushed U y x := by
  obtain ⟨e, he, hfix, hxy⟩ := h
  refine ⟨e.symm, det_mfderiv_symm_pos e he, fun q hq => ?_, by simp [← hxy]⟩
  conv_lhs => rw [← hfix q hq]
  exact e.symm_apply_apply q

/-- A point of a connected open set is pushed to any other inside the set. -/
theorem exists_diffeomorph_push [IsManifold 𝓘(ℂ) ω S] (hU : IsOpen U) (hc : IsPreconnected U)
    {x y : S} (hx : x ∈ U) (hy : y ∈ U) : IsPushed U x y := by
  refine hc.induction₂ (IsPushed U) (fun a ha => ?_) (fun _ _ _ _ _ _ => IsPushed.trans)
    (fun _ _ _ _ => IsPushed.symm) hx hy
  obtain ⟨ψ, O, hψ, hO, rfl, hsub⟩ := exists_disc_within a (hU.mem_nhds ha)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hψ.isOpen_image isOpen_ball
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)).trans hO)).mem_nhds
      (mem_image_of_mem ψ (mem_ball_self one_pos)))] with b hb
  obtain ⟨v, hv, rfl⟩ := hb
  rw [mem_ball_zero_iff] at hv
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (f := fun s (z : ℂ) => z + s • v) (W := univ) (V := ∅) (isCompact_singleton (x := (0 : ℂ)))
    isOpen_univ (subset_univ _)
    (contDiff_snd.add (contDiff_fst.smul contDiff_const)).contDiffOn (fun z _ => by simp)
    (isOpen_ball (x := (0 : ℂ)) (ε := 2)) isOpen_empty (fun s z hz => hz.1.elim)
    (fun s _ => injOn_singleton _ _)
    (fun s _ z _ => by
      rw [fderiv_add_const, fderiv_fun_id]
      exact bijective_id)
    (fun s hs z hz => Or.inl (by
      rw [mem_singleton_iff.1 hz, mem_ball_zero_iff, zero_add, norm_smul,
        Real.norm_of_nonneg hs.1]
      nlinarith [norm_nonneg v, hs.2]))
  obtain ⟨e, he, heψ, hfix⟩ :=
    exists_diffeomorph_of_supportedFamily hψ (ball_subset_closedBall.trans hO) hΘ
  refine ⟨e, he, fun q hq => hfix q fun hq' => hq (hsub (image_mono ball_subset_closedBall hq')),
    ?_⟩
  rw [heψ 0 (hO (mem_closedBall_self zero_le_two)),
    (eventually_nhdsSet_iff_forall.1 hev 0 rfl).self_of_nhds 1, hτ1]
  simp

/-- A disc inside an open set is carried to its round shrinkings by a diffeomorphism supported
in the set. -/
theorem exists_diffeomorph_shrink {ψ : ℂ → S} {O : Set ℂ} (h : IsDisc ψ O) (hU : IsOpen U)
    {R : ℝ} (hR : 0 ≤ R) (hO : closedBall (0 : ℂ) R ⊆ O)
    (hsub : ψ '' closedBall (0 : ℂ) R ⊆ U) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ q, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e q : ℂ →L[ℝ] ℂ).det) ∧ (∀ q ∉ U, e q = q) ∧
        ∀ z ∈ closedBall (0 : ℂ) R, e (ψ z) = ψ (ε • z) := by
  set V : Set ℂ := O ∩ ψ ⁻¹' U
  have hV : IsOpen V := h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hU
  have hKV : closedBall (0 : ℂ) R ⊆ V := fun z hz => ⟨hO hz, hsub (mem_image_of_mem ψ hz)⟩
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : ℂ) R).exists_cthickening_subset_open hV hKV
  rw [cthickening_closedBall hδ.le hR] at hδV
  have hball : ball (0 : ℂ) (δ + R) ⊆ V := ball_subset_closedBall.trans hδV
  set r : ℝ → ℝ := fun s => 1 - Real.smoothTransition s * (1 - ε) with hr
  have hr01 : ∀ s, 0 < r s ∧ r s ≤ 1 := fun s => by
    have h2 := mul_le_of_le_one_left (sub_nonneg.2 h1) (Real.smoothTransition.le_one s)
    have h3 := mul_nonneg (Real.smoothTransition.nonneg s) (sub_nonneg.2 h1)
    constructor <;> simp only [hr] <;> linarith
  have hrc : ContDiff ℝ ∞ r :=
    contDiff_const.sub (Real.smoothTransition.contDiff.mul contDiff_const)
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (f := fun s (y : ℂ) => r s • y) (W := univ) (V := ∅) (isCompact_closedBall (0 : ℂ) R)
    isOpen_univ (subset_univ _)
    ((hrc.comp contDiff_fst).smul contDiff_snd).contDiffOn
    (fun y _ => by simp [hr, Real.smoothTransition.zero]) (isOpen_ball (x := (0 : ℂ)) (ε := δ + R))
    isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ => (smul_right_injective ℂ (hr01 s).1.ne').injOn)
    (fun s _ y _ => by
      have hd : fderiv ℝ (fun y : ℂ => r s • y) y = r s • ContinuousLinearMap.id ℝ ℂ :=
        ((hasFDerivAt_id y).const_smul (r s)).fderiv
      rw [hd]
      exact bijective_of_det_ne_zero (by simp [ContinuousLinearMap.det, (hr01 s).1.ne']))
    (fun s _ y hy => Or.inl (by
      rw [mem_closedBall_zero_iff] at hy
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr01 s).1.le]
      nlinarith [norm_nonneg y, (hr01 s).2]))
  obtain ⟨e, he, heψ, hfix⟩ :=
    exists_diffeomorph_of_supportedFamily h (fun z hz => (hball hz).1) hΘ
  refine ⟨e, he, fun q hq => hfix q ?_, fun z hz => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact hq (hball hz).2
  · rw [heψ z (hO hz), (eventually_nhdsSet_iff_forall.1 hev z hz).self_of_nhds 1, hτ1]
    simp [hr, Real.smoothTransition.one]

/-- **One disc is carried to another.**  Two closed unit discs in a connected open set are carried
one to the other by an orientation preserving diffeomorphism supported in the set. -/
theorem exists_diffeomorph_carrying_disc [IsManifold 𝓘(ℂ) ω S] (hU : IsOpen U)
    (hc : IsPreconnected U) {ψ ψ' : ℂ → S} {O O' : Set ℂ} (h : IsDisc ψ O) (h' : IsDisc ψ' O')
    (hO : closedBall (0 : ℂ) 1 ⊆ O) (hO' : closedBall (0 : ℂ) 1 ⊆ O')
    (hsub : ψ '' closedBall (0 : ℂ) 1 ⊆ U) (hsub' : ψ' '' closedBall (0 : ℂ) 1 ⊆ U) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ q, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e q : ℂ →L[ℝ] ℂ).det) ∧ (∀ q ∉ U, e q = q) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, e (ψ z) = ψ' z := by
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨π, hπ, hπfix, hπ0⟩ := exists_diffeomorph_push hU hc (hsub (mem_image_of_mem ψ h00))
    (hsub' (mem_image_of_mem ψ' h00))
  have hπψ : IsDisc (π ∘ ψ) O := ⟨h.isOpen, π.contMDiff.comp_contMDiffOn h.contMDiffOn,
    fun a ha b hb e => h.injOn ha hb (π.injective e), fun z hz =>
      det_mfderiv_comp_pos (h.mdifferentiableAt hz) (π.contMDiff.mdifferentiable (by simp) _)
        (h.det_pos z hz) (hπ _)⟩
  obtain ⟨χ, hχ, hχfix, hev⟩ := exists_diffeomorph_eventuallyEq_disc hπψ h'
    (hO h00) (hO' h00) hπ0 hU (hsub' (mem_image_of_mem ψ' h00))
  obtain ⟨δ, hδ, hδχ⟩ := Metric.eventually_nhds_iff.1 hev
  set ε : ℝ := min 1 (δ / 2)
  have h0 : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨s, hs, hsfix, hsψ⟩ :=
    exists_diffeomorph_shrink h hU zero_le_one hO hsub h0 (min_le_left _ _)
  obtain ⟨s', hs', hsfix', hsψ'⟩ :=
    exists_diffeomorph_shrink h' hU zero_le_one hO' hsub' h0 (min_le_left _ _)
  refine ⟨((s.trans π).trans χ).trans s'.symm, fun q => ?_, fun q hq => ?_, fun z hz => ?_⟩
  · have hd : ∀ (f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S), MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f := fun f =>
      f.contMDiff.mdifferentiable (by simp)
    exact det_mfderiv_comp_pos (f := ((s.trans π).trans χ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S))
      (g := s'.symm) (hd _ q) (hd _ _)
      (det_mfderiv_comp_pos (f := (s.trans π : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)) (g := χ) (hd _ q)
        (hd _ _) (det_mfderiv_comp_pos (f := s) (g := π) (hd _ q) (hd _ _) (hs q) (hπ _)) (hχ _))
      (det_mfderiv_symm_pos s' hs' _)
  · show s'.symm (χ (π (s q))) = q
    rw [hsfix q hq, hπfix q hq, hχfix q hq]
    conv_lhs => rw [← hsfix' q hq]
    exact s'.symm_apply_apply q
  · show s'.symm (χ (π (s (ψ z)))) = ψ' z
    have hε : dist (ε • z) 0 < δ := by
      rw [mem_closedBall_zero_iff] at hz
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg h0.le]
      nlinarith [min_le_right (1 : ℝ) (δ / 2), norm_nonneg z]
    rw [hsψ z hz, show χ (π (ψ (ε • z))) = ψ' (ε • z) from hδχ hε, ← hsψ' z hz]
    exact s'.symm_apply_apply _

end

end FloerAnalysis.BP

end
