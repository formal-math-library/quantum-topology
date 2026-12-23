/-
Tangent vectors of an embedded surface read in a trivialisation and against a spinor.
-/
import Canon.Lemmas.FloerAnalysis.IND.Field
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceSign
import Canon.Lemmas.FloerAnalysis.SpinClass.DiscTurning

/-!
# The tangent plane of a surface in a trivialisation

A tangent vector of a surface in a trivialised three-manifold is a vector of `ℝ × ℂ`.  Against a
spinor of a transverse field its normal coordinate is a linear isomorphism of the tangent plane,
of the sign of the field at the surface.  Hence tangent vectors with continuous images or normal
coordinates have continuous components in charts, and along a loop they turn against a field of
normal coordinate `1` as often as their normal coordinates, up to that sign.

## Main results

* `FloerAnalysis.SpinPairing.normal_det_pos`: the orientation of the normal coordinate.
* `FloerAnalysis.SpinPairing.continuousOn_component_of_surfaceVel`,
  `FloerAnalysis.SpinPairing.continuousOn_component_of_normal`: continuity of tangent solutions.
* `FloerAnalysis.SpinPairing.winds_div_of_normal`: turns against a field given by a lift.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric PoleDegree EulerVect FloerAnalysis.SpinClass ComplexConjugate

noncomputable section

namespace FloerAnalysis.SpinPairing

/-- **Turns through a family of linear maps.** -/
theorem winds_linear_family {Φ : ℝ → ℂ → ℂ} (hadd : ∀ θ x y, Φ θ (x + y) = Φ θ x + Φ θ y)
    (hsmul : ∀ θ (r : ℝ) x, Φ θ (r • x) = r • Φ θ x)
    (hΦ : ∀ v, Continuous fun θ => Φ θ v) (hΦp : ∀ v, Periodic (fun θ => Φ θ v) (2 * π))
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hdet : ∀ θ, 0 < (τ : ℝ) * (conj (Φ θ 1) * Φ θ Complex.I).im)
    {c : ℝ → ℂ} {k m : ℤ} (hk : Winds (fun θ => Φ θ 1) k) (hm : Winds c m)
    (hcp : Periodic c (2 * π)) : Winds (fun θ => Φ θ (c θ)) (k + τ * m) := by
  have hm' := hm
  obtain ⟨l, hl, hle, -⟩ := hm'
  have hcc : Continuous c := (hl.cexp.congr hle : Continuous c)
  have hc0 : ∀ θ, c θ ≠ 0 := fun θ => hle θ ▸ Complex.exp_ne_zero _
  have ha : ∀ θ, Φ θ 1 ≠ 0 := fun θ e => by simpa [e] using hdet θ
  have hΦeq : ∀ θ x, Φ θ x = (x.re : ℂ) * Φ θ 1 + (x.im : ℂ) * Φ θ Complex.I := fun θ x => by
    conv_lhs => rw [show x = x.re • (1 : ℂ) + x.im • Complex.I by simp, hadd, hsmul, hsmul]
    rw [Complex.real_smul, Complex.real_smul]
  set b : ℝ → ℂ := fun θ => Φ θ Complex.I / Φ θ 1 with hb
  have hbτ : ∀ θ, 0 < (τ : ℝ) * (b θ).im := fun θ => by
    have hn := Complex.normSq_pos.2 (ha θ)
    have e : (b θ).im = (conj (Φ θ 1) * Φ θ Complex.I).im / Complex.normSq (Φ θ 1) := by
      simp [hb, Complex.div_im, Complex.mul_im]
      ring
    rw [e, ← mul_div_assoc]
    exact div_pos (hdet θ) hn
  have hbc : Continuous b := (hΦ _).div₀ (hΦ _) ha
  have hττ : (τ : ℝ) * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have h0 : Winds (fun θ => ((c θ).re : ℂ) + ((c θ).im : ℂ) * ((τ : ℝ) * Complex.I)) (τ * m) := by
    rcases hτ with rfl | rfl
    · simpa using hm
    · have h := hm.conj
      rw [neg_one_mul]
      refine (congrArg (Winds · (-m)) (funext fun θ => ?_)).mp h
      apply Complex.ext <;> simp
  have h1 := winds_of_homotopy
    (G := fun t θ => ((c θ).re : ℂ) +
      ((c θ).im : ℂ) * (((1 - t : ℝ) : ℂ) * ((τ : ℝ) * Complex.I) + (t : ℂ) * b θ))
    (by
      refine Continuous.continuousOn ?_
      simp only [uncurry_def]
      fun_prop)
    (fun t ht θ e => by
      have ei := congrArg Complex.im e
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero,
        zero_add, sub_zero, Complex.zero_im] at ei
      have hpos : 0 < (τ : ℝ) * ((1 - t) * τ + t * (b θ).im) := by
        have h2 := hbτ θ
        rcases eq_or_lt_of_le ht.1 with rfl | h
        · simp [hττ]
        · nlinarith [mul_pos h h2, ht.2]
      have hi : (c θ).im = 0 :=
        (mul_eq_zero.1 ei).resolve_right fun e' => by simp [e'] at hpos
      have er := congrArg Complex.re e
      simp [hi] at er
      exact hc0 θ (Complex.ext (by simpa using er) (by simpa using hi)))
    (fun t _ θ => by simp only [hb, hcp θ, (hΦp 1) θ, (hΦp Complex.I) θ])
    (n := τ * m) (by simpa using h0)
  refine (congrArg (Winds · (k + τ * m)) (funext fun θ => ?_)).mp (hk.mul h1)
  have := ha θ
  rw [hΦeq θ (c θ)]
  simp only [hb, sub_self, Complex.ofReal_zero, Complex.ofReal_one]
  field_simp
  ring

/-- **The orientation of the normal coordinate.** -/
theorem normal_det_pos {v a b : ℝ × ℂ} {s : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s) (hs : s ≠ 0)
    {τ : ℤ} (ht : 0 < (τ : ℝ) * triple v a b) :
    0 < (τ : ℝ) * (conj (normal s a) * normal s b).im := by
  set N := Complex.normSq s.1 + Complex.normSq s.2 with hN
  have hN0 : 0 < N := normSq_add_pos hs
  have hl := len_pos hv
  set R := spinorRotation (conj s.1, -s.2) with hR
  -- the image of the vector
  have h1 := congrArg R (spinorRotation_north h)
  rw [map_smul, map_smul, hR, spinorRotation_conj, ← hN, ← hR, smul_smul] at h1
  have hv1 : N * (R v).1 = len v * N ^ 2 := by
    have := congrArg Prod.fst h1
    simpa using this.symm
  have hv2 : (R v).2 = 0 := normal_eq_zero h
  -- the determinant
  have hdet : LinearMap.det R.toLinearMap = N ^ 3 := by
    have e := triple_map R.toLinearMap (1, 0) (0, 1) (0, Complex.I)
    rw [show triple (1, 0) (0, 1) (0, Complex.I) = 1 by simp [triple], mul_one] at e
    rw [← e, hN, hR]
    simp [triple, spinorRotation_apply, Complex.normSq_apply, pow_two]
    ring
  have e := triple_map R.toLinearMap v a b
  rw [hdet] at e
  have e' : triple (R v) (R a) (R b) = (R v).1 * (conj (normal s a) * normal s b).im := by
    rw [triple, hv2]
    simp [normal, hR]
  have key : len v * N * (conj (normal s a) * normal s b).im = N ^ 3 * triple v a b := by
    rw [show len v * N = (R v).1 from mul_left_cancel₀ hN0.ne' (by rw [hv1]; ring), ← e']
    exact e
  have hmul : 0 < len v * N * ((τ : ℝ) * (conj (normal s a) * normal s b).im) := by
    rw [show len v * N * ((τ : ℝ) * (conj (normal s a) * normal s b).im) =
      N ^ 3 * ((τ : ℝ) * triple v a b) by linear_combination (τ : ℝ) * key]
    positivity
  exact pos_of_mul_pos_right hmul (by positivity)

/-- Solutions of a continuous family of injective linear equations are continuous. -/
theorem continuousOn_of_injective_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] {A : Set X} {T : X → ℂ →L[ℝ] E}
    (hT : ContinuousOn T A) (hi : ∀ x ∈ A, Injective (T x)) {w : X → ℂ} {N : X → E}
    (hN : ContinuousOn N A) (hw : ∀ x ∈ A, T x (w x) = N x) : ContinuousOn w A := by
  intro x₀ hx₀
  obtain ⟨P₀, hP₀⟩ := (T x₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hi x₀ hx₀))
  set P : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap P₀
  set B : X → ℂ →L[ℝ] ℂ := fun x => P.comp (T x) with hB
  have hB0 : B x₀ = 1 := ContinuousLinearMap.ext fun v => DFunLike.congr_fun hP₀ v
  have hBc : ContinuousWithinAt B A x₀ := (continuousOn_const.clm_comp hT) x₀ hx₀
  have hU : ∀ᶠ x in 𝓝[A] x₀, IsUnit (B x) :=
    hBc.eventually_mem (Units.isOpen.mem_nhds (show IsUnit (B x₀) by rw [hB0]; exact isUnit_one))
  have hinv : ContinuousWithinAt (fun x => Ring.inverse (B x) (P (N x))) A x₀ := by
    have h1 : ContinuousAt (Ring.inverse : (ℂ →L[ℝ] ℂ) → ℂ →L[ℝ] ℂ) (B x₀) := by
      rw [hB0]
      exact NormedRing.inverse_continuousAt 1
    exact (h1.comp_continuousWithinAt hBc).clm_apply
      (P.continuous.continuousAt.comp_continuousWithinAt (hN x₀ hx₀))
  refine hinv.congr_of_eventuallyEq_of_mem ?_ hx₀
  filter_upwards [hU, self_mem_nhdsWithin] with x hx hxA
  have e := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hx) (w x)
  rw [← hw x hxA]
  exact e.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (ι : S → M)
  (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)

/-- A vector of the surface in the trivialisation. -/
def surfaceVel (p : S) (v : ℂ) : ℝ × ℂ := L (ι p) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p v)

variable {ι L}

/-- The reading adds. -/
theorem surfaceVel_add (p : S) (v w : ℂ) :
    surfaceVel ι L p (v + w) = surfaceVel ι L p v + surfaceVel ι L p w :=
  (congrArg (L (ι p)) (map_add (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p) v w)).trans (map_add _ _ _)

/-- The reading is real linear. -/
theorem surfaceVel_smul (p : S) (r : ℝ) (v : ℂ) :
    surfaceVel ι L p (r • v) = r • surfaceVel ι L p v :=
  (congrArg (L (ι p)) (map_smul (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p) r v)).trans (map_smul _ _ _)

/-- The reading is injective. -/
theorem surfaceVel_injective (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hLi : ∀ q, Injective (L q)) (p : S) : Injective (surfaceVel ι L p) :=
  (hLi (ι p)).comp (hdι p)

variable [RiemannSurface S]

/-- In a chart it is the chart velocity of the component. -/
theorem surfaceVel_eq_chartVel (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S} (hp : p ∈ φ.source) (Y : S → ℂ) :
    surfaceVel ι L p (Y p) = chartVel ι L φ (φ p) (TransverseField.component Y φ p) := by
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hps := mem_chart_source ℂ p
  set d := deriv (chartAt ℂ p ∘ φ.symm) (φ p) with hd
  set A : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ)
  have hA : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ p) A := by
    refine ⟨φ.continuousAt_symm (φ.map_source hp), ?_⟩
    simp only [writtenInExtChartAt, mfld_simps, φ.left_inv hp]
    exact ((ChartChange.hasStrictDerivAt hφ hψ hp hps).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  have hD := ((hι (φ.symm (φ p))).mdifferentiableAt (by simp)).hasMFDerivAt.comp (φ p) hA
  have hw : A (TransverseField.component Y φ p) = Y p := by
    show (TransverseField.component Y φ p) * d = Y p
    rw [TransverseField.component, mul_comm, ← mul_assoc, hd,
      ChartChange.deriv_mul_deriv hψ hφ hψ hps hp hps, ChartChange.deriv_self hps, one_mul]
  have key : ∀ q, q = p → ∀ v : ℂ,
      L (ι q) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι q v) = surfaceVel ι L p v := by
    rintro q rfl v
    rfl
  show _ = L (ι (φ.symm (φ p))) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ φ.symm) (φ p) _)
  rw [hD.mfderiv, ← hw]
  exact (key _ (φ.left_inv hp) _).symm

/-- The determinant with a transverse vector has the sign of the surface. -/
theorem surfaceTriple_sign (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    {V : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ}
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L V (chartAt ℂ p₀) u) (p : S) :
    0 < (τ : ℝ) * triple (L (ι p) (V (ι p))) (surfaceVel ι L p 1)
      (surfaceVel ι L p Complex.I) := by
  have h := hsign p (chartAt ℂ p p) (mem_chart_target ℂ p)
  have e : ∀ b : ℂ, chartVel ι L (chartAt ℂ p) (chartAt ℂ p p) b = surfaceVel ι L p b := fun b => by
    have := surfaceVel_eq_chartVel (L := L) hι (IsManifold.chart_mem_maximalAtlas p)
      (mem_chart_source ℂ p) fun _ => b
    rw [TransverseField.component_chartAt] at this
    exact this.symm
  have key : ∀ q, q = p → L (ι q) (V (ι q)) = L (ι p) (V (ι p)) := by
    rintro q rfl
    rfl
  rw [surfaceTriple, e, e, key _ ((chartAt ℂ p).left_inv (mem_chart_source ℂ p))] at h
  exact h

/-- Against a spinor of a transverse vector the tangent plane has the sign of the surface. -/
theorem normal_surfaceVel_det (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    {W : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ}
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L W (chartAt ℂ p₀) u) {p : S} {s : ℂ × ℂ}
    (hs : IsSpinor (L (ι p) (W (ι p))) s ∧ s ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    0 < (τ : ℝ) * (conj (normal s (surfaceVel ι L p a)) *
      normal s (surfaceVel ι L p (Complex.I * a))).im := by
  have h := surfaceTriple_sign hι hsign p
  have hv : L (ι p) (W (ι p)) ≠ 0 := fun e => by simp [e, triple] at h
  refine normal_det_pos hv hs.1 hs.2 ?_
  let A : ℂ →ₗ[ℝ] ℝ × ℂ :=
    { toFun := surfaceVel ι L p
      map_add' := surfaceVel_add p
      map_smul' := surfaceVel_smul p }
  rw [show triple (L (ι p) (W (ι p))) (surfaceVel ι L p a) (surfaceVel ι L p (Complex.I * a)) =
      (conj a * (Complex.I * a)).im * triple (L (ι p) (W (ι p))) (surfaceVel ι L p 1)
        (surfaceVel ι L p Complex.I) from triple_change _ A _ _,
    show (conj a * (Complex.I * a)).im = Complex.normSq a by simp [Complex.normSq_apply],
    mul_left_comm]
  exact mul_pos (Complex.normSq_pos.2 ha) h

/-- The normal coordinate of a tangent vector vanishes only with the vector. -/
theorem normal_surfaceVel_injective (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    {W : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ}
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L W (chartAt ℂ p₀) u) {p : S} {s : ℂ × ℂ}
    (hs : IsSpinor (L (ι p) (W (ι p))) s ∧ s ≠ 0) :
    Injective fun v => normal s (surfaceVel ι L p v) := fun v w e => by
  by_contra hne
  have h := normal_surfaceVel_det hι hsign hs (sub_ne_zero.2 hne)
  have e0 : normal s (surfaceVel ι L p (v - w)) = 0 := by
    have := normal_add s (surfaceVel ι L p (v - w)) (surfaceVel ι L p w)
    rw [← surfaceVel_add, sub_add_cancel] at this
    exact (add_eq_right.1 (this.symm.trans e))
  simp [e0] at h

variable [IsManifold (𝓡 3) ∞ M]

/-- The velocities in a chart are a continuous family of linear maps. -/
theorem exists_chartVel_family (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (p₀ : S) :
    ∃ T : ℂ → ℂ →L[ℝ] ℝ × ℂ, ContinuousOn T (chartAt ℂ p₀).target ∧
      ∀ u b, T u b = chartVel ι L (chartAt ℂ p₀) u b := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set φ := chartAt ℂ p₀
  refine ⟨fun u => LinearMap.toContinuousLinearMap
    ((L (ι (φ.symm u))).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (φ.symm u)) u).toLinearMap),
    continuousOn_clm_apply.2 fun b => ?_, fun u b => rfl⟩
  have hj := contMDiffOn_chart_inclusion ι hι p₀
  have htan := (hj.continuousOn_tangentMapWithin (by simp) φ.open_target.uniqueMDiffOn).congr
    (g := tangentMap 𝓘(ℝ, ℂ) (𝓡 3) fun u => ι (φ.symm u)) fun a ha =>
      (tangentMapWithin_eq_tangentMap (φ.open_target.uniqueMDiffWithinAt ha)
        ((hj.contMDiffAt (φ.open_target.mem_nhds ha)).mdifferentiableAt (by simp))).symm
  exact hLc.comp_continuousOn (htan.comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn fun u hu => hu)

variable {X : Type*} [TopologicalSpace X] {A : Set X} {P : X → S}

/-- Readings of tangent vectors with continuous components are continuous. -/
theorem continuousOn_surfaceVel (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hP : ContinuousOn P A)
    {U : X → ℂ} (hU : ∀ p₀ : S, ContinuousOn
      (fun x => deriv (chartAt ℂ p₀ ∘ (chartAt ℂ (P x)).symm) (chartAt ℂ (P x) (P x)) * U x)
      (A ∩ P ⁻¹' (chartAt ℂ p₀).source)) :
    ContinuousOn (fun x => surfaceVel ι L (P x) (U x)) A := by
  intro x₀ hx₀
  set ψ := chartAt ℂ (P x₀)
  have hmem : A ∩ P ⁻¹' ψ.source ∈ 𝓝[A] x₀ := inter_mem self_mem_nhdsWithin
    ((hP x₀ hx₀).preimage_mem_nhdsWithin (ψ.open_source.mem_nhds (mem_chart_source ℂ _)))
  obtain ⟨T, hTc, hT⟩ := exists_chartVel_family hι hLc (P x₀)
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  have hTP : ContinuousOn (fun x => T (ψ (P x))) (A ∩ P ⁻¹' ψ.source) :=
    (hTc.comp ψ.continuousOn fun p hp => ψ.map_source hp).comp
      (hP.mono inter_subset_left) fun x hx => hx.2
  refine ((hTP.clm_apply (hU (P x₀))).congr fun x hx => ?_) x₀ ⟨hx₀, mem_chart_source ℂ _⟩
  rw [hT]
  exact surfaceVel_eq_chartVel hι (IsManifold.chart_mem_maximalAtlas _) hx.2 fun _ => U x

/-- Tangent vectors solving a continuous family of linear equations have continuous
components. -/
theorem continuousOn_component_of_linear (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hP : ContinuousOn P A)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : X → ℝ × ℂ →L[ℝ] E} (hR : ContinuousOn R A)
    (hi : ∀ x ∈ A, Injective fun v => R x (surfaceVel ι L (P x) v))
    {U : X → ℂ} {N : X → E} (hN : ContinuousOn N A)
    (hUN : ∀ x ∈ A, R x (surfaceVel ι L (P x) (U x)) = N x) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hA : MapsTo P A φ.source) :
    ContinuousOn
      (fun x => deriv (φ ∘ (chartAt ℂ (P x)).symm) (chartAt ℂ (P x) (P x)) * U x) A := by
  intro x₀ hx₀
  set ψ := chartAt ℂ (P x₀)
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (P x₀)
  have hmem : A ∩ P ⁻¹' ψ.source ∈ 𝓝[A] x₀ := inter_mem self_mem_nhdsWithin
    ((hP x₀ hx₀).preimage_mem_nhdsWithin (ψ.open_source.mem_nhds (mem_chart_source ℂ _)))
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  set A' := A ∩ P ⁻¹' ψ.source
  have hP' : ContinuousOn P A' := hP.mono inter_subset_left
  set w : X → ℂ := fun x => TransverseField.component (fun _ => U x) ψ (P x) with hw
  obtain ⟨T, hTc, hT⟩ := exists_chartVel_family hι hLc (P x₀)
  set B : X → ℂ →L[ℝ] E := fun x => (R x).comp (T (ψ (P x)))
  have hBeq : ∀ x ∈ A', ∀ b : ℂ, B x (TransverseField.component (fun _ => b) ψ (P x)) =
      R x (surfaceVel ι L (P x) b) := fun x hx b => by
    show R x (T _ _) = _
    rw [hT, ← surfaceVel_eq_chartVel hι hψ hx.2 fun _ => b]
  have hwc : ContinuousOn w A' := by
    refine continuousOn_of_injective_family (T := B) ((hR.mono inter_subset_left).clm_comp
      ((hTc.comp ψ.continuousOn fun p hp => ψ.map_source hp).comp hP' fun x hx => hx.2))
      (fun x hx => ?_) (hN.mono inter_subset_left) fun x hx => by
        rw [hBeq x hx, hUN x hx.1]
    intro a b hab
    set d := deriv (ψ ∘ (chartAt ℂ (P x)).symm) (chartAt ℂ (P x) (P x))
    have hd : d ≠ 0 := ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hψ
      (mem_chart_source ℂ _) hx.2
    have e : ∀ v : ℂ, v = TransverseField.component (fun _ => v / d) ψ (P x) := fun v =>
      (mul_div_cancel₀ v hd).symm
    rw [e a, e b, hBeq x hx, hBeq x hx] at hab
    exact (div_left_inj' hd).1 (hi x hx.1 hab)
  refine (((ChartChange.continuousOn_deriv hψ hφ).comp hP'
    fun x hx => (⟨hx.2, hA hx.1⟩ : P x ∈ ψ.source ∩ φ.source)).mul hwc |>.congr fun x hx => ?_)
    x₀ ⟨hx₀, mem_chart_source ℂ _⟩
  exact TransverseField.component_change hψ hφ (fun _ => U x) hx.2 (hA hx.1)

/-- **Continuity of tangent solutions.**  Tangent vectors along a continuous family of points,
with continuous images, have continuous components. -/
theorem continuousOn_component_of_surfaceVel (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hP : ContinuousOn P A) {U : X → ℂ} {V : X → ℝ × ℂ} (hV : ContinuousOn V A)
    (hUV : ∀ x ∈ A, surfaceVel ι L (P x) (U x) = V x) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hA : MapsTo P A φ.source) :
    ContinuousOn (fun x => deriv (φ ∘ (chartAt ℂ (P x)).symm) (chartAt ℂ (P x) (P x)) * U x) A :=
  continuousOn_component_of_linear hι hLc hP
    (R := fun _ => ContinuousLinearMap.id ℝ (ℝ × ℂ)) continuousOn_const
    (fun x _ => surfaceVel_injective hdι hLi (P x)) hV hUV hφ hA

/-- Tangent vectors with continuous normal coordinates have continuous components. -/
theorem continuousOn_component_of_normal (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {W : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ}
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L W (chartAt ℂ p₀) u)
    (hP : ContinuousOn P A) {s : X → ℂ × ℂ} (hs : ContinuousOn s A)
    (hsp : ∀ x ∈ A, IsSpinor (L (ι (P x)) (W (ι (P x)))) (s x) ∧ s x ≠ 0)
    {U : X → ℂ} {N : X → ℂ} (hN : ContinuousOn N A)
    (hUN : ∀ x ∈ A, normal (s x) (surfaceVel ι L (P x) (U x)) = N x)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hA : MapsTo P A φ.source) :
    ContinuousOn (fun x => deriv (φ ∘ (chartAt ℂ (P x)).symm) (chartAt ℂ (P x) (P x)) * U x) A :=
  continuousOn_component_of_linear hι hLc hP
    (R := fun x => (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (spinorRotation (conj (s x).1, -(s x).2)))
    (continuousOn_const.clm_comp (continuousOn_spinorRotation
      ((Complex.continuous_conj.comp_continuousOn hs.fst).prodMk hs.snd.neg)))
    (fun x hx => normal_surfaceVel_injective hι hsign (hsp x hx)) hN hUN hφ hA

/-- **The ratio of two tangent families** is continuous. -/
theorem continuousOn_div_of_surfaceVel (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hP : ContinuousOn P A) {U : X → ℂ} {V : X → ℝ × ℂ} (hV : ContinuousOn V A)
    (hUV : ∀ x ∈ A, surfaceVel ι L (P x) (U x) = V x) {Y : S → ℂ} {O : Set S}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source ∩ O)) (hPO : MapsTo P A O)
    (hY0 : ∀ p ∈ O, Y p ≠ 0) :
    ContinuousOn (fun x => U x / Y (P x)) A := by
  intro x₀ hx₀
  set ψ := chartAt ℂ (P x₀)
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (P x₀)
  have hmem : A ∩ P ⁻¹' ψ.source ∈ 𝓝[A] x₀ := inter_mem self_mem_nhdsWithin
    ((hP x₀ hx₀).preimage_mem_nhdsWithin (ψ.open_source.mem_nhds (mem_chart_source ℂ _)))
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  have hd : ∀ x ∈ A ∩ P ⁻¹' ψ.source,
      deriv (ψ ∘ (chartAt ℂ (P x)).symm) (chartAt ℂ (P x) (P x)) ≠ 0 := fun x hx =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hψ (mem_chart_source ℂ _) hx.2
  refine (((continuousOn_component_of_surfaceVel hι hdι hLc hLi (hP.mono inter_subset_left)
    (hV.mono inter_subset_left) (fun x hx => hUV x hx.1) hψ fun x hx => hx.2).div
    ((hY ψ hψ).comp (hP.mono inter_subset_left) fun x hx => ⟨hx.2, hPO hx.1⟩)
    fun x hx => mul_ne_zero (hd x hx) (hY0 _ (hPO hx.1))).congr fun x hx => ?_)
    x₀ ⟨hx₀, mem_chart_source ℂ _⟩
  simp only [Function.comp_apply, TransverseField.component, Pi.div_apply]
  rw [mul_div_mul_left _ _ (hd x hx)]

/-- **Turns against a field given by a lift.**  Along a loop in the surface where the normal
coordinate of the field is `1`, tangent vectors turn `τ` times as often as their normal
coordinates. -/
theorem winds_div_of_normal (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {W : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L W (chartAt ℂ p₀) u) {η : ℝ → S} (hη : Continuous η)
    (hηp : Periodic η (2 * π)) {s : ℝ → ℂ × ℂ} (hs : Continuous s) (hsper : Periodic s (2 * π))
    (hsp : ∀ θ, IsSpinor (L (ι (η θ)) (W (ι (η θ)))) (s θ) ∧ s θ ≠ 0)
    {U Y : ℝ → ℂ} {V : ℝ → ℝ × ℂ} (hV : Continuous V) (hVp : Periodic V (2 * π))
    (hUV : ∀ θ, surfaceVel ι L (η θ) (U θ) = V θ)
    (hY : ∀ θ, normal (s θ) (surfaceVel ι L (η θ) (Y θ)) = 1)
    {n : ℤ} (hn : Winds (fun θ => normal (s θ) (V θ)) n) :
    Winds (fun θ => U θ / Y θ) (τ * n) := by
  have hinj := fun θ => normal_surfaceVel_injective hι hsign (hsp θ)
  have h0 : ∀ θ, normal (s θ) (surfaceVel ι L (η θ) 0) = 0 := fun θ => by
    have e : surfaceVel ι L (η θ) 0 = 0 := by
      simpa using surfaceVel_smul (ι := ι) (L := L) (η θ) 0 0
    simp [e, normal_eq]
  have hY0 : ∀ θ, Y θ ≠ 0 := fun θ e => zero_ne_one ((h0 θ).symm.trans (e ▸ hY θ))
  have hU0 : ∀ θ, U θ ≠ 0 := fun θ e => by
    obtain ⟨l, -, he, -⟩ := hn
    exact Complex.exp_ne_zero _ ((he θ).trans (show normal (s θ) (V θ) = 0 by rw [← hUV θ, e, h0 θ]))
  have hUp : Periodic U (2 * π) := fun θ => by
    have h := hUV (θ + 2 * π)
    rw [hηp θ, hVp θ, ← hUV θ] at h
    exact surfaceVel_injective hdι hLi _ h
  have hYp : Periodic Y (2 * π) := fun θ => by
    have h := hY (θ + 2 * π)
    rw [hηp θ, hsper θ, ← hY θ] at h
    exact hinj θ h
  -- components along the loop
  have hYc : ∀ p₀ : S, ContinuousOn (fun θ => deriv (chartAt ℂ p₀ ∘ (chartAt ℂ (η θ)).symm)
      (chartAt ℂ (η θ) (η θ)) * Y θ) (η ⁻¹' (chartAt ℂ p₀).source) := fun p₀ =>
    continuousOn_component_of_normal hι hLc hsign hη.continuousOn hs.continuousOn
      (fun θ _ => hsp θ) continuousOn_const (fun θ _ => hY θ)
      (IsManifold.chart_mem_maximalAtlas p₀) fun θ hθ => hθ
  have hc : Continuous fun θ => U θ / Y θ := continuous_iff_continuousAt.2 fun θ₀ => by
    set ψ := chartAt ℂ (η θ₀)
    have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (η θ₀)
    set O := η ⁻¹' ψ.source
    have hd : ∀ θ ∈ O, deriv (ψ ∘ (chartAt ℂ (η θ)).symm) (chartAt ℂ (η θ) (η θ)) ≠ 0 :=
      fun θ hθ => ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hψ
        (mem_chart_source ℂ _) hθ
    refine ContinuousOn.continuousAt ?_ ((ψ.open_source.preimage hη).mem_nhds
      (mem_chart_source ℂ (η θ₀)))
    refine ((continuousOn_component_of_surfaceVel hι hdι hLc hLi hη.continuousOn hV.continuousOn
      (fun θ _ => hUV θ) hψ fun θ hθ => hθ).div (hYc _)
      fun θ hθ => mul_ne_zero (hd θ hθ) (hY0 θ)).congr fun θ hθ => ?_
    rw [Pi.div_apply, mul_div_mul_left _ _ (hd θ hθ)]
  have hcp : Periodic (fun θ => U θ / Y θ) (2 * π) := fun θ => by simp only [hUp θ, hYp θ]
  obtain ⟨m, hm⟩ := exists_winds hc (fun θ => div_ne_zero (hU0 θ) (hY0 θ)) hcp
  -- the family of linear maps
  have hsv : ∀ v : ℂ, Continuous fun θ => surfaceVel ι L (η θ) (v * Y θ) := fun v =>
    continuousOn_univ.1 (continuousOn_surfaceVel hι hLc hη.continuousOn fun p₀ => by
      rw [univ_inter]
      exact (continuousOn_const.mul (hYc p₀)).congr fun θ _ => mul_left_comm _ v _)
  have hnc : ∀ v : ℂ, Continuous fun θ => normal (s θ) (surfaceVel ι L (η θ) (v * Y θ)) :=
    fun v => Continuous.comp (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2)
      (f := fun θ => (s θ, surfaceVel ι L (η θ) (v * Y θ))) continuous_normal (hs.prodMk (hsv v))
  have h := winds_linear_family
    (Φ := fun θ x => normal (s θ) (surfaceVel ι L (η θ) (x * Y θ)))
    (fun θ x y => by simp only [add_mul, surfaceVel_add, normal_add])
    (fun θ r x => by rw [smul_mul_assoc, surfaceVel_smul, normal_smul, Complex.real_smul])
    hnc
    (fun v θ => by simp only [hsper θ, hηp θ, hYp θ]) hτ
    (fun θ => by
      simp only [one_mul]
      exact normal_surfaceVel_det hι hsign (hsp θ) (hY0 θ))
    (k := 0) (by
      simp only [one_mul, hY]
      exact ⟨fun _ => 0, continuous_const, fun _ => by simp, by simp⟩) hm hcp
  simp only [div_mul_cancel₀ _ (hY0 _), hUV, zero_add] at h
  have hmn : τ * m = n := h.unique hn
  have : τ * n = m := by
    rw [← hmn]
    rcases hτ with rfl | rfl <;> ring
  exact this.symm ▸ hm

end FloerAnalysis.SpinPairing
