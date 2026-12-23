/-
The turns of a circle of the diagram against a field on the surface.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceJumps
import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceReading

/-!
# The turns of a circle against a field

A Riemann surface is embedded onto the level of a lower flow, and a regular curve of it onto one
of the circles.  On a half of the band about that circle the velocity of the angle is a tangent
field of the surface without zeros, and at the circle it is a real multiple of the velocity of the
curve, of a fixed sign.  So the curve turns against a field without zeros on the half band as
often as, up to the signs of the surface and of the change of angle, the normal coordinate of the
velocity of the angle along the edge, where that of the field is `1`.

## Main results

* `FloerAnalysis.SpinPairing.exists_band_tangent`: the velocity of the angle as a tangent vector
  of the surface.
* `FloerAnalysis.SpinPairing.winds_velocity_band`: the turns of the curve.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerAnalysis.SpinPairing

/-- A change of angle of degree `ρ` multiplies the turns by `ρ`. -/
theorem winds_comp_angle {f : ℝ → ℂ} {m : ℤ} (h : Winds f m) (hp : Periodic f (2 * π))
    {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1)
    (hΦp : Φ (2 * π) = Φ 0 + ρ * (2 * π)) : Winds (fun θ => f (Φ θ)) (ρ * m) := by
  obtain ⟨l, hl, he, hn⟩ := h
  have hs : ∀ x, l (x + 2 * π) - l x = m * (2 * π * Complex.I) := fun x => by
    have h1 := log_sub_eq (ℓ := fun θ => l (θ + 2 * π)) (hl.comp (by fun_prop)) hl
      (fun θ => by rw [he, he, hp]) x
    simp only [zero_add] at h1
    linear_combination h1 + hn
  refine ⟨fun θ => l (Φ θ), hl.comp hΦ, fun θ => he _, ?_⟩
  show l (Φ (2 * π)) - l (Φ 0) = _
  rw [hΦp]
  rcases hρ with rfl | rfl
  · simpa using hs (Φ 0)
  · have := hs (Φ 0 - 2 * π)
    rw [sub_add_cancel] at this
    push_cast
    rw [show Φ 0 + -1 * (2 * π) = Φ 0 - 2 * π by ring]
    linear_combination -this

/-- A differentiable reparametrisation of a regular curve by a monotone change of parameter has
a velocity along that of the curve, of the sign of the change. -/
theorem exists_smul_of_reparam {γ g : ℝ → ℂ} {Φ : ℝ → ℝ} {θ : ℝ} {v b : ℂ}
    (hγ : HasDerivAt γ v (Φ θ)) (hv : v ≠ 0) (hg : HasDerivAt g b 0) (hΦ : Continuous Φ) {ρ : ℝ}
    (hmono : StrictMono fun t => ρ * Φ t) (he : ∀ᶠ y in 𝓝 0, g y = γ (Φ (θ + y))) :
    ∃ r : ℝ, 0 ≤ ρ * r ∧ b = r • v := by
  have hne : ∀ y : ℝ, y ≠ 0 → Φ (θ + y) ≠ Φ θ := fun y hy e =>
    hy (by simpa using hmono.injective (congrArg (ρ * ·) e))
  have hΦt : Tendsto (fun y => Φ (θ + y)) (𝓝[≠] 0) (𝓝[≠] (Φ θ)) :=
    tendsto_nhdsWithin_iff.2 ⟨((hΦ.comp (continuous_const_add θ)).tendsto' 0 (Φ θ)
      (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun y hy => hne y hy⟩
  have hg0 : g 0 = γ (Φ θ) := by simpa using he.self_of_nhds
  have hγs := (hasDerivAt_iff_tendsto_slope.1 hγ).comp hΦt
  set k : ℝ → ℝ := fun y => (Φ (θ + y) - Φ θ) / y
  have hk : Tendsto (fun y => (k y : ℂ)) (𝓝[≠] 0) (𝓝 (b / v)) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hg).div hγs hv).congr' ?_
    filter_upwards [hγs.eventually_ne hv, he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with y hy hy' hy0
    have h0 : ((Φ (θ + y) : ℂ) - Φ θ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 (hne y hy0)
    simp only [Pi.div_apply, Function.comp_apply, slope_def_module, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_sub] at hy ⊢
    simp only [hy', hg0, k, Complex.ofReal_zero, sub_zero, Complex.ofReal_div, Complex.ofReal_sub]
    have h1 := right_ne_zero_of_mul hy
    have hy0' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
    field_simp
  have him : (b / v).im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hk) (by simp [Function.comp_def])
  refine ⟨(b / v).re, ?_, ?_⟩
  · refine ge_of_tendsto (((Complex.continuous_re.tendsto _).comp hk).const_mul ρ) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    show 0 ≤ ρ * (k y : ℂ).re
    rw [Complex.ofReal_re]
    rw [mul_div_assoc', mul_sub]
    rcases lt_or_gt_of_ne hy with h | h
    · exact (div_pos_of_neg_of_neg (sub_neg.2 (hmono (show θ + y < θ by linarith))) h).le
    · exact (div_pos (sub_pos.2 (hmono (show θ < θ + y by linarith))) h).le
  · have e : ((b / v).re : ℂ) = b / v := Complex.ext rfl (by simpa using him.symm)
    rw [Complex.real_smul, e, div_mul_cancel₀ _ hv]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The ratio of the velocity of a curve and a field without zeros is continuous. -/
theorem continuous_velocity_div {a : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => a (Circle.exp φ)) {Y : S → ℂ} {O : Set S}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source ∩ O))
    (hY0 : ∀ p ∈ O, Y p ≠ 0) (ha : ∀ φ : ℝ, a (Circle.exp φ) ∈ O) :
    Continuous fun φ => HeegaardFloer.velocity a (Circle.exp φ) / Y (a (Circle.exp φ)) := by
  refine continuous_iff_continuousAt.2 fun φ₀ => ?_
  set x := a (Circle.exp φ₀) with hx
  set ψ := chartAt ℂ x
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  set U := (fun φ : ℝ => a (Circle.exp φ)) ⁻¹' ψ.source
  have hd : ∀ φ ∈ U, deriv (ψ ∘ (chartAt ℂ (a (Circle.exp φ))).symm)
      (chartAt ℂ (a (Circle.exp φ)) (a (Circle.exp φ))) ≠ 0 := fun φ hφ =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hψ (mem_chart_source ℂ _) hφ
  refine ContinuousOn.continuousAt ?_ ((ψ.open_source.preimage hc.continuous).mem_nhds
    (mem_chart_source ℂ x))
  have hvel : ContinuousOn
      (fun φ => HeegaardFloer.CurveFamily.coordVelocity a x (Circle.exp φ)) U := fun φ hφ =>
    ((HeegaardFloer.CurveFamily.continuousAt_coordVelocity hc hφ).comp
      Circle.exp.continuous.continuousAt).continuousWithinAt
  refine (hvel.div ((hY ψ hψ).comp hc.continuous.continuousOn fun φ hφ => ⟨hφ, ha φ⟩)
    fun φ hφ => mul_ne_zero (hd φ hφ) (hY0 _ (ha φ))).congr fun φ hφ => ?_
  simp only [Pi.div_apply, Function.comp_apply]
  rw [TransverseField.coordVelocity_eq hc hφ, TransverseField.component, TransverseField.component,
    mul_div_mul_left _ _ (hd φ hφ)]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L)
  {ι : S → M}

/-- **The velocity of the angle on the surface.**  At a point of a band the velocity of the angle
is tangent to the surface: it is the derivative of the angle loop read in the chart. -/
theorem exists_band_tangent (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = F.level) (i : Fin g)
    {δ θ : ℝ} (hδ : (δ, θ) ∈ B.strip i) {p : S} (hp : ι p = B.param i (δ, θ)) :
    ∃ (c : ℝ → ℂ) (b : ℂ), HasDerivAt c b 0 ∧
      (∀ᶠ y in 𝓝 (0 : ℝ), c y ∈ (chartAt ℂ p).target ∧
        ι ((chartAt ℂ p).symm (c y)) = B.param i (δ, θ + y)) ∧
      surfaceVel ι L p b = F.levelVector i L (sideLoop (B.R i) δ θ) (sideVel (B.R i) θ) := by
  set T : ℂ → M := fun z => B.param i (δ, θ + z.im) with hT
  set Z : ℂ → ℝ × ℂ := fun z => sideLoop (B.R i) δ (θ + z.im) with hZ
  have hm := B.sideLoop_mem i hδ
  have hZ0 : Z 0 = sideLoop (B.R i) δ θ := by simp [hZ]
  have hTe : T = (fun Y => F.exitMap i (axes Y)) ∘ Z :=
    funext fun z => (F.exitMap_sideLoop i (B.R i) δ (θ + z.im)).symm
  have hEd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun Y => F.exitMap i (axes Y))
      (sideLoop (B.R i) δ θ) :=
    ((F.contMDiffAt_exitMap i hm.1 hm.2).comp (sideLoop (B.R i) δ θ)
      axes.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  set DZ : ℂ →L[ℝ] ℝ × ℂ := Complex.imCLM.smulRight (sideVel (B.R i) θ) with hDZ
  have hZd : HasFDerivAt Z DZ 0 := by
    have h2 : HasDerivAt (fun y : ℝ => sideLoop (B.R i) δ (θ + y)) (sideVel (B.R i) θ)
        (0 : ℂ).im := by
      simpa using HasDerivAt.comp_const_add θ 0 (by simpa using hasDerivAt_sideLoop (B.R i) δ θ)
    refine (HasFDerivAt.comp (g := fun y : ℝ => sideLoop (B.R i) δ (θ + y)) (0 : ℂ)
      h2.hasFDerivAt Complex.imCLM.hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [hDZ]
  have hTd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) T 0 :=
    hTe ▸ (hZ0 ▸ hEd).comp 0 hZd.hasMFDerivAt.mdifferentiableAt
  have hT0 : T 0 = B.param i (δ, θ) := by simp [hT]
  have hr : ∀ z, T z ∈ range ι := fun z => by
    rw [hrange]
    exact F.exit_mem_level (B.crossing i _ _ (abs_le.2 hδ.1))
  obtain ⟨G, A, hG0, hA, hGT, hvel⟩ :=
    exists_chart_reading (L := L) hι hemb hdι hTd (hT0.trans hp.symm) (Eventually.of_forall hr)
  have hI : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (𝓝 0) (𝓝 0) := by
    have : Continuous fun y : ℝ => (y : ℂ) * Complex.I := by fun_prop
    exact this.tendsto' 0 0 (by simp)
  refine ⟨fun y => G (y * Complex.I), A Complex.I, hA.comp_hasDerivAt_of_eq (0 : ℝ)
    (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I) (by simp),
    (hI.eventually hGT).mono fun y hy => ⟨hy.1, by simpa [hT] using hy.2⟩, ?_⟩
  have e := surfaceVel_eq_chartVel (L := L) hι (IsManifold.chart_mem_maximalAtlas p)
    (mem_chart_source ℂ p) fun _ => A Complex.I
  rw [TransverseField.component_chartAt] at e
  refine e.trans ((hvel Complex.I).symm.trans ?_)
  rw [F.levelVector_eq i L hm.1 hm.2]
  refine (form_mfderiv_comp L hTe hZ0 hZd hEd Complex.I).trans ?_
  rw [show DZ Complex.I = sideVel (B.R i) θ by simp [hDZ]]

/-- **The turns of a circle against a field.**  On a half of a band with no zero of the field the
velocity of the circle turns against the field as the vector along the edge, where the normal
coordinate of the field is `1`. -/
theorem winds_velocity_band (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = F.level)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    (i : Fin g) {a : Circle → S} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun φ : ℝ => a (Circle.exp φ))
    (hv : ∀ s, HeegaardFloer.velocity a s ≠ 0) {Φ : ℝ → ℝ} {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1)
    (hsurj : Surjective Φ)
    (hper : ∀ θ (k : ℤ), Φ (θ + k * (2 * π)) = Φ θ + ρ * k * (2 * π))
    (hmono : StrictMono fun t => (ρ : ℝ) * Φ t)
    (hΦ : ∀ θ, ι (a (Circle.exp (Φ θ))) = B.param i (0, θ))
    {Y : S → ℂ} {O : Set S}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source ∩ O))
    (hY0 : ∀ p ∈ O, Y p ≠ 0) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hO : ∀ (p : S) t θ, t ∈ Icc (0 : ℝ) (B.ε i) → ι p = B.param i ((σ : ℝ) * t, θ) → p ∈ O)
    {s : M → ℂ × ℂ} (hs : Continuous fun θ => s (B.param i ((σ : ℝ) * B.ε i, θ)))
    (hsp : ∀ θ, IsSpinor (L (B.param i ((σ : ℝ) * B.ε i, θ)) (w (B.param i ((σ : ℝ) * B.ε i, θ))))
        (s (B.param i ((σ : ℝ) * B.ε i, θ))) ∧ s (B.param i ((σ : ℝ) * B.ε i, θ)) ≠ 0)
    (hYs : ∀ (p : S) θ, ι p = B.param i ((σ : ℝ) * B.ε i, θ) →
      normal (s (ι p)) (L (ι p) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p (Y p))) = 1)
    {n : ℤ}
    (hn : Winds (fun θ => normal (s (B.param i ((σ : ℝ) * B.ε i, θ)))
      (F.levelVector i L (sideLoop (B.R i) ((σ : ℝ) * B.ε i) θ) (sideVel (B.R i) θ))) n) :
    Winds (fun φ => HeegaardFloer.velocity a (Circle.exp φ) / Y (a (Circle.exp φ)))
      (ρ * τ * n) := by
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => a (Circle.exp φ) := hc.of_le (by simp)
  have hρ2 : (ρ : ℝ) * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have hΦc : Continuous Φ := by
    have h : Continuous fun t => (ρ : ℝ) * Φ t :=
      hmono.monotone.continuous_of_surjective fun y => by
      obtain ⟨t, ht⟩ := hsurj (ρ * y)
      exact ⟨t, by simp only [ht, ← mul_assoc, hρ2, one_mul]⟩
    exact ((continuous_const (y := (ρ : ℝ))).mul h).congr fun t => by
      simp only [Pi.mul_apply, ← mul_assoc, hρ2, one_mul]
  -- the half band in the surface
  set A : Set (ℝ × ℝ) := Icc (0 : ℝ) (B.ε i) ×ˢ univ
  set T : ℝ × ℝ → ℝ × ℝ := fun x => ((σ : ℝ) * x.1, x.2)
  have hTA : MapsTo T A (B.strip i) := fun x hx => by
    refine ⟨?_, mem_univ _⟩
    obtain ⟨h1, h2⟩ := hx.1
    rcases hσ with rfl | rfl <;> simp [T] <;> constructor <;> linarith
  have : Nonempty S := ⟨a 1⟩
  set P : ℝ × ℝ → S := fun x => invFun ι (B.param i (T x)) with hP
  have hPι : ∀ x ∈ A, ι (P x) = B.param i (T x) := fun x hx =>
    invFun_eq (show B.param i (T x) ∈ range ι by
      rw [hrange]
      exact F.exit_mem_level (B.crossing i _ _ (abs_le.2 (hTA hx).1)))
  have hPc : ContinuousOn P A := hemb.isInducing.continuousOn_iff.2
    (((B.continuousOn_param i).comp (by fun_prop) hTA).congr hPι)
  have hPO : MapsTo P A O := fun x hx => hO _ x.1 x.2 hx.1 (hPι x hx)
  set V : ℝ × ℝ → ℝ × ℂ := fun x =>
    F.levelVector i L (sideLoop (B.R i) ((σ : ℝ) * x.1) x.2) (sideVel (B.R i) x.2)
  have hVc : ContinuousOn V A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous_levelVector i L hLc
      ((continuous_sideLoop (B.R i)).comp
        (f := fun x : A => ((σ : ℝ) * (x : ℝ × ℝ).1, (x : ℝ × ℝ).2)) (by fun_prop))
      ((continuous_sideVel (B.R i)).comp (by fun_prop : Continuous fun x : A => (x : ℝ × ℝ).2))
      fun x => B.sideLoop_mem i (hTA x.2)
  have hex : ∀ x ∈ A, ∃ u, surfaceVel ι L (P x) u = V x := fun x hx => by
    obtain ⟨-, b, -, -, hb⟩ :=
      exists_band_tangent B hι hemb hdι hrange i (hTA hx) (hPι x hx)
    exact ⟨b, hb⟩
  choose! U hU using hex
  have hV0 : ∀ x ∈ A, V x ≠ 0 := fun x hx => by
    have hm := B.sideLoop_mem i (hTA hx)
    have hne := F.levelVector_ne_smul F i L rfl rfl hLi hm.1 hm.2
      (U := sideVel (B.R i) x.2)
      (ne_smul_saddleField (cross_sideVel (B.isRadius i).1 ((σ : ℝ) * x.1) x.2).ne') zero_le_one
      le_rfl (add_zero (1 : ℝ)) (r := 0)
    simpa [V, T] using hne
  have hVp : ∀ t, Periodic (fun θ => V (t, θ)) (2 * π) := fun t =>
    B.periodic_levelVector_side i ((σ : ℝ) * t)
  have hPp : ∀ t, Periodic (fun θ => P (t, θ)) (2 * π) := fun t θ => by
    have := B.param_add_int i ((σ : ℝ) * t) θ 1
    simp only [Int.cast_one, one_mul] at this
    simp only [hP, T, this]
  have hUp : ∀ t ∈ Icc (0 : ℝ) (B.ε i), Periodic (fun θ => U (t, θ)) (2 * π) := fun t ht θ => by
    have h1 := hU (t, θ + 2 * π) ⟨ht, mem_univ _⟩
    rw [show P (t, θ + 2 * π) = P (t, θ) from hPp t θ,
      show V (t, θ + 2 * π) = V (t, θ) from hVp t θ, ← hU (t, θ) ⟨ht, mem_univ _⟩] at h1
    exact surfaceVel_injective hdι hLi _ h1
  have hU0 : ∀ x ∈ A, U x ≠ 0 := fun x hx e => hV0 x hx <| by
    rw [← hU x hx, e]
    simpa using surfaceVel_smul (ι := ι) (L := L) (P x) 0 0
  set Q : ℝ × ℝ → ℂ := fun x => U x / Y (P x) with hQ
  have hQc : ContinuousOn Q A :=
    continuousOn_div_of_surfaceVel hι hdι hLc hLi hPc hVc hU hY hPO hY0
  have hε : B.ε i ∈ Icc (0 : ℝ) (B.ε i) := right_mem_Icc.2 (B.ε_pos i).le
  -- at the edge
  have hη : Continuous fun θ => P (B.ε i, θ) :=
    hPc.comp_continuous (by fun_prop) fun θ => ⟨hε, mem_univ _⟩
  have hs' : (fun θ => s (ι (P (B.ε i, θ)))) = fun θ => s (B.param i ((σ : ℝ) * B.ε i, θ)) :=
    funext fun θ => congrArg s (hPι _ ⟨hε, mem_univ _⟩)
  have hedge : Winds (fun θ => Q (B.ε i, θ)) (τ * n) := by
    refine winds_div_of_normal hι hdι hLc hLi hτ hsign hη (hPp _) (by rw [hs']; exact hs)
      (fun θ => congrArg (fun p => s (ι p)) (hPp _ θ)) (fun θ => ?_)
      (hVc.comp_continuous (by fun_prop) fun θ => ⟨hε, mem_univ _⟩) (hVp _)
      (fun θ => hU _ ⟨hε, mem_univ _⟩) (fun θ => hYs _ θ (hPι _ ⟨hε, mem_univ _⟩)) ?_
    · have key : ∀ q, q = B.param i ((σ : ℝ) * B.ε i, θ) →
          IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0 := by
        rintro q rfl
        exact hsp θ
      exact key _ (hPι _ ⟨hε, mem_univ _⟩)
    · simp only [congrFun hs']
      exact hn
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * B.ε i ∈ Icc (0 : ℝ) (B.ε i) := fun t ht =>
    ⟨mul_nonneg (sub_nonneg.2 ht.2) (B.ε_pos i).le,
      mul_le_of_le_one_left (B.ε_pos i).le (by linarith [ht.1])⟩
  have hzero := winds_of_homotopy (G := fun t θ => Q ((1 - t) * B.ε i, θ))
    (hQc.comp (f := fun x : ℝ × ℝ => ((1 - x.1) * B.ε i, x.2)) (by fun_prop)
      fun x hx => ⟨hmem _ hx.1, mem_univ _⟩)
    (fun t ht θ => div_ne_zero (hU0 _ ⟨hmem t ht, mem_univ _⟩)
      (hY0 _ (hPO ⟨hmem t ht, mem_univ _⟩)))
    (fun t ht θ => congrArg₂ (fun u p => u / Y p) (hUp _ (hmem t ht) θ) (hPp _ θ))
    (n := τ * n) (by simpa using hedge)
  simp only [sub_self, zero_mul] at hzero
  -- at the circle
  have h0 : ∀ θ : ℝ, ((0 : ℝ), θ) ∈ A := fun θ => ⟨left_mem_Icc.2 (B.ε_pos i).le, mem_univ _⟩
  have hP0 : ∀ θ, P (0, θ) = a (Circle.exp (Φ θ)) := fun θ =>
    hemb.injective (by rw [hPι _ (h0 θ), hΦ]; simp [T])
  set W : ℝ → ℂ := fun φ => HeegaardFloer.velocity a (Circle.exp φ) / Y (a (Circle.exp φ))
  have haO : ∀ φ, a (Circle.exp φ) ∈ O := fun φ => by
    obtain ⟨θ, rfl⟩ := hsurj φ
    exact hP0 θ ▸ hPO (h0 θ)
  have hW0 : ∀ φ, W φ ≠ 0 := fun φ => div_ne_zero (hv _) (hY0 _ (haO φ))
  have hWp : Periodic W (2 * π) := fun φ => by simp only [W, Circle.periodic_exp φ]
  have hWc : Continuous W := continuous_velocity_div hc1 hY hY0 haO
  obtain ⟨m, hm⟩ := exists_winds hWc hW0 hWp
  have hcomp := winds_comp_angle hm hWp hΦc hρ (by simpa using hper 0 1)
  have hrel : ∀ θ, ∃ r : ℝ, 0 < (ρ : ℝ) * r ∧ Q (0, θ) = r • W (Φ θ) := fun θ => by
    set p := a (Circle.exp (Φ θ)) with hp
    have hp0 : ι p = B.param i (0, θ) := hΦ θ
    obtain ⟨c, b, hcd, hce, hb⟩ := exists_band_tangent B hι hemb hdι hrange i
      (δ := 0) (θ := θ) ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩ hp0
    set φ := chartAt ℂ p
    obtain ⟨r, hr, hbr⟩ := exists_smul_of_reparam
      (HeegaardFloer.CurveFamily.hasDerivAt_velocity hc1 (Φ θ)) (hv _) hcd hΦc hmono
      (hce.mono fun y hy => by
        rw [← hp, ← hemb.injective (hy.2.trans (hΦ (θ + y)).symm), φ.right_inv hy.1])
    have hUb : U (0, θ) = b := by
      have hU' := hU (0, θ) (h0 θ)
      rw [hP0, ← hp] at hU'
      exact surfaceVel_injective hdι hLi p (hU'.trans (by simpa [V] using hb.symm))
    have hQ0 : Q (0, θ) = r • W (Φ θ) := by
      simp only [hQ, hUb, hbr, hP0, W, smul_div_assoc]
    refine ⟨r, lt_of_le_of_ne hr fun e => ?_, hQ0⟩
    have hr0 : r = 0 := (mul_eq_zero.1 e.symm).resolve_left (by rcases hρ with rfl | rfl <;> simp)
    exact hU0 _ (h0 θ) (by rw [hUb, hbr, hr0, zero_smul])
  choose r hr hQr using hrel
  have hQ0c : Continuous fun θ => Q (0, θ) := hQc.comp_continuous (by fun_prop) h0
  have hhom := winds_of_homotopy
    (G := fun t θ => (1 - t) • Q (0, θ) + t • ((ρ : ℂ) * W (Φ θ)))
    (by
      refine Continuous.continuousOn ?_
      simp only [uncurry_def]
      exact ((continuous_const.sub continuous_fst).smul (hQ0c.comp continuous_snd)).add
        (continuous_fst.smul (continuous_const.mul ((hWc.comp hΦc).comp continuous_snd))))
    (fun t ht θ e => by
      rw [hQr θ, show ((ρ : ℂ) * W (Φ θ)) = (ρ : ℝ) • W (Φ θ) by simp, smul_smul, smul_smul,
        ← add_smul] at e
      have h1 := (smul_eq_zero.1 e).resolve_right (hW0 _)
      have h2 : (1 - t) * ((ρ : ℝ) * r θ) + t = 0 := by
        linear_combination (ρ : ℝ) * h1 - t * hρ2
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h] at h2
        linarith [hr θ]
      · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (hr θ).le])
    (fun t _ θ => by
      have hh := hper θ 1
      simp only [Int.cast_one, one_mul, mul_one] at hh
      have hWθ : W (Φ (θ + 2 * π)) = W (Φ θ) := by
        rw [hh]
        exact hWp.int_mul ρ _
      have hQθ : Q (0, θ + 2 * π) = Q (0, θ) :=
        congrArg₂ (fun u p => u / Y p) (hUp 0 (h0 θ).1 θ) (hPp 0 θ)
      simp only [hWθ, hQθ])
    (n := τ * n) (by simpa using hzero)
  have hρw : Winds (fun _ : ℝ => (ρ : ℂ)) 0 :=
    ⟨fun _ => Complex.log (ρ : ℂ), continuous_const, fun _ => Complex.exp_log
      (by rcases hρ with rfl | rfl <;> simp), by simp⟩
  have hmn : τ * n = ρ * m := by
    simp only [sub_self, zero_smul, one_smul, zero_add] at hhom
    simpa using hhom.unique (hρw.mul hcomp)
  have : ρ * τ * n = m := by
    rw [mul_assoc, hmn]
    rcases hρ with rfl | rfl <;> ring
  exact this.symm ▸ hm

end FloerAnalysis.SpinPairing
