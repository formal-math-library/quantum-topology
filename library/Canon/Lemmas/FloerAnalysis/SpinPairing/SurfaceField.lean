/-
A field on a surface from a spinor lift, with its zeros at chosen points of the discs.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceTurn
import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceReading

/-!
# A field on a surface from a spinor lift

Let a lift to spinors of a transverse field be given off some discs of an embedded surface, and
on each disc another lift, from which the first turns `m k` times.  The tangent vectors of normal
coordinate `1` then make a field off the discs, which turns `-2 τ m k` times round the `k`-th disc
in its chart, `τ` the sign of the transverse field, so it continues into the disc with one zero or
pole at any chosen point, of that index.

## Main results

* `FloerAnalysis.SpinPairing.winds_component_rim`: the turns round a disc.
* `FloerAnalysis.SpinPairing.exists_field_of_lift`: the field.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric PoleDegree EulerVect FloerAnalysis.SpinClass ComplexConjugate

noncomputable section

namespace FloerAnalysis.SpinPairing

/-- A loop on a circle continues into the disc as a power about any interior point times a
function without zeros. -/
theorem exists_factor_fill {u₀ q₀ : ℂ} {ρ : ℝ} (hq₀ : ‖q₀ - u₀‖ < ρ) {w : ℂ → ℂ} {j : ℤ}
    (hw : Winds (fun θ => w (u₀ + ρ * rim θ)) j) :
    ∃ E : ℂ → ℂ, Continuous E ∧ (∀ ζ, E ζ ≠ 0) ∧
      ∀ ζ, ‖ζ - u₀‖ = ρ → (ζ - q₀) ^ j * E ζ = w ζ := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hq₀
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, (ρ : ℂ) * rim θ + (t : ℂ) * (u₀ - q₀) ≠ 0 :=
    fun t ht θ e => by
      have h := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left e)
      simp only [norm_neg, norm_mul_rim hρ.le, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1, norm_sub_rev u₀] at h
      nlinarith [mul_le_of_le_one_left (norm_nonneg (q₀ - u₀)) ht.2]
  have hpow : Winds (fun θ => u₀ + ρ * rim θ - q₀) 1 := by
    have h := winds_of_homotopy (G := fun t θ => (ρ : ℂ) * rim θ + (t : ℂ) * (u₀ - q₀))
      ((((continuous_const.mul (continuous_rim.comp continuous_snd)).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))).continuousOn)
      hne (fun t _ θ => by simp only [periodic_rim θ]) (n := 1) (by
        simpa using winds_mul_rim (Complex.ofReal_ne_zero.2 hρ.ne'))
    refine (congrArg (Winds · (1 : ℤ)) (funext fun θ => ?_)).mp h
    push_cast
    ring
  obtain ⟨l, hl, hle⟩ := exists_log_extension
    (g := fun ζ => w (u₀ + ρ * ζ) * (u₀ + ρ * ζ - q₀) ^ (-j))
    (by simpa using hw.mul (winds_zpow hpow (-j)))
  refine ⟨fun ζ => Complex.exp (l ((ζ - u₀) / ρ)),
    Complex.continuous_exp.comp (hl.comp ((continuous_id.sub continuous_const).div_const _)),
    fun _ => Complex.exp_ne_zero _, fun ζ hζ => ?_⟩
  have hr : rim (Complex.arg (ζ - u₀)) = (ζ - u₀) / ρ := by
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (ζ - u₀), hζ]
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hρ.ne'), rim]
  have hζq : ζ - q₀ ≠ 0 := fun e => by
    rw [sub_eq_zero.1 e] at hζ
    linarith
  beta_reduce
  rw [← hr, hle, hr, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne'), add_sub_cancel,
    mul_left_comm, ← zpow_add₀ hζq, add_neg_cancel, zpow_zero, mul_one]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tangent vector with normal coordinate `1`. -/
theorem exists_normal_eq_one (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    {W : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ}
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L W (chartAt ℂ p₀) u) {p : S} {s : ℂ × ℂ}
    (hs : IsSpinor (L (ι p) (W (ι p))) s ∧ s ≠ 0) :
    ∃ y : ℂ, normal s (surfaceVel ι L p y) = 1 := by
  let f : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun y => normal s (surfaceVel ι L p y)
      map_add' := fun a b => by simp only [surfaceVel_add, normal_add]
      map_smul' := fun r a => by
        rw [surfaceVel_smul, normal_smul, RingHom.id_apply, Complex.real_smul] }
  exact (LinearMap.injective_iff_surjective (f := f)).1
    (normal_surfaceVel_injective hι hsign hs) 1

/-- **The turns round a disc.**  In the chart of a disc a field of normal coordinate `1` against a
lift on the boundary turns `-2 τ m` times, when that lift turns `m` times from one on the disc. -/
theorem winds_component_rim (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {W : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L W (chartAt ℂ p₀) u) {c : S} {ρ : ℝ} (hρ : 0 < ρ)
    (hρt : closedBall (chartAt ℂ c c) ρ ⊆ (chartAt ℂ c).target) {r : S → ℂ × ℂ}
    (hr : ContinuousOn r ((chartAt ℂ c).symm '' closedBall (chartAt ℂ c c) ρ))
    (hrp : ∀ p ∈ (chartAt ℂ c).symm '' closedBall (chartAt ℂ c c) ρ,
      IsSpinor (L (ι p) (W (ι p))) (r p) ∧ r p ≠ 0)
    {s : S → ℂ × ℂ} {Y : S → ℂ}
    (hs : ∀ θ, IsSpinor (L (ι ((chartAt ℂ c).symm (chartAt ℂ c c + ρ * rim θ)))
      (W (ι ((chartAt ℂ c).symm (chartAt ℂ c c + ρ * rim θ)))))
      (s ((chartAt ℂ c).symm (chartAt ℂ c c + ρ * rim θ))))
    (hY : ∀ θ, normal (s ((chartAt ℂ c).symm (chartAt ℂ c c + ρ * rim θ)))
      (surfaceVel ι L ((chartAt ℂ c).symm (chartAt ℂ c c + ρ * rim θ))
        (Y ((chartAt ℂ c).symm (chartAt ℂ c c + ρ * rim θ)))) = 1)
    (hYc : Continuous fun θ => TransverseField.component Y (chartAt ℂ c)
      ((chartAt ℂ c).symm (chartAt ℂ c c + ρ * rim θ)))
    {m : ℤ} (hm : Winds (fun θ => spinorFactor
      (r ((chartAt ℂ c).symm (chartAt ℂ c c + ρ * rim θ)))
      (s ((chartAt ℂ c).symm (chartAt ℂ c c + ρ * rim θ)))) m) :
    Winds (fun θ => TransverseField.component Y (chartAt ℂ c)
      ((chartAt ℂ c).symm (chartAt ℂ c c + ρ * rim θ))) (-2 * τ * m) := by
  set φ := chartAt ℂ c
  set u₀ := φ c
  set η : ℝ → ℂ := fun θ => u₀ + ρ * rim θ
  have hη : ∀ θ, η θ ∈ closedBall u₀ ρ := fun θ => by
    simp only [η]
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul_rim hρ.le]
  have hηp : Periodic η (2 * π) := fun θ => by simp only [η, periodic_rim θ]
  have hηc : Continuous η := continuous_const.add (continuous_const.mul continuous_rim)
  set w : ℝ → ℂ := fun θ => TransverseField.component Y φ (φ.symm (η θ)) with hw
  -- the velocities against the lift on the disc
  obtain ⟨T, hTc, hT⟩ := exists_chartVel_family hι hLc c
  set Φ : ℂ → ℂ → ℂ := fun u x => normal (r (φ.symm u)) (T u x) with hΦ
  have hΦc : ∀ x, ContinuousOn (fun u => Φ u x) (closedBall u₀ ρ) := fun x => by
    have h := ((hTc.mono hρt).clm_apply (continuousOn_const (c := x)))
    exact Continuous.comp_continuousOn (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2)
      (f := fun u => (r (φ.symm u), T u x)) continuous_normal
      ((hr.comp (φ.continuousOn_symm.mono hρt) fun u hu => mem_image_of_mem _ hu).prodMk h)
  have hv : ∀ u ∈ closedBall u₀ ρ, L (ι (φ.symm u)) (W (ι (φ.symm u))) ≠ 0 := fun u hu e => by
    have h := hsign c u (hρt hu)
    simp [surfaceTriple, φ, e, triple] at h
  have hdet : ∀ u ∈ closedBall u₀ ρ, 0 < (τ : ℝ) * (conj (Φ u 1) * Φ u Complex.I).im :=
    fun u hu => by
      simp only [hΦ, hT]
      exact normal_det_pos (hv u hu) (hrp _ (mem_image_of_mem _ hu)).1
        (hrp _ (mem_image_of_mem _ hu)).2 (hsign c u (hρt hu))
  have hk : Winds (fun θ => Φ (η θ) 1) 0 :=
    winds_zero_of_convex (convex_closedBall u₀ ρ) (hΦc 1)
      (fun u hu e => by simpa [e] using hdet u hu) hηc hη hηp
  -- the value on the field
  set μ : ℝ → ℂ := fun θ => spinorFactor (r (φ.symm (η θ))) (s (φ.symm (η θ)))
  have heq : ∀ θ, μ θ ^ 2 * Φ (η θ) (w θ) = 1 := fun θ => by
    have hu := hη θ
    have hp : φ.symm (η θ) ∈ φ.source := φ.map_target (hρt hu)
    have hr1 := hrp _ (mem_image_of_mem _ hu)
    have he := surfaceVel_eq_chartVel (L := L) hι (IsManifold.chart_mem_maximalAtlas c) hp Y
    rw [φ.right_inv (hρt hu)] at he
    simp only [hΦ, hT, hw]
    rw [← he, ← normal_mul, ← eq_spinorFactor (hv _ hu) hr1.1 hr1.2 (hs θ)]
    exact hY θ
  have hw0 : ∀ θ, w θ ≠ 0 := fun θ e => by
    have h := heq θ
    have e0 : Φ (η θ) 0 = 0 := by simp [hΦ, normal_eq]
    simp [e, e0] at h
  obtain ⟨j, hj⟩ := exists_winds hYc hw0 fun θ => by simp only [hw, hηp θ]
  have hfam := winds_linear_family (Φ := fun θ => Φ (η θ))
    (fun θ x y => by simp only [hΦ, map_add, normal_add])
    (fun θ a x => by
      simp only [hΦ]
      rw [map_smul, normal_smul, Complex.real_smul])
    (fun x => (hΦc x).comp_continuous hηc hη) (fun x θ => by simp only [hηp θ]) hτ
    (fun θ => hdet _ (hη θ)) hk hj fun θ => by simp only [hw, hηp θ]
  rw [zero_add] at hfam
  have hμ : Winds (fun θ => Φ (η θ) (w θ)) (-2 * m) := by
    refine (congrArg (Winds · (-2 * m)) (funext fun θ => ?_)).mp (winds_zpow hm (-2))
    rw [zpow_neg, zpow_ofNat]
    exact (eq_inv_of_mul_eq_one_right (heq θ)).symm
  have hjm : τ * j = -2 * m := hfam.unique hμ
  have hjeq : -2 * τ * m = j := by
    rcases hτ with rfl | rfl <;> linarith
  exact hjeq ▸ hj

omit [IsManifold (𝓡 3) ∞ M] in
/-- In every chart a power about a point turns as often about it. -/
theorem eventually_winds_component {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {q : S} (hqφ : q ∈ φ.source) {V : Set S}
    (hV : V ∈ 𝓝 q) {E : ℂ → ℂ} (hE : Continuous E) (hE0 : ∀ ζ, E ζ ≠ 0) {Y : S → ℂ} {j : ℤ}
    (hY : ∀ p ∈ V, TransverseField.component Y φ p = (φ p - φ q) ^ j * E (φ p)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Winds (fun θ => TransverseField.component Y (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + t * rim θ))) j := by
  set ψ := chartAt ℂ q
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  have hqψ := mem_chart_source ℂ q
  set z₀ := ψ q
  set G : ℂ → ℂ := φ ∘ ψ.symm
  have hd0 := ChartChange.deriv_ne_zero hψ hφ hqψ hqφ
  have hG : HasFDerivAt G ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv G z₀)).restrictScalars ℝ) z₀ :=
    ((ChartChange.hasStrictDerivAt hψ hφ hqψ hqφ).hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ ψ.target ∧ ψ.symm z ∈ φ.source ∩ V := by
    filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hqψ),
      (ψ.continuousAt_symm (ψ.map_source hqψ)).preimage_mem_nhds (t := φ.source ∩ V) (by
        rw [ψ.left_inv hqψ]
        exact inter_mem (φ.open_source.mem_nhds hqφ) hV)] with z h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hGc : ContinuousOn G (ball z₀ δ) :=
    φ.continuousOn.comp (ψ.continuousOn_symm.mono fun z hz => (hball z hz).1)
      fun z hz => (hball z hz).2.1
  set μ : ℂ → ℂ := fun z => deriv (ψ ∘ φ.symm) (φ (ψ.symm z)) * E (G z)
  have hμc : ContinuousOn μ (ball z₀ δ) :=
    ((ChartChange.continuousOn_deriv hφ hψ).comp
      (ψ.continuousOn_symm.mono fun z hz => (hball z hz).1)
      fun z hz => ⟨(hball z hz).2.1, ψ.map_target (hball z hz).1⟩).mul (hE.comp_continuousOn hGc)
  have hμ0 : ∀ z ∈ ball z₀ δ, μ z ≠ 0 := fun z hz => mul_ne_zero
    (ChartChange.deriv_ne_zero hφ hψ (hball z hz).2.1 (ψ.map_target (hball z hz).1)) (hE0 _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
    eventually_winds_fderiv (isOpen_ball.mem_nhds (mem_ball_self hδ)) hGc hG (σ := 1) (Or.inl rfl)
      (by
        have hn := Complex.normSq_pos.2 hd0
        simp [Complex.normSq_apply] at hn ⊢
        linarith)] with t ht htδ hw
  rw [mem_Ioi] at ht
  set η : ℝ → ℂ := fun θ => z₀ + t * rim θ
  have hη : ∀ θ, η θ ∈ ball z₀ δ := fun θ => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul_rim ht.le]
    exact htδ
  have hμw : Winds (fun θ => μ (η θ)) 0 := winds_zero_of_convex (convex_ball z₀ δ) hμc hμ0
    (continuous_const.add (continuous_const.mul continuous_rim)) hη
    fun θ => by simp only [η, periodic_rim θ]
  have h := hμw.mul (winds_zpow hw.2 j)
  rw [zero_add, mul_one] at h
  refine (congrArg (Winds · j) (funext fun θ => ?_)).mp h
  obtain ⟨hzt, hzs, hzV⟩ := hball _ (hη θ)
  rw [TransverseField.component_change hφ hψ Y hzs (ψ.map_target hzt), hY _ hzV]
  simp only [G, μ, η, z₀, comp_apply, ψ.left_inv hqψ]
  ring

/-- **A field from a lift, drawn to chosen zeros.** -/
theorem exists_field_of_lift (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {W : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L W (chartAt ℂ p₀) u)
    {κ : Type*} [Finite κ] {c q : κ → S} {ρ : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρt : ∀ k, closedBall (chartAt ℂ (c k) (c k)) (ρ k) ⊆ (chartAt ℂ (c k)).target)
    (hd : Pairwise fun k l =>
      Disjoint ((chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (ρ k))
        ((chartAt ℂ (c l)).symm '' closedBall (chartAt ℂ (c l) (c l)) (ρ l)))
    (hq : ∀ k, q k ∈ (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k))
    {s : M → ℂ × ℂ}
    (hs : ContinuousOn (fun p : S => s (ι p))
      (⋃ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k))ᶜ)
    (hsp : ∀ p ∉ ⋃ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k),
      IsSpinor (L (ι p) (W (ι p))) (s (ι p)) ∧ s (ι p) ≠ 0)
    {r : κ → M → ℂ × ℂ}
    (hr : ∀ k, ContinuousOn (fun p : S => r k (ι p))
      ((chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (ρ k)))
    (hrp : ∀ k, ∀ p ∈ (chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (ρ k),
      IsSpinor (L (ι p) (W (ι p))) (r k (ι p)) ∧ r k (ι p) ≠ 0)
    {m : κ → ℤ}
    (hm : ∀ k, Winds (fun θ => spinorFactor
      (r k (ι ((chartAt ℂ (c k)).symm (chartAt ℂ (c k) (c k) + ρ k * rim θ))))
      (s (ι ((chartAt ℂ (c k)).symm (chartAt ℂ (c k) (c k) + ρ k * rim θ))))) (m k)) :
    ∃ Y : S → ℂ,
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
        ContinuousOn (TransverseField.component Y φ) (φ.source \ range q)) ∧
      (∀ p ∉ range q, Y p ≠ 0) ∧
      (∀ p ∉ ⋃ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k),
        normal (s (ι p)) (surfaceVel ι L p (Y p)) = 1) ∧
      ∀ k, ∀ᶠ t : ℝ in 𝓝[>] 0, Winds (fun θ => TransverseField.component Y (chartAt ℂ (q k))
        ((chartAt ℂ (q k)).symm (chartAt ℂ (q k) (q k) + t * rim θ))) (-2 * τ * m k) := by
  classical
  set φ : κ → OpenPartialHomeomorph S ℂ := fun k => chartAt ℂ (c k)
  set B : κ → Set S := fun k => (φ k).symm '' ball (φ k (c k)) (ρ k)
  set D : κ → Set S := fun k => (φ k).symm '' closedBall (φ k (c k)) (ρ k)
  set O : Set S := (⋃ k, B k)ᶜ
  have hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := fun k =>
    IsManifold.chart_mem_maximalAtlas (c k)
  have hBD : ∀ k, B k ⊆ D k := fun k => image_mono ball_subset_closedBall
  have hDs : ∀ k, ∀ p ∈ D k, p ∈ (φ k).source := fun k p ⟨u, hu, hup⟩ =>
    hup ▸ (φ k).map_target (hρt k hu)
  have hDu : ∀ k, ∀ p ∈ D k, ‖φ k p - φ k (c k)‖ ≤ ρ k := fun k p ⟨u, hu, hup⟩ => by
    rw [← hup, (φ k).right_inv (hρt k hu)]
    simpa [dist_eq_norm] using hu
  have hBo : ∀ k, IsOpen (B k) := fun k => (φ k).symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans (hρt k))
  have hO : ∀ p, p ∈ O ↔ ∀ k, p ∉ B k := fun p => by simp [O]
  -- the field off the discs
  have hex : ∀ p ∈ O, ∃ y, normal (s (ι p)) (surfaceVel ι L p y) = 1 := fun p hp =>
    exists_normal_eq_one hι hsign (hsp p hp)
  choose! Y₀ hY₀ using hex
  have hY₀c : ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y₀ ψ) (ψ.source ∩ O) := fun ψ hψ =>
    continuousOn_component_of_normal (P := id) hι hLc hsign continuousOn_id
      (hs.mono inter_subset_right) (fun p hp => hsp p hp.2) continuousOn_const
      (fun p hp => hY₀ p hp.2) hψ fun p hp => hp.1
  -- the loops round the discs
  set η : κ → ℝ → S := fun k θ => (φ k).symm (φ k (c k) + ρ k * rim θ)
  have hηb : ∀ k θ, φ k (c k) + ρ k * rim θ ∈ closedBall (φ k (c k)) (ρ k) := fun k θ => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul_rim (hρ k).le]
  have hηD : ∀ k θ, η k θ ∈ D k := fun k θ => mem_image_of_mem _ (hηb k θ)
  have hDO : ∀ k, ∀ p ∈ D k, ρ k ≤ ‖φ k p - φ k (c k)‖ → p ∈ O := fun k p hp hle => by
    refine (hO p).2 fun l hl => ?_
    rcases eq_or_ne l k with rfl | hlk
    · obtain ⟨u, hu, hup⟩ := hl
      rw [← hup, (φ l).right_inv (hρt l (ball_subset_closedBall hu)), ← dist_eq_norm] at hle
      exact absurd (mem_ball.1 hu) (not_lt.2 hle)
    · exact disjoint_left.1 (hd hlk) (hBD l hl) hp
  have hηO : ∀ k θ, η k θ ∈ O := fun k θ => hDO k _ (hηD k θ) (by
    rw [(φ k).right_inv (hρt k (hηb k θ)), add_sub_cancel_left, norm_mul_rim (hρ k).le])
  have hηc : ∀ k, Continuous (η k) := fun k => (φ k).continuousOn_symm.comp_continuous
    (continuous_const.add (continuous_const.mul continuous_rim)) fun θ => hρt k (hηb k θ)
  have hw : ∀ k, Winds (fun θ => TransverseField.component Y₀ (φ k) (η k θ)) (-2 * τ * m k) :=
    fun k => winds_component_rim (s := fun p => s (ι p)) hι hLc hτ hsign (hρ k) (hρt k) (hr k)
      (hrp k) (fun θ => (hsp _ (hηO k θ)).1) (fun θ => hY₀ _ (hηO k θ))
      ((hY₀c _ (hφ k)).comp_continuous (hηc k) fun θ => ⟨hDs k _ (hηD k θ), hηO k θ⟩) (hm k)
  have hqB : ∀ k, q k ∈ B k := hq
  have hqn : ∀ k, ‖φ k (q k) - φ k (c k)‖ < ρ k := fun k => by
    obtain ⟨u, hu, hup⟩ := hqB k
    rw [← hup, (φ k).right_inv (hρt k (ball_subset_closedBall hu))]
    simpa [dist_eq_norm] using hu
  choose E hEc hE0 hEw using fun k => exists_factor_fill (hqn k)
    (w := fun u => TransverseField.component Y₀ (φ k) ((φ k).symm u)) (hw k)
  -- the field
  set g : κ → S → ℂ := fun k p => (φ k p - φ k (q k)) ^ (-2 * τ * m k) * E k (φ k p)
  set e : κ → S → ℂ := fun k p => deriv (φ k ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)
  have he : ∀ k p, p ∈ (φ k).source → e k p ≠ 0 := fun k p hp =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas p) (hφ k) (mem_chart_source ℂ p) hp
  set Y : S → ℂ := fun p =>
    if h : ∃ k, p ∈ B k then g h.choose p / e h.choose p else Y₀ p with hYdef
  have hYB : ∀ k, ∀ p ∈ B k, Y p = g k p / e k p := fun k p hp => by
    have hh : ∃ l, p ∈ B l := ⟨k, hp⟩
    have hl : hh.choose = k := by_contra fun hne =>
      disjoint_left.1 (hd hne) (hBD _ hh.choose_spec) (hBD k hp)
    simp only [hYdef, dif_pos hh, hl]
  have hYO : ∀ p ∈ O, Y p = Y₀ p := fun p hp => dif_neg fun ⟨k, hk⟩ => (hO p).1 hp k hk
  have hYD : ∀ k, ∀ p ∈ D k, TransverseField.component Y (φ k) p = g k p := fun k p hp => by
    by_cases hb : p ∈ B k
    · rw [TransverseField.component, hYB k p hb]
      exact mul_div_cancel₀ _ (he k p (hDs k p hp))
    · have hle : ρ k ≤ ‖φ k p - φ k (c k)‖ := not_lt.1 fun hlt =>
        hb ⟨φ k p, by simpa [dist_eq_norm] using hlt, (φ k).left_inv (hDs k p hp)⟩
      have hEp := hEw k (φ k p) (le_antisymm (hDu k p hp) hle)
      rw [(φ k).left_inv (hDs k p hp)] at hEp
      rw [TransverseField.component, hYO p (hDO k p hp hle)]
      exact hEp.symm
  have hgc : ∀ k, ContinuousOn (g k) ((φ k).source \ {q k}) := fun k => by
    have hc : ContinuousOn (φ k) ((φ k).source \ {q k}) := (φ k).continuousOn.mono sdiff_subset
    exact ((hc.sub continuousOn_const).zpow₀ _ fun p hp => Or.inl (sub_ne_zero.2 fun h =>
      hp.2 ((φ k).injOn hp.1 (hDs k _ (hBD k (hqB k))) h))).mul ((hEc k).comp_continuousOn hc)
  refine ⟨Y, fun ψ hψ => ?_, fun p hp => ?_, fun p hp => by rw [hYO p hp]; exact hY₀ p hp,
    fun k => eventually_winds_component (hφ k) (hDs k _ (hBD k (hqB k)))
      ((hBo k).mem_nhds (hqB k)) (hEc k) (hE0 k) fun p hp => hYD k p (hBD k hp)⟩
  · -- continuity on each of the closed pieces
    let F : Option κ → Set S := fun o => o.elim O D
    have hFc : ∀ o, IsClosed (F o) := by
      rintro (_ | k)
      · exact (isOpen_iUnion hBo).isClosed_compl
      · exact ((isCompact_closedBall _ _).image_of_continuousOn
          ((φ k).continuousOn_symm.mono (hρt k))).isClosed
    have hX : ψ.source \ range q ⊆ ⋃ o, (ψ.source \ range q) ∩ F o := fun p hp => by
      by_cases h : p ∈ O
      · exact mem_iUnion.2 ⟨none, hp, h⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 h)
        exact mem_iUnion.2 ⟨some k, hp, hBD k hk⟩
    have hon : ∀ o, ContinuousOn (TransverseField.component Y ψ) ((ψ.source \ range q) ∩ F o) := by
      rintro (_ | k)
      · refine ((hY₀c ψ hψ).mono fun p hp => ⟨hp.1.1, hp.2⟩).congr fun p hp => ?_
        simp only [TransverseField.component, hYO p hp.2]
      · have hsub : ∀ p ∈ (ψ.source \ range q) ∩ D k, p ∈ (φ k).source \ {q k} := fun p hp =>
          ⟨hDs k p hp.2, fun h => hp.1.2 ⟨k, (mem_singleton_iff.1 h).symm⟩⟩
        refine (((ChartChange.continuousOn_deriv (hφ k) hψ).mono fun p hp =>
          ⟨(hsub p hp).1, hp.1.1⟩).mul ((hgc k).mono hsub)).congr fun p hp => ?_
        rw [TransverseField.component_change (hφ k) hψ Y (hsub p hp).1 hp.1.1, hYD k p hp.2]
        rfl
    intro p hp
    refine ContinuousWithinAt.mono ?_ hX
    rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
    intro o
    by_cases h : p ∈ F o
    · exact hon o p ⟨hp, h⟩
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        h ((hFc o).closure_subset (closure_mono inter_subset_right hc))
  · by_cases h : p ∈ O
    · rw [hYO p h]
      intro e0
      have h1 := hY₀ p h
      rw [e0, show surfaceVel ι L p 0 = 0 by
        simpa using surfaceVel_smul (ι := ι) (L := L) p 0 0] at h1
      simp [normal_eq] at h1
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 h)
      have hps := hDs k p (hBD k hk)
      rw [hYB k p hk]
      exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.2 fun h' =>
        hp ⟨k, ((φ k).injOn hps (hDs k _ (hBD k (hqB k))) h').symm⟩)) (hE0 k _)) (he k p hps)

end FloerAnalysis.SpinPairing
