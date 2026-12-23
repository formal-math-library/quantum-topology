/-
The length of an end of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Ends.CurveEnds
import Canon.Lemmas.EmbeddedContact.Ends.HalfCylinderLimit
import Canon.Lemmas.EmbeddedContact.Ends.TubeCover
import Canon.Lemmas.EmbeddedContact.Ends.TubeLift
import Canon.Lemmas.EmbeddedContact.Ends.TubeTurned
import Canon.Lemmas.EmbeddedContact.Flat.TubeCriterion
import Canon.Lemmas.EmbeddedContact.SheetedEnd.TamedTube
import Canon.Lemmas.EmbeddedContact.WeightedCurve.HeightIntegral
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Pieces
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PolarPoint
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The length of an end

In logarithmic coordinates an end of a holomorphic curve is close to the half-cylinder over a cover
of a closed orbit. So the integral of `ds ∧ α` over its part between two large heights is close to
the difference of the heights times the period of the cover.

## Main results

* `EmbeddedContact.exists_isHalfCylinder_of_isEnd`: an end in coordinates near its orbit.
* `EmbeddedContact.tendsto_integral_end`: the length of an end.
-/

open Filter Manifold3 MeasureTheory Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section Form

/-- A one-form near a half-cylinder, multiplied with the derivative of the height. -/
private theorem tendsto_form {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ}
    {w : ℝ × ℝ → ℝ × ℝ × ℂ} (hw : Ends.IsHalfCylinder K s₀ w) (hK : Ends.IsTubeStructure K)
    {A : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ} (hA : Continuous A) (hA1 : ∀ θ h, A (θ + 1, h) = A (θ, h)) {c : ℝ}
    (hc : ∀ θ, A (θ, 0) (1, 0) = c) :
    Tendsto (fun z => (fderiv ℝ w z (1, 0)).1 * A (w z).2 (fderiv ℝ w z (0, 1)).2 -
      (fderiv ℝ w z (0, 1)).1 * A (w z).2 (fderiv ℝ w z (1, 0)).2)
      (comap Prod.fst atTop) (𝓝 c) := by
  have h1 : Tendsto (fun z => ((w z).2.2, fderiv ℝ w z (1, 0), fderiv ℝ w z (0, 1)))
      (comap Prod.fst atTop) (𝓝 (0, (1, 0, 0), (0, 1, 0))) :=
    hw.tendsto.snd_nhds.prodMk_nhds ((hw.tendsto_fderiv hK _).prodMk_nhds (hw.tendsto_fderiv hK _))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h2 := Ends.eventually_forall_of_periodic (a₀ := ((0 : ℂ), ((1, 0, 0) : ℝ × ℝ × ℂ),
    ((0, 1, 0) : ℝ × ℝ × ℂ))) (P := fun θ y => dist (y.2.1.1 * A (θ, y.1) y.2.2.2 -
      y.2.2.1 * A (θ, y.1) y.2.1.2) c < ε) (fun θ => ?_) fun y θ => by simp only [hA1]
  · filter_upwards [h1.eventually h2] with z hz
    exact hz (w z).2.1
  · have h3 : Continuous fun x : (ℂ × (ℝ × ℝ × ℂ) × ℝ × ℝ × ℂ) × ℝ =>
        x.1.2.1.1 * A (x.2, x.1.1) x.1.2.2.2 - x.1.2.2.1 * A (x.2, x.1.1) x.1.2.1.2 := by
      fun_prop
    have h4 := h3.tendsto ((0, (1, 0, 0), (0, 1, 0)), θ)
    simp only [one_mul, zero_mul, sub_zero, hc] at h4
    exact h4.eventually (ball_mem_nhds _ hε)

end Form

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M}

/-- The two-form `a ds ∧ α` on a plane with a linear parametrisation. -/
private theorem tamingForm_mul (a : ℝ) (x : M) (V : ℂ →L[ℝ] ℝ × Space) (h : ℂ) :
    tamingForm α a 0 x (V h) (V (h * Complex.I)) =
      ‖h‖ ^ 2 * tamingForm α a 0 x (V 1) (V Complex.I) := by
  have h1 (z : ℂ) : V z = z.re • V 1 + z.im • V Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg V (by simp)
  rw [h1 h, h1 (h * Complex.I), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [tamingForm, ← contactCovector_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, map_add, map_smul, smul_eq_mul]
  simp
  ring

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
private theorem endPoint_planeMap (ψ : ℂ → ℝ × M) (s t : ℝ) :
    (planeMap {0} ψ).endPoint (0 : ℂ) 1 (Real.exp (-(2 * Real.pi * s)), t) = discPoint (s, t) := by
  refine (zero_add (_ : ℂ)).trans ?_
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  simp
  ring

/-- The contact form in coordinates near a closed orbit. -/
private theorem exists_form (hα : IsContactForm o α) {γ : ℝ → M} (hγ : IsReebTrajectory α γ)
    {Y : M → ℝ × Space →L[ℝ] ℝ × Space} {c T : ℝ} {Ψ : ℝ × ℂ → M}
    {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hΨ : Ends.IsTube Y (fun t => γ (c * t)) T Ψ K) :
    ∃ A : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ, Continuous A ∧ (∀ θ h, A (θ + 1, h) = A (θ, h)) ∧
      (∀ θ, A (θ, 0) (1, 0) = c * T) ∧
        ∀ p v, contactCovector α (Ψ p) (Ends.modelDeriv Ψ p v) = A p v := by
  refine ⟨fun p => (contactCovector α (Ψ p)).comp (Ends.modelDeriv Ψ p), continuous_clm_apply.2
    fun v => (Flat.contDiff_contactCovector hα.1 hΨ.contMDiff v).continuous, fun θ h => ?_,
    fun θ => ?_, fun p v => rfl⟩
  · have h2 := Ends.tubeDeriv_add_one (T := T) hΨ.contMDiff hΨ.map_add_one θ h
    refine ContinuousLinearMap.ext fun v => ?_
    have h3 : Ends.modelDeriv Ψ (θ + 1, h) v = Ends.modelDeriv Ψ (θ, h) v :=
      (Prod.ext_iff.1 (DFunLike.congr_fun h2 (0, v))).2
    change contactCovector α (Ψ (θ + 1, h)) (Ends.modelDeriv Ψ (θ + 1, h) v) = _
    rw [h3, hΨ.map_add_one]
    rfl
  · have h1 : HasFDerivAt (fun θ : ℝ => (θ, (0 : ℂ))) ((ContinuousLinearMap.id ℝ ℝ).prod 0) θ :=
      (hasFDerivAt_id θ).prodMk (hasFDerivAt_const 0 θ)
    have h2 := (hΨ.contMDiff.mdifferentiable (by simp) (θ, (0 : ℂ))).hasMFDerivAt.comp θ
      h1.hasMFDerivAt
    have h3 : Ψ ∘ (fun θ => (θ, (0 : ℂ))) = fun θ => γ (0 + c * T * θ) :=
      funext fun θ => (hΨ.map_zero θ).trans (congrArg γ (by ring))
    have h4 := Parametrisation.form_velocity hγ 0 (c * T) θ
    rw [h3] at h2
    rw [h2.mfderiv] at h4
    refine (contactCovector_apply _ _).trans (Eq.trans ?_ h4)
    rw [congrFun h3.symm θ]
    rfl

variable [T2Space M] [CompactSpace M]

section End

variable (hα : IsContactForm o α) (hX : IsTamedStructure α X) {ψ : ℂ → ℝ × M}
  (hψ : IsHolomorphicMap X (ball 0 1 \ {0}) ψ) {σ : ℤˣ} {C : Set M} {k : ℕ}
  (he : (planeMap {0} ψ).IsEnd α (0 : ℂ) σ C k) {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T)
  (hC : range γ = C)
include hα hX hψ he hγ hC

/-- **An end in coordinates** near its orbit is a half-cylinder. -/
theorem exists_isHalfCylinder_of_isEnd : ∃ Ψ K s₀ w t₀,
    Ends.IsTube (Ends.turned σ X) (fun t => γ ((σ : ℤ) * t)) (k * T) Ψ K ∧
      Ends.IsHalfCylinder K s₀ w ∧ ∀ z : ℝ × ℝ, s₀ < z.1 → ψ (discPoint z) =
        ((σ : ℤ) * (k * T * (w (z - (0, t₀))).1), Ψ (w (z - (0, t₀))).2) := by
  have : IsManifold 𝓘(ℂ) ω (planeMap {0} ψ).Domain := inferInstanceAs (IsManifold 𝓘(ℂ) ω ℂ)
  have hU : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ψ z ∧
      ∀ h, curveDeriv (planeMap ∅ ψ) z (Complex.I * h) =
        X (ψ z).2 (curveDeriv (planeMap ∅ ψ) z h) :=
    mem_of_superset (sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 one_pos) {0}) fun z hz =>
      ⟨hψ.1.contMDiffAt (hU.mem_nhds hz), hψ.2 z hz⟩
  obtain ⟨_, t₀, hv⟩ := Ends.exists_isEndMap_of_isEnd hX.apply_apply (u := planeMap {0} ψ)
    h1 hα he hγ hC
  obtain ⟨_, _, hΨ₀⟩ := hX.exists_isTube hα hγ
  have hΨ := (hΨ₀.cover he.1).turned σ
  obtain ⟨s₀, w, hw, hvw⟩ := hΨ.exists_isHalfCylinder (mul_pos (Nat.cast_pos.2 he.1) hγ.1) hv
  refine ⟨_, _, s₀, w, t₀, hΨ, hw, fun z hz => ?_⟩
  have h2 : (planeMap {0} ψ).endPoint (0 : ℂ) 1 (Real.exp (-(2 * Real.pi * (z - (0, t₀)).1)),
      (z - (0, t₀)).2 + t₀) = discPoint z :=
    (endPoint_planeMap ..).trans (congrArg discPoint (by simp))
  have h3 := (congrArg (fun ζ : ℂ => (((σ : ℤ) : ℝ) * (ψ ζ).1, (ψ ζ).2)) h2.symm).trans
    (hvw (z - (0, t₀)) (by simpa using hz))
  refine Prod.ext ?_ (Prod.ext_iff.1 h3).2
  refine Eq.trans ?_ (congrArg (((σ : ℤ) : ℝ) * ·) (Prod.ext_iff.1 h3).1)
  dsimp only
  rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]

/-- **The length of an end**: the area `ds ∧ α` of its parts at large heights tends to the
period. -/
theorem tendsto_integral_end {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρ' : HasCompactSupport ρ) {r : ℝ}
    (hr0 : 0 < r) (hr : r < 1) :
    Tendsto (fun R => ∫ ζ in ball 0 r, tamingDensity α (fun x => ρ ((σ : ℤ) * x.1 - R)) 0 ψ ζ)
      atTop (𝓝 (k * T * ∫ s, ρ s)) := by
  have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hU : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hT : 0 < k * T := mul_pos (Nat.cast_pos.2 he.1) hγ.1
  obtain ⟨Ψ, K, s₁, w, t₀, hΨ, hw, hψw⟩ := exists_isHalfCylinder_of_isEnd hα hX hψ he hγ hC
  obtain ⟨A, hA, hA1, hA0, hAα⟩ := exists_form hα hγ.2.1 hΨ
  let τ : ℝ × ℝ := (0, t₀)
  -- the derivative of the half-cylinder
  let s₂ := max s₁ 0
  let h (z : ℝ × ℝ) : ℂ := -(2 * Real.pi) * discPoint z
  have hopen : IsOpen {z : ℝ × ℝ | s₁ < z.1} := isOpen_lt continuous_const continuous_fst
  have hball (z : ℝ × ℝ) (hz : 0 < z.1) : discPoint z ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [mem_ball_zero_iff, norm_discPoint, Real.exp_lt_one_iff]
    have := mul_pos Real.two_pi_pos hz
    exact neg_lt_zero.2 this
  have hwd (z : ℝ × ℝ) (hz : s₁ < z.1) :
      HasFDerivAt (fun y => w (y - τ)) (fderiv ℝ w (z - τ)) z :=
    (((hw.contDiffOn.contDiffAt (hopen.mem_nhds (by simpa [τ] using hz))).differentiableAt
      (by simp)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const τ)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
  have hd (z : ℝ × ℝ) (hz : s₂ < z.1) (e : ℝ × ℝ) :
      curveDeriv (planeMap ∅ ψ) (discPoint z) (h z * (e.1 + e.2 * Complex.I)) =
        ((σ : ℤ) * (k * T * (fderiv ℝ w (z - τ) e).1),
          Ends.modelDeriv Ψ (w (z - τ)).2 (fderiv ℝ w (z - τ) e).2) := by
    obtain ⟨hz1, hz0⟩ := max_lt_iff.1 hz
    have h1 := (hψ.1.contMDiffAt (hU.mem_nhds (hball z hz0))).mdifferentiableAt (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun ζ => (ψ ζ).1) (discPoint z)
      ((planeMap ∅ ψ).heightDeriv (discPoint z)) := h1.fst.hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun ζ => (ψ ζ).2) (discPoint z)
      ((planeMap ∅ ψ).projDeriv (discPoint z)) := h1.snd.hasMFDerivAt
    have h4 := (h2.comp z (hasFDerivAt_discPoint z).hasMFDerivAt).mfderiv
    have h5 := (h3.comp z (hasFDerivAt_discPoint z).hasMFDerivAt).mfderiv
    have h6 := hwd z hz1
    have h7 : (fun y => ψ (discPoint y)) =ᶠ[𝓝 z] fun y =>
        ((σ : ℤ) * (k * T * (w (y - τ)).1), Ψ (w (y - τ)).2) :=
      eventually_of_mem (hopen.mem_nhds hz1) hψw
    have h8 := ((h6.fst.const_mul (k * T)).const_mul ((σ : ℤ) : ℝ)).congr_of_eventuallyEq
      (h7.fun_comp Prod.fst)
    have h9 := ((hΨ.contMDiff.mdifferentiable (by simp) (w (z - τ)).2).hasMFDerivAt.comp z
      h6.snd.hasMFDerivAt).congr_of_eventuallyEq (h7.fun_comp Prod.snd)
    rw [← Complex.equivRealProdCLM_symm_apply]
    exact Prod.ext
      ((DFunLike.congr_fun h4 e).symm.trans (DFunLike.congr_fun h8.hasMFDerivAt.mfderiv e))
      ((DFunLike.congr_fun h5 e).symm.trans (DFunLike.congr_fun h9.mfderiv e))
  -- the height and the density on the half-cylinder
  let f (z : ℝ × ℝ) : ℝ := k * T * (w (z - τ)).1
  let D (z : ℝ × ℝ) : ℝ := (σ : ℤ) * (k * T) *
    ((fderiv ℝ w (z - τ) (1, 0)).1 * A (w (z - τ)).2 (fderiv ℝ w (z - τ) (0, 1)).2 -
      (fderiv ℝ w (z - τ) (0, 1)).1 * A (w (z - τ)).2 (fderiv ℝ w (z - τ) (1, 0)).2)
  have hτ : Tendsto (fun z => z - τ) (comap Prod.fst atTop) (comap Prod.fst atTop) := by
    refine tendsto_comap_iff.2 ((tendsto_comap (f := Prod.fst)).congr fun z => ?_)
    exact (sub_zero z.1).symm
  have hτs : MapsTo (fun z => z - τ) {z : ℝ × ℝ | s₁ < z.1} {z : ℝ × ℝ | s₁ < z.1} :=
    fun z hz => by simpa [τ] using hz
  have hwτ : ContDiffOn ℝ ∞ (fun z => w (z - τ)) {z | s₁ < z.1} :=
    hw.contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn hτs
  have hf : ContDiffOn ℝ 1 f {z | s₁ < z.1} :=
    (contDiffOn_const.mul hwτ.fst).of_le (WithTop.coe_le_coe.2 le_top)
  have hf' : Tendsto (fun z => fderiv ℝ f z (1, 0)) (comap Prod.fst atTop) (𝓝 (k * T)) := by
    have h1 := (((hw.tendsto_fderiv hΨ.isTubeStructure (1, 0)).comp hτ).fst_nhds).const_mul (k * T)
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [(eventually_gt_atTop s₁).comap Prod.fst] with z hz
    exact (DFunLike.congr_fun ((hwd z hz).fst.const_mul (k * T)).fderiv (1, 0)).symm
  have hD : ContinuousOn D {z | s₁ < z.1} := by
    have h1 : ContinuousOn (fun z => fderiv ℝ w (z - τ)) {z | s₁ < z.1} :=
      (hw.contDiffOn.continuousOn_fderiv_of_isOpen hopen (by simp)).comp (by fun_prop) hτs
    have h2 := hA.comp_continuousOn hwτ.continuousOn.snd
    have h3 (e : ℝ × ℝ) := h1.clm_apply (continuousOn_const (c := e))
    exact continuousOn_const.mul (((h3 (1, 0)).fst.mul (h2.clm_apply (h3 (0, 1)).snd)).sub
      ((h3 (0, 1)).fst.mul (h2.clm_apply (h3 (1, 0)).snd)))
  have hD' : Tendsto D (comap Prod.fst atTop) (𝓝 (k * T * (k * T))) := by
    have h1 := ((tendsto_form hw hΨ.isTubeStructure hA hA1 hA0).comp hτ).const_mul
      ((σ : ℤ) * (k * T))
    have h2 : (σ : ℤ) * (k * T) * ((σ : ℤ) * (k * T)) = k * T * (k * T) := by
      rw [mul_mul_mul_comm, hσ, one_mul]
    exact h2 ▸ h1
  -- the integrand
  have hF (z : ℝ × ℝ) (hz : s₂ < z.1) (R : ℝ) : (2 * Real.pi * ‖discPoint z‖) ^ 2 •
      tamingDensity α (fun x => ρ ((σ : ℤ) * x.1 - R)) 0 ψ (discPoint z) = ρ (f z - R) * D z := by
    have h1 : ‖h z‖ = 2 * Real.pi * ‖discPoint z‖ := by
      simp [h, abs_of_pos Real.pi_pos]
    have h2 : (σ : ℤ) * (ψ (discPoint z)).1 = f z := by
      rw [hψw z (max_lt_iff.1 hz).1, ← mul_assoc, hσ, one_mul]
    have h3 := hd z hz (1, 0)
    have h4 := hd z hz (0, 1)
    rw [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, mul_one] at h3
    rw [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_add] at h4
    have h5 : (ψ (discPoint z)).2 = Ψ (w (z - τ)).2 := by rw [hψw z (max_lt_iff.1 hz).1]
    rw [← h1, smul_eq_mul]
    refine (tamingForm_mul _ _ _ _).symm.trans ?_
    simp only [h2, h3, h4, h5, tamingForm, ← contactCovector_apply, hAα, zero_mul, add_zero, D]
    ring
  -- the rest of the disc
  have hS₀ : 0 < -Real.log r / (2 * Real.pi) :=
    div_pos (neg_pos.2 (Real.log_neg hr0 hr)) Real.two_pi_pos
  obtain ⟨s₃, ⟨hs₂, hs₃⟩, h2⟩ := (((eventually_ge_atTop s₂).and
    (eventually_ge_atTop (-Real.log r / (2 * Real.pi)))).and
      (tendsto_integral_height hT hf hf' hD hD' hρ hρ')).exists
  obtain ⟨L, -, hL⟩ := hρ'.exists_pos_le_norm
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (K := Icc (-Real.log r / (2 * Real.pi)) s₃ ×ˢ Icc (0 : ℝ) 1)
    (f := fun z => (σ : ℤ) * (ψ (discPoint z)).1) (continuousOn_const.mul
      ((hψ.1.continuousOn.comp
        (fun z _ => (hasFDerivAt_discPoint z).continuousAt.continuousWithinAt)
          fun z hz => hball z (hS₀.trans_le hz.1.1)).fst))
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (B + L)] with R hR
  rw [setIntegral_ball_eq_discPoint _ hr0 0, zero_add]
  refine (setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ico) fun z hz =>
    (hF z (hs₂.trans_lt hz.1) R).symm).trans ?_
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ico) (prod_mono (Ioi_subset_Ioi hs₃) Subset.rfl)
      fun z hz => ?_).symm
  have h3 := hB (mem_image_of_mem _ (show z ∈ Icc (-Real.log r / (2 * Real.pi)) s₃ ×ˢ Icc (0 : ℝ) 1
    from ⟨⟨hz.1.1.le, not_lt.1 fun h => hz.2 ⟨h, hz.1.2⟩⟩, Ico_subset_Icc_self hz.1.2⟩))
  have h4 : ρ ((σ : ℤ) * (ψ (discPoint z)).1 - R) = 0 :=
    hL _ ((show L ≤ -((σ : ℤ) * (ψ (discPoint z)).1 - R) by linarith).trans (neg_le_abs _))
  simp [tamingDensity, tamingForm, h4]

end End

end EmbeddedContact
