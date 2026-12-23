/-
The gauge action on the configurations of a spin-c structure is the one of the frame model.
-/
import Canon.Lemmas.Checks.SeibergWitten.Configuration

/-!
# The gauge action on the spinor bundle

Let `S` be the spinor bundle of a spin-c structure on a closed three-manifold with an orthonormal
frame.  A map `γ` to the unit circle acts on the sections of `S` by `γ⁻¹` and on the spin-c
connections by conjugation.  The configurations of the frame model are carried to each other by `γ`
when the sections and the connections they belong to are.

## Main definitions and results

* `Checks.SeibergWitten.IsGaugeTransform γ cov cov' s s'`: the gauge action.
* `Checks.SeibergWitten.IsGaugeField.connection_eq_iff`: the gauge fields of gauge equivalent
  connections.
* `Checks.SeibergWitten.IsGaugeField.gaugeCarries_iff`: the gauge action of the frame model.
-/

open Bundle Set Quaternion Manifold SeibergWitten MeasureTheory Manifold.FrameHodge
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S I]

/-- The gauge transformation `γ`, a map to the unit circle, carries the section `s` and the
connection `cov` to `s' = γ⁻¹ s` and to `γ⁻¹ ∘ ∇ ∘ γ`, which is `∇ + γ⁻¹ dγ`. -/
structure IsGaugeTransform (γ : M → ℂ) (cov cov' : ComplexVectorBundle.Connection I F S)
    (s s' : (x : M) → S x) : Prop where
  /-- The action on sections. -/
  section_eq : ∀ x, s' x = (γ x)⁻¹ • s x
  /-- The action on connections. -/
  connection_eq : ∀ t : (x : M) → S x, CMDiff ∞ (T% t) → ∀ x v,
    cov'.toFun t x v = (γ x)⁻¹ • cov.toFun (γ • t) x v

variable {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x}
  {cov cov' : ComplexVectorBundle.Connection I F S}
  {u : (x : M) → TangentSpace I x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

omit [FiniteDimensional ℝ E] in
/-- The gauge fields of gauge equivalent connections. -/
theorem IsGaugeField.connection_eq_iff (h : IsFrameModel F he c u Φ) {a a' : M → Fin 3 → ℝ}
    (ha : IsGaugeField he u Φ cov a) (ha' : IsGaugeField he u Φ cov' a') {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) :
    (∀ t : (x : M) → S x, CMDiff ∞ (T% t) → ∀ x v,
      cov'.toFun t x v = (γ x)⁻¹ • cov.toFun (γ • t) x v) ↔
    ∀ x i, a' x i = a x i + 2 * ((γ x)⁻¹ * frameDeriv e i γ x).im := by
  have hγ0 : ∀ x, γ x ≠ 0 := fun x => norm_ne_zero_iff.1 (by rw [hγ1]; exact one_ne_zero)
  have hI : ∀ x q, Complex.I • Φ x q = -Φ x (q * imQ (direction he u x)) := fun x q => by
    rw [← h.map_spinorSMul, spinorSMul, ← map_neg]
    simp
  have hre : ∀ x i, (γ x)⁻¹ * frameDeriv e i γ x =
      Complex.I * ((γ x)⁻¹ * frameDeriv e i γ x).im := fun x i => by
    refine Complex.ext ?_ (by simp)
    rw [Complex.inv_eq_conj (hγ1 x), re_conj_mul_frameDeriv hγ hγ1]
    simp
  have hframe : ∀ (ψ : M → ℍ[ℝ]), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → ∀ x i,
      cov'.toFun (fun y => Φ y (ψ y)) x (e i x) -
        (γ x)⁻¹ • cov.toFun (γ • fun y => Φ y (ψ y)) x (e i x) =
      ((a' x i - a x i) / 2 - ((γ x)⁻¹ * frameDeriv e i γ x).im) • Complex.I • Φ x (ψ x) :=
    fun ψ hψ x i => by
      have h1 := congrArg (fun T => T (e i x)) (cov.leibniz_complex (f := γ) (x := x)
        ((((h.contMDiff_iff ψ).2 hψ) x).mdifferentiableAt (by simp))
        ((hγ x).mdifferentiableAt (by simp)))
      have h2 : cov.toFun (γ • fun y => Φ y (ψ y)) x (e i x) =
          γ x • cov.toFun (fun y => Φ y (ψ y)) x (e i x) + frameDeriv e i γ x • Φ x (ψ x) := h1
      have h3 : spinorDeriv he u x (a' x) (ψ x) (fun j => frameDeriv e j ψ x) i =
          spinorDeriv he u x (a x) (ψ x) (fun j => frameDeriv e j ψ x) i -
            ((a' x i - a x i) / 2) • (ψ x * imQ (direction he u x)) := by
        simp only [spinorDeriv]
        module
      have h4 := hre x i
      set m := ((γ x)⁻¹ * frameDeriv e i γ x).im
      rw [h2, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (hγ0 x), one_smul, h4, mul_comm,
        mul_smul, ha.apply_frame ψ hψ, ha'.apply_frame ψ hψ, h3, map_sub, map_smul,
        ← neg_eq_iff_eq_neg.2 (hI x (ψ x)), Complex.coe_smul]
      module
  constructor
  · intro heq x i
    have h1 := hframe (fun _ => 1) contMDiff_const x i
    rw [heq _ ((h.contMDiff_iff _).2 contMDiff_const), sub_self, eq_comm, smul_eq_zero,
      smul_eq_zero_iff_right Complex.I_ne_zero, LinearEquiv.map_eq_zero_iff,
      or_iff_left one_ne_zero] at h1
    linarith
  · intro heq t ht x v
    have h1 : (fun y => Φ y ((Φ y).symm (t y))) = t := funext fun y => (Φ y).apply_symm_apply (t y)
    have h2 : cov'.toFun t x = (γ x)⁻¹ • cov.toFun (γ • t) x := ext_of_frame he fun i => by
      have h3 := hframe _ (h.contMDiff_symm ht) x i
      rw [h1, heq x i, add_sub_cancel_left, mul_div_cancel_left₀ _ two_ne_zero, sub_self, zero_smul,
        sub_eq_zero] at h3
      exact h3
    rw [h2]
    rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **The gauge action.** -/
theorem IsGaugeField.gaugeCarries_iff (h : IsFrameModel F he c u Φ) {a a' : M → Fin 3 → ℝ}
    (ha : IsGaugeField he u Φ cov a) (ha' : IsGaugeField he u Φ cov' a') {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) {s s' : (x : M) → S x}
    (hs : CMDiff ∞ (T% s)) (hs' : CMDiff ∞ (T% s')) :
    GaugeCarries he u γ (configuration h hs ha.contMDiff) (configuration h hs' ha'.contMDiff) ↔
      IsGaugeTransform γ cov cov' s s' := by
  have hψ := h.contMDiff_symm hs
  have hψ' := h.contMDiff_symm hs'
  have hu : CMDiff ∞ (T% u) ∧ ∀ x, u x ≠ 0 := ⟨h.contMDiff_field, h.field_ne_zero⟩
  have hγ' : ContMDiff I 𝓘(ℝ, ℂ) 1 γ := hγ.of_le (by simp)
  have hd := fun i => isWeakFrameDeriv_frameDeriv he i hγ'
  have h1 : IsGaugeTransform γ cov cov' s s' ↔
      (∀ x, (Φ x).symm (s' x) = spinorSMul (direction he u x) (γ x)⁻¹ ((Φ x).symm (s x))) ∧
        ∀ x i, a' x i = a x i + 2 * ((γ x)⁻¹ * frameDeriv e i γ x).im := by
    rw [← ha.connection_eq_iff h ha' hγ hγ1]
    refine ⟨fun hT => ⟨fun x => ?_, hT.2⟩, fun hT => ⟨fun x => ?_, hT.2⟩⟩
    · rw [LinearEquiv.symm_apply_eq, h.map_spinorSMul, LinearEquiv.apply_symm_apply, hT.1]
    · rw [← (Φ x).apply_symm_apply (s' x), hT.1, h.map_spinorSMul, LinearEquiv.apply_symm_apply]
  have hc := coeFn_smoothJet he (hψ.prodMk_space ha.contMDiff)
  have hc' := coeFn_smoothJet he (hψ'.prodMk_space ha'.contMDiff)
  rw [h1]
  constructor
  · rintro ⟨-, -, dγ, hdγ, hae⟩
    have := isOpenPosMeasure_frameVolume he
    have h2 : ∀ᵐ x ∂frameVolume e, ∀ i, dγ i x = frameDeriv e i γ x :=
      ae_all_iff.2 fun i => (hdγ i).ae_eq (hd i)
    have hγi : Continuous fun x => (γ x)⁻¹ := hγ.continuous.inv₀ fun x =>
      norm_ne_zero_iff.1 (by rw [hγ1]; exact one_ne_zero)
    have hn := (contMDiff_imQ_direction hu he).continuous
    have hE : ∀ i, Continuous (frameDeriv e i γ) := fun i =>
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hγ).continuous
    have hψc := hψ.continuous
    have hac := fun i => (continuous_apply i).comp ha.contMDiff.continuous
    have hac' := fun i => (continuous_apply i).comp ha'.contMDiff.continuous
    refine ⟨congrFun ((hψ'.continuous.ae_eq_iff_eq (frameVolume e) ?_).1 ?_), fun x i => congrFun
      (((hac' i).ae_eq_iff_eq (frameVolume e) ((hac i).add (continuous_const.mul
        (Complex.continuous_im.comp (hγi.mul (hE i)))))).1 ?_) x⟩
    · exact hψc.mul ((Quaternion.continuous_coe.comp (Complex.continuous_re.comp hγi)).sub
        ((Complex.continuous_im.comp hγi).smul hn))
    · filter_upwards [hae, hc, hc'] with x hx hcx hcx'
      rw [configuration, configuration, hcx, hcx'] at hx
      exact hx.1
    · filter_upwards [hae, h2, hc, hc'] with x hx hdx hcx hcx'
      rw [configuration, configuration, hcx, hcx'] at hx
      exact (hx.2 i).trans (by rw [hdx i]; rfl)
  · rintro ⟨hT, hT'⟩
    refine ⟨⟨memFrameL2Sobolev_of_contMDiff he 2 hγ, ae_of_all _ hγ1⟩, hu, _, hd, ?_⟩
    filter_upwards [hc, hc'] with x hx hx'
    rw [configuration, configuration, hx, hx']
    exact ⟨hT x, hT' x⟩

end Checks.SeibergWitten
