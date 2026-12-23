/-
The reducible configurations are those with vanishing spinor.
-/
import Canon.Lemmas.Checks.SeibergWitten.GaugeAction
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.SeibergWitten.GaugeGroup.Regularity
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Irreducible configurations

A configuration on a connected closed three-manifold is irreducible when only the constant gauge
transformation `1` fixes it.  These are the configurations whose spinor does not vanish.

## Main results

* `Checks.SeibergWitten.isIrreducible_iff`: the reducible configurations are those with vanishing
  spinor.
* `Checks.SeibergWitten.IsGaugeField.isIrreducible_iff`: the configuration of a section of the
  spinor bundle and a spin-c connection is irreducible when no smooth gauge transformation other
  than `1` fixes both.
-/

open Bundle Set Quaternion Manifold SeibergWitten MeasureTheory Manifold.FrameHodge Module
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- A unit complex number that fixes a spinor other than zero is `1`. -/
theorem eq_one_of_spinorSMul_eq {n : Fin 3 → ℝ} {z : ℂ} {ψ : ℍ[ℝ]} (hz : ‖z‖ = 1) (hψ : ψ ≠ 0)
    (h : spinorSMul n z ψ = ψ) : z = 1 := by
  have h1 : (z.re : ℍ[ℝ]) - z.im • imQ n = 1 := mul_left_cancel₀ hψ (h.trans (mul_one ψ).symm)
  have h2 : z.re = 1 := by simpa [imQ_re] using congrArg QuaternionAlgebra.re h1
  have h3 := Complex.sq_norm z
  rw [hz, Complex.normSq_apply, h2, one_pow, one_mul, left_eq_add, mul_self_eq_zero] at h3
  exact Complex.ext h2 h3

/-- A gauge transformation which fixes a configuration is constant. -/
theorem exists_ae_eq_const [PreconnectedSpace M] [Nonempty M] (hE : finrank ℝ E = 3) {γ : M → ℂ}
    {c : Configuration he} (hγ : GaugeCarries he u γ c c) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ x ∂frameVolume e, γ x = z := by
  obtain ⟨hγ, -, dγ, hd, hae⟩ := hγ
  obtain ⟨dγ', ddγ, hd', -, hre⟩ := hγ.exists_derivs hE
  have h0 : ∀ᵐ x ∂frameVolume e, ∀ i, dγ i x = 0 := by
    filter_upwards [hae, hre, hγ.2, ae_all_iff.2 fun i => (hd i).ae_eq (hd' i).1]
      with x h1 h2 h3 h4 i
    have h5 := h1.2 i
    rw [left_eq_add, mul_eq_zero_iff_left two_ne_zero, Complex.inv_eq_conj h3, h4 i] at h5
    rw [h4 i, eq_I_mul_im_mul h3 (h2.1 i), h5]
    simp
  have h1 : ∀ i, IsWeakFrameDeriv he i γ (fun x => Complex.I * (0 : ℝ) * γ x) := fun i =>
    (hd i).congr (ae_eq_refl _) (h0.mono fun x hx => by simp [hx i])
  obtain ⟨γ₀, hs, hs1, hs2, hs3⟩ := exists_smooth_gauge_representative hγ (h := fun _ _ => 0)
    (fun _ => contMDiff_const) h1
  obtain ⟨x₀⟩ := ‹Nonempty M›
  refine ⟨γ₀ x₀, hs1 x₀, hs2.mono fun x hx => hx.trans ?_⟩
  refine eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
    (fun y _ => (hs y).mdifferentiableAt (by simp)) (fun y _ => ?_) (mem_univ x) (mem_univ x₀)
  refine ext_of_frame he fun i => ?_
  change frameDeriv e i γ₀ y = 0
  rw [hs3]
  simp

/-- The gauge transformation `-1` fixes every configuration with vanishing spinor. -/
theorem gaugeCarries_neg_one (hu : CMDiff ∞ (T% u)) (hu0 : ∀ x, u x ≠ 0) {c : Configuration he}
    (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) : GaugeCarries he u (fun _ => -1) c c :=
  ⟨isGaugeTransformation_of_smooth he contMDiff_const (by simp), ⟨hu, hu0⟩, _,
    fun i => isWeakFrameDeriv_frameDeriv he i contMDiff_const, by
      filter_upwards [hc] with x hx
      simp [hx, spinorSMul, frameDeriv_fun_const]⟩

/-- **The reducible configurations are those with vanishing spinor.** -/
theorem isIrreducible_iff [PreconnectedSpace M] [Nonempty M] (hE : finrank ℝ E = 3)
    (hu : CMDiff ∞ (T% u)) (hu0 : ∀ x, u x ≠ 0) (c : Configuration he) :
    IsIrreducible he u c ↔ ¬ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0 := by
  have := isOpenPosMeasure_frameVolume he
  refine ⟨fun h hψ => ?_, fun hψ => ⟨inferInstance, ⟨hu, hu0⟩, fun γ hγ => ?_⟩⟩
  · obtain ⟨x, hx⟩ := (h.2.2 _ (gaugeCarries_neg_one hu hu0 hψ)).exists
    norm_num at hx
  · obtain ⟨z, hz, hγz⟩ := exists_ae_eq_const hE hγ
    obtain ⟨-, -, dγ, -, hae⟩ := hγ
    have h1 : z⁻¹ = 1 := by
      by_contra hne
      refine hψ ?_
      filter_upwards [hae, hγz] with x h1 h2
      by_contra h3
      rw [h2] at h1
      exact hne (eq_one_of_spinorSMul_eq (by rw [norm_inv, hz, inv_one]) h3 h1.1.symm)
    filter_upwards [hγz] with x hx
    rw [hx, inv_eq_one.1 h1]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
  [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S]
  [VectorBundle ℝ F S] [VectorBundle ℂ F S] [ContMDiffVectorBundle ∞ F S I]
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x} {cov : ComplexVectorBundle.Connection I F S}
  {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

/-- **The irreducible configurations are those with trivial stabiliser**, also in the group of
smooth gauge transformations. -/
theorem IsGaugeField.isIrreducible_iff [PreconnectedSpace M] [Nonempty M] (hE : finrank ℝ E = 3)
    (h : IsFrameModel F he c u Φ) {a : M → Fin 3 → ℝ} (ha : IsGaugeField he u Φ cov a)
    {s : (x : M) → S x} (hs : CMDiff ∞ (T% s)) :
    IsIrreducible he u (configuration h hs ha.contMDiff) ↔
      ∀ γ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ → (∀ x, ‖γ x‖ = 1) → IsGaugeTransform γ cov cov s s →
        ∀ x, γ x = 1 := by
  have := isOpenPosMeasure_frameVolume he
  refine ⟨fun hirr γ hγ hγ1 hT => congrFun ((hγ.continuous.ae_eq_iff_eq (frameVolume e)
    continuous_const).1 (hirr.2.2 γ ((ha.gaugeCarries_iff h ha hγ hγ1 hs hs).2 hT))), fun hst => ?_⟩
  rw [Checks.SeibergWitten.isIrreducible_iff hE h.contMDiff_field h.field_ne_zero]
  intro hψ
  obtain ⟨x⟩ := ‹Nonempty M›
  have h2 := hst (fun _ => -1) contMDiff_const (by simp)
    ((ha.gaugeCarries_iff h ha contMDiff_const (by simp) hs hs).1
      (gaugeCarries_neg_one h.contMDiff_field h.field_ne_zero hψ)) x
  norm_num at h2

end Checks.SeibergWitten
