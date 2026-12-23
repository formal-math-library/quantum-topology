import Canon.Geometry.Manifold.FlatConnection.SUnModuli


noncomputable section

namespace FlatConnection.SUnModuli.Agreement

open MeasureTheory Manifold ComplexConjugate
open scoped InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : M → Type*} [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℂ (L x)]
  {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Classical in
theorem l2Inner_eq_ite (s₁ s₂ : Π x, L x) :
    l2Inner Ω s₁ s₂ = if Integrable (fun x => ⟪s₁ x, s₂ x⟫_ℂ) (liouvilleVolume Ω) then
      ∫ x, ⟪s₁ x, s₂ x⟫_ℂ ∂(liouvilleVolume Ω) else 0 := by
  split_ifs with h
  · rfl
  · exact integral_undef h

theorem l2Inner_of_integrable (s₁ s₂ : Π x, L x)
    (h : Integrable (fun x => ⟪s₁ x, s₂ x⟫_ℂ) (liouvilleVolume Ω)) :
    l2Inner Ω s₁ s₂ = ∫ x, ⟪s₁ x, s₂ x⟫_ℂ ∂(liouvilleVolume Ω) := by
  rw [l2Inner_eq_ite, if_pos h]

theorem l2Inner_eq_integral (s₁ s₂ : Π x, L x) :
    l2Inner Ω s₁ s₂ = ∫ x, ⟪s₁ x, s₂ x⟫_ℂ ∂(liouvilleVolume Ω) :=
  rfl

theorem l2Inner_of_not_integrable (s₁ s₂ : Π x, L x)
    (h : ¬ Integrable (fun x => ⟪s₁ x, s₂ x⟫_ℂ) (liouvilleVolume Ω)) : l2Inner Ω s₁ s₂ = 0 := by
  rw [l2Inner_eq_ite, if_neg h]

theorem l2Inner_smul_left (c : ℂ) (s₁ s₂ : Π x, L x) :
    l2Inner Ω (c • s₁) s₂ = conj c * l2Inner Ω s₁ s₂ := by
  simp only [l2Inner, Pi.smul_apply, inner_smul_left]
  exact integral_const_mul _ _

theorem l2Inner_smul_right (c : ℂ) (s₁ s₂ : Π x, L x) :
    l2Inner Ω s₁ (c • s₂) = c * l2Inner Ω s₁ s₂ := by
  simp only [l2Inner, Pi.smul_apply, inner_smul_right]
  exact integral_const_mul _ _

theorem l2Inner_add_left (s₁ s₁' s₂ : Π x, L x)
    (h : Integrable (fun x => ⟪s₁ x, s₂ x⟫_ℂ) (liouvilleVolume Ω))
    (h' : Integrable (fun x => ⟪s₁' x, s₂ x⟫_ℂ) (liouvilleVolume Ω)) :
    l2Inner Ω (s₁ + s₁') s₂ = l2Inner Ω s₁ s₂ + l2Inner Ω s₁' s₂ := by
  simp only [l2Inner, Pi.add_apply, inner_add_left]
  exact integral_add h h'

theorem l2Inner_add_right (s₁ s₂ s₂' : Π x, L x)
    (h : Integrable (fun x => ⟪s₁ x, s₂ x⟫_ℂ) (liouvilleVolume Ω))
    (h' : Integrable (fun x => ⟪s₁ x, s₂' x⟫_ℂ) (liouvilleVolume Ω)) :
    l2Inner Ω s₁ (s₂ + s₂') = l2Inner Ω s₁ s₂ + l2Inner Ω s₁ s₂' := by
  simp only [l2Inner, Pi.add_apply, inner_add_right]
  exact integral_add h h'

theorem sesq_eq_inner_swap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hh : ∀ a, h a a = ((‖a‖ ^ 2 : ℝ) : ℂ)) (a b : V) :
    h a b = ⟪b, a⟫_ℂ := by
  have hh' : ∀ a, h a a = ⟪a, a⟫_ℂ := fun a => by
    rw [hh a, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have e1 := hh' (a + b)
  have e2 := hh' (a + Complex.I • b)
  simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, smul_eq_mul,
    Complex.conj_I, hh'] at e1 e2
  linear_combination (e1 + Complex.I * e2) / 2 +
    (h a b - ⟪b, a⟫_ℂ + ⟪a, b⟫_ℂ - h b a) / 2 * Complex.I_sq

theorem integral_sesq_eq_l2Inner_swap
    (h : Π x, L x →ₗ[ℂ] L x →ₗ⋆[ℂ] ℂ) (hh : ∀ x a, h x a a = ((‖a‖ ^ 2 : ℝ) : ℂ))
    (s₁ s₂ : Π x, L x) : ∫ x, h x (s₁ x) (s₂ x) ∂(liouvilleVolume Ω) = l2Inner Ω s₂ s₁ := by
  simp only [l2Inner, sesq_eq_inner_swap (h _) (hh _)]

theorem l2Inner_eq_integral_sesq_swap
    (h : Π x, L x →ₗ[ℂ] L x →ₗ⋆[ℂ] ℂ) (hh : ∀ x a, h x a a = ((‖a‖ ^ 2 : ℝ) : ℂ))
    (s₁ s₂ : Π x, L x) : l2Inner Ω s₁ s₂ = ∫ x, h x (s₂ x) (s₁ x) ∂(liouvilleVolume Ω) :=
  (integral_sesq_eq_l2Inner_swap h hh s₂ s₁).symm

theorem integral_sesq_eq_l2Inner
    (h : Π x, L x →ₗ⋆[ℂ] L x →ₗ[ℂ] ℂ) (hh : ∀ x a, h x a a = ((‖a‖ ^ 2 : ℝ) : ℂ))
    (s₁ s₂ : Π x, L x) : ∫ x, h x (s₁ x) (s₂ x) ∂(liouvilleVolume Ω) = l2Inner Ω s₁ s₂ := by
  have key : ∀ x (a b : L x), h x a b = ⟪a, b⟫_ℂ := fun x a b =>
    sesq_eq_inner_swap (h x).flip (hh x) b a
  simp only [l2Inner, key]

theorem integral_sesq_self_eq_l2Inner
    (h : Π x, L x →ₗ[ℂ] L x →ₗ⋆[ℂ] ℂ) (hh : ∀ x a, h x a a = ((‖a‖ ^ 2 : ℝ) : ℂ))
    (s : Π x, L x) : ∫ x, h x (s x) (s x) ∂(liouvilleVolume Ω) = l2Inner Ω s s :=
  integral_sesq_eq_l2Inner_swap h hh s s

theorem integral_inner_swap_eq_l2Inner_swap (s₁ s₂ : Π x, L x) :
    (∀ x (a : L x), (innerₛₗ ℂ).flip a a = ((‖a‖ ^ 2 : ℝ) : ℂ)) ∧
      ∫ x, (innerₛₗ ℂ).flip (s₁ x) (s₂ x) ∂(liouvilleVolume Ω) = l2Inner Ω s₂ s₁ := by
  have hh : ∀ x (a : L x), (innerₛₗ ℂ).flip a a = ((‖a‖ ^ 2 : ℝ) : ℂ) := fun x a => by
    rw [LinearMap.flip_apply, innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  exact ⟨hh, integral_sesq_eq_l2Inner_swap (fun _ => (innerₛₗ ℂ).flip) hh s₁ s₂⟩

section Smooth

open Bundle
open scoped ContDiff

variable [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L]
  [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ ℂ L I]
  {Ω' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

theorem integrable_inner_of_smooth
    (P : PrequantumConnection I L Ω') [CompactSpace M]
    [IsFiniteMeasureOnCompacts (liouvilleVolume Ω)] (s₁ s₂ : Π x, L x)
    (h₁ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (s₁ x))
    (h₂ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (s₂ x)) :
    Integrable (fun x => ⟪s₁ x, s₂ x⟫_ℂ) (liouvilleVolume Ω) := by
  have hc := (P.contMDiff_inner s₁ s₂ h₁ h₂).continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (ae_of_all _ fun x => hC x (Set.mem_univ x))⟩

theorem l2Inner_of_smooth
    (P : PrequantumConnection I L Ω') [CompactSpace M]
    [IsFiniteMeasureOnCompacts (liouvilleVolume Ω)] (s₁ s₂ : Π x, L x)
    (h₁ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (s₁ x))
    (h₂ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (s₂ x)) :
    Integrable (fun x => ⟪s₁ x, s₂ x⟫_ℂ) (liouvilleVolume Ω) ∧
      l2Inner Ω s₁ s₂ = ∫ x, ⟪s₁ x, s₂ x⟫_ℂ ∂(liouvilleVolume Ω) :=
  ⟨integrable_inner_of_smooth P s₁ s₂ h₁ h₂,
    l2Inner_of_integrable s₁ s₂ (integrable_inner_of_smooth P s₁ s₂ h₁ h₂)⟩

end Smooth

end FlatConnection.SUnModuli.Agreement
