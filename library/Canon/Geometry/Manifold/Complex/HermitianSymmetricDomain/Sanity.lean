import Canon.Geometry.Manifold.Complex.HermitianSymmetricDomain
import Canon.Geometry.Manifold.Hermitian.Basic.Sanity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ComplexConjugate

/-- The open unit disc is a domain in `ℂ`. -/
theorem isComplexDomain_ball : IsComplexDomain (Metric.ball (0 : ℂ) 1) :=
  ⟨Metric.isOpen_ball, (convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.2 one_pos)⟩

/-- The empty set is not a domain. -/
theorem not_isComplexDomain_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : ¬ IsComplexDomain (∅ : Set E) :=
  fun h ↦ Set.not_nonempty_empty h.2.nonempty

/-- The closed unit disc is not a domain: it is not open. -/
theorem not_isComplexDomain_closedBall : ¬ IsComplexDomain (Metric.closedBall (0 : ℂ) 1) := by
  rintro ⟨ho, -⟩
  rcases isClopen_iff.1 ⟨Metric.isClosed_closedBall, ho⟩ with h | h
  · exact (Metric.nonempty_closedBall.2 zero_le_one).ne_empty h
  · have h2 : (2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := h ▸ mem_univ _
    norm_num [Metric.mem_closedBall] at h2

/-- `ℂ` minus the imaginary axis is open and nonempty but not a domain: it is not connected. -/
theorem not_isComplexDomain_re_ne_zero : ¬ IsComplexDomain {z : ℂ | z.re ≠ 0} := by
  rintro ⟨-, hc⟩
  have h := (hc.isPreconnected.image _ Complex.continuous_re.continuousOn).Icc_subset
    (a := -1) (b := 1) ⟨-1, by simp, by simp⟩ ⟨1, by simp, by simp⟩
  obtain ⟨z, hz, hz0⟩ := h (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
  exact hz hz0

/-- A hermitian symmetric space of dimension `0` (a point) is not irreducible. -/
theorem not_isIrreducibleHermitianSymmetricSpace_finZero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin 0 → ℂ) M] [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)] :
    ¬ IsIrreducibleHermitianSymmetricSpace (Fin 0 → ℂ) M :=
  fun h ↦ by simpa using h.1

/-- Every hermitian symmetric space of dimension `1` is irreducible. -/
theorem isIrreducibleHermitianSymmetricSpace_of_dim_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
    (h : IsHermitianSymmetricSpace ℂ M) : IsIrreducibleHermitianSymmetricSpace ℂ M := by
  refine ⟨by simp, h, ?_⟩
  rintro ⟨E₁, E₂, _, _, _, _, _, _, M₁, M₂, _, _, _, _, _, _, _, _, e, h₁, h₂, hsum, -⟩
  rw [Module.finrank_self] at hsum
  omega

/-- The empty space is not an irreducible hermitian symmetric space. -/
theorem not_isIrreducibleHermitianSymmetricSpace_of_isEmpty {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)] [IsEmpty M] :
    ¬ IsIrreducibleHermitianSymmetricSpace ℂ M :=
  fun h ↦ h.2.1.2.1.toNonempty.elim isEmptyElim

/-- Flat `ℂ` is an irreducible hermitian symmetric space. -/
theorem isIrreducibleHermitianSymmetricSpace_complex :
    IsIrreducibleHermitianSymmetricSpace ℂ ℂ :=
  isIrreducibleHermitianSymmetricSpace_of_dim_one
    Manifold.Hermitian.Sanity.isHermitianSymmetricSpace_complex

/-- The coordinate equivalence `ℂ² ≃ ℂ × ℂ`, `ℂ`-linear. -/
noncomputable def euclideanFinTwoEquiv : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] ℂ × ℂ :=
  (EuclideanSpace.equiv (Fin 2) ℂ).trans (ContinuousLinearEquiv.finTwoArrow ℂ ℂ)

/-- Flat `ℂ²` is not irreducible: the coordinates carry it to the product of two copies of flat
`ℂ`. -/
theorem not_isIrreducibleHermitianSymmetricSpace_euclideanSpace_fin_two :
    ¬ IsIrreducibleHermitianSymmetricSpace (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) := by
  set L := euclideanFinTwoEquiv
  have hC := Manifold.Hermitian.Sanity.isHermitianSymmetricSpace_complex
  refine fun h ↦ h.2.2 ⟨ℂ, ℂ, _, _, _, _, _, _, ℂ, ℂ, _, _, _, _, _, _, _, _, L.toEquiv,
    by simp, by simp, by simp, hC, hC, ?_, ?_, ?_⟩
  · have := L.differentiable.mdifferentiable
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
  · have := L.symm.differentiable.mdifferentiable
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
  · intro x (v : EuclideanSpace ℂ (Fin 2)) (w : EuclideanSpace ℂ (Fin 2))
    have h1 : (fun y ↦ (L.toEquiv y).1) =
        ((EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ) := rfl
    have h2 : (fun y ↦ (L.toEquiv y).2) =
        ((EuclideanSpace.proj 1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ) := rfl
    rw [h1, h2, mfderiv_eq_fderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.fderiv]
    change inner ℝ v w = inner ℝ (v 0) (w 0) + inner ℝ (v 1) (w 1)
    simp only [real_inner_eq_re_inner ℂ, PiLp.inner_apply, Fin.sum_univ_two]

/-- `ℂ`, with any hermitian metric, is not a hermitian symmetric domain (Liouville). -/
theorem not_isHermitianSymmetricDomain_complex
    [RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x)] :
    ¬ IsHermitianSymmetricDomain ℂ ℂ := by
  rintro ⟨-, e, hs, he, -, hb⟩
  have hd : Differentiable ℂ e :=
    differentiableOn_univ.1 (mdifferentiableOn_iff_differentiableOn.1 he)
  have hr : range e ⊆ e.target := by
    rintro _ ⟨z, rfl⟩
    exact e.map_source (hs ▸ mem_univ z)
  have h01 := hd.apply_eq_apply_of_bounded (hb.2.subset hr) 0 1
  exact zero_ne_one (e.injOn (hs ▸ mem_univ 0) (hs ▸ mem_univ 1) h01)

/-- In dimension `0`, a hermitian symmetric space (the point) is a hermitian symmetric domain. -/
theorem isHermitianSymmetricDomain_finZero
    [RiemannianBundle (fun x : (Fin 0 → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)]
    (h : IsHermitianSymmetricSpace (Fin 0 → ℂ) (Fin 0 → ℂ)) :
    IsHermitianSymmetricDomain (Fin 0 → ℂ) (Fin 0 → ℂ) := by
  refine ⟨h, OpenPartialHomeomorph.refl _, rfl, mdifferentiableOn_id, mdifferentiableOn_id, ?_⟩
  rw [OpenPartialHomeomorph.refl_target]
  refine ⟨⟨isOpen_univ, convex_univ.isConnected univ_nonempty,
    fun x y ↦ ⟨1, one_mem _, Subsingleton.elim _ _⟩, ⟨0, trivial⟩, 1, one_mem _, one_mul 1, rfl,
    Filter.Eventually.of_forall fun x _ ↦ Subsingleton.elim _ _⟩, ?_⟩
  exact (Metric.isBounded_closedBall (x := (0 : Fin 0 → ℂ)) (r := 0)).subset fun x _ ↦ by
    simp [Subsingleton.elim x 0]

section Bergman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D : Set E} {K K' : E → E → ℂ} {z ζ : E}

/-- The Bergman kernel is unique on `D × D`. -/
theorem IsBergmanKernel.eq_of_isBergmanKernel (hD : MeasurableSet D)
    (hK : IsBergmanKernel μ D K) (hK' : IsBergmanKernel μ D K') (hz : z ∈ D) (hζ : ζ ∈ D) :
    K' z ζ = K z ζ := by
  have h1 : K' ζ z = ∫ w in D, K ζ w * K' w z ∂μ :=
    hK.reproducing _ (hK'.differentiableOn_left z hz) (hK'.memLp_left z hz) ζ hζ
  have h2 : K z ζ = ∫ w in D, K' z w * K w ζ ∂μ :=
    hK'.reproducing _ (hK.differentiableOn_left ζ hζ) (hK.memLp_left ζ hζ) z hz
  rw [hK'.eq_conj z hz ζ hζ, h1, ← integral_conj, h2]
  refine setIntegral_congr_fun hD fun w hw ↦ ?_
  simp only [map_mul]
  rw [hK.eq_conj w hw ζ hζ, hK'.eq_conj z hz w hw, mul_comm]

/-- `bergmanKernel μ D` agrees on `D × D` with every Bergman kernel of `D`. -/
theorem IsBergmanKernel.bergmanKernel_eq (hD : MeasurableSet D) (hK : IsBergmanKernel μ D K)
    (hz : z ∈ D) (hζ : ζ ∈ D) : bergmanKernel μ D z ζ = K z ζ := by
  have h : ∃ K, IsBergmanKernel μ D K := ⟨K, hK⟩
  rw [bergmanKernel, dif_pos h]
  exact hK.eq_of_isBergmanKernel hD h.choose_spec hz hζ

/-- For the zero measure a nonempty `D` has no Bergman kernel: `1 ∈ H(D)` is not reproduced. -/
theorem not_exists_isBergmanKernel_zero (hD : D.Nonempty) :
    ¬ ∃ K, IsBergmanKernel (0 : Measure E) D K := by
  rintro ⟨K, hK⟩
  obtain ⟨z, hz⟩ := hD
  have h := hK.reproducing (fun _ ↦ 1) (differentiableOn_const 1)
    (by rw [Measure.restrict_zero]; exact memLp_measure_zero) z hz
  simp at h

end Bergman

/-- On `ℂ⁰` (a point) with the unit point mass, the Bergman kernel is `1 = 1/vol(D)`. -/
theorem bergmanKernel_dirac_finZero :
    bergmanKernel (Measure.dirac (0 : Fin 0 → ℂ)) univ 0 0 = 1 := by
  refine IsBergmanKernel.bergmanKernel_eq (K := fun _ _ ↦ (1 : ℂ)) MeasurableSet.univ
    ⟨fun _ _ ↦ differentiableOn_const 1, fun _ _ ↦ memLp_const 1, fun _ _ _ _ ↦ by simp, ?_⟩
    (mem_univ _) (mem_univ _)
  intro f _ _ z _
  rw [Subsingleton.elim z 0]
  simp

/-- For the trivial group, `Γ\M` has finite volume iff `M` has finite volume. -/
theorem hasFiniteVolumeQuotient_bot_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] :
    Manifold.HasFiniteVolumeQuotient I (⊥ : Subgroup (Equiv.Perm M)) ↔
      μH[Module.finrank ℝ E] (univ : Set M) < ⊤ := by
  constructor
  · rintro ⟨F, hF, hfin⟩
    have h0 : μH[(Module.finrank ℝ E : ℝ)] Fᶜ = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hF.ae_covers)
      simp only [Set.mem_ofPred_eq, not_exists]
      intro g hg
      rw [Subgroup.smul_def, Subgroup.mem_bot.1 g.2, one_smul] at hg
      exact hx hg
    exact (measure_univ_le_add_compl F).trans_lt (by rwa [h0, add_zero])
  · exact fun h ↦ ⟨univ, .mk' nullMeasurableSet_univ fun x ↦ ⟨1, mem_univ _,
      fun g _ ↦ Subtype.ext (Subgroup.mem_bot.1 g.2)⟩, h⟩

/-- The trivial group: `{1}\ℝ = ℝ` has infinite volume. -/
theorem not_hasFiniteVolumeQuotient_real_bot :
    ¬ Manifold.HasFiniteVolumeQuotient 𝓘(ℝ, ℝ) (⊥ : Subgroup (Equiv.Perm ℝ)) := by
  rw [hasFiniteVolumeQuotient_bot_iff, Module.finrank_self, Nat.cast_one, hausdorffMeasure_real,
    Real.volume_univ]
  exact lt_irrefl _

/-- The group of integer translations `x ↦ x + k` of `ℝ`. -/
def intTranslations : Subgroup (Equiv.Perm ℝ) where
  carrier := {σ | ∃ k : ℤ, ∀ x, σ x = x + k}
  one_mem' := ⟨0, fun x ↦ by simp⟩
  mul_mem' := by
    rintro σ τ ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k + l, fun x ↦ by rw [Equiv.Perm.mul_apply, hk, hl]; push_cast; ring⟩
  inv_mem' := by
    rintro σ ⟨k, hk⟩
    refine ⟨-k, fun x ↦ ?_⟩
    have h := hk (σ⁻¹ x)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
    push_cast
    linarith

/-- `ℤ\ℝ`, the circle, has finite volume: `[0, 1)` is a fundamental domain of volume `1`. -/
theorem hasFiniteVolumeQuotient_intTranslations :
    Manifold.HasFiniteVolumeQuotient 𝓘(ℝ, ℝ) intTranslations := by
  refine ⟨Ico 0 1, IsFundamentalDomain.mk' measurableSet_Ico.nullMeasurableSet fun x ↦ ?_, ?_⟩
  · refine ⟨⟨Equiv.addRight ((-⌊x⌋ : ℤ) : ℝ), -⌊x⌋, fun y ↦ by simp⟩, ?_, ?_⟩
    · change x + ((-⌊x⌋ : ℤ) : ℝ) ∈ Ico 0 1
      rw [← Int.floor_eq_zero_iff, Int.floor_add_intCast]
      omega
    · rintro ⟨σ, k, hk⟩ hσ
      change σ x ∈ Ico 0 1 at hσ
      rw [hk, ← Int.floor_eq_zero_iff, Int.floor_add_intCast] at hσ
      obtain rfl : k = -⌊x⌋ := by omega
      exact Subtype.ext (Equiv.ext fun y ↦ by simp [hk])
  · rw [Module.finrank_self, Nat.cast_one, hausdorffMeasure_real, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
