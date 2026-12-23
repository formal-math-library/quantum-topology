/-
A wider claim than the ellipticity theorem for the Nahm pole boundary condition, which adds
that kernel elements are polyhomogeneous, fails, as we read it, in rough gauges.
-/
import Canon.Gauge.NahmPole.Proofs.NoKnot
import Canon.Lemmas.Gauge.NahmPole.Slab.LargeWeights
import Canon.Lemmas.Gauge.NahmPole.Slab.Rough

/-!
# A wider ellipticity claim for the Nahm pole boundary condition

The wider claim, in the case without knots, is that for every solution with a Nahm pole there is an
open interval of weights in which the linearised equations are Fredholm and their solutions are
polyhomogeneous at the boundary.  The source (Mazzeo and Witten) does not claim this
polyhomogeneity.  The boundary condition leaves the gauge free, and in a gauge that is rough at the
boundary the wider claim fails, for every compact simple group and every principal triple.
`KapustinWitten.nahm_pole_elliptic` therefore has a choice of gauge in its clause without knots.

**The witness.**  On the slab `T³ × [0, 1]` with the flat metric and the product bundle let `s` be
the height.  The one-form `π cot (π s) t₀ dx⁰ + π / sin (π s) (t₁ dx¹ + t₂ dx²)`, with the zero
connection, solves the equations and has Nahm poles at both ends.  Apply the gauge transformation
`exp (θ (s) t₀)`, where `θ` is of second order at the ends and has a bounded derivative, but no
power of `1 / s` bounds its second derivative.  The boundary condition persists.  The linearised
equations are solved by the transform of `sin (π s) (t₁ dx¹ - t₂ dx²)`, which lies in `y^λ L²` for
`λ < 3/2` and is not polyhomogeneous; for `λ > 3/2` they are not Fredholm.

## Main results

* `KapustinWitten.nahm_pole_elliptic_in_any_gauge_refuted`: **the wider claim, as we read and formalise it, fails in Lean.**
-/

open Set KapustinWitten.NahmSlab FurtherTheory.IntervalProduct
open scoped Manifold ContDiff Bundle ComplexOrder Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten

-- so that the instances in the type are found as in the statement
attribute [local instance 1100] Module.Free.of_divisionRing FiniteDimensional.rclike_to_real

universe u

/-- **A claim on weights wider than the source's, with every kernel element polyhomogeneous, is
false**, even if the interval may depend on the solution.

Route: below the weight `3/2` the kernel has an element (`NahmSlab.isKernelElement_kernel`) that is
not polyhomogeneous (`NahmSlab.not_isPolyhomogeneousIn_kernel`); above it the linearised equations
have infinitely many conditions on the right-hand side (`NahmSlab.not_isFredholm`). -/
theorem nahm_pole_elliptic_in_any_gauge_refuted {n : Type u} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t) :
    ¬ ∀ {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
      (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (o : Manifold.Orientation (𝓡∂ 4) W), IsProductNearBoundary g →
      ∀ (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W G) (F : Fields P),
      IsSolution g o F → IsNahmPole g o t F →
      ∃ a b : ℝ, a < b ∧ ∀ lam ∈ Ioo a b, ∀ 𝒰 : Atlas P o,
        (∃ T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1),
          IsLinearisationOn g F T ∧ T.IsFredholm) ∧
        ∀ ψ, IsKernelElement g F 𝒰 lam ψ → ∀ c, 𝒰.IsPolyhomogeneousIn c (ψ c) := by
  intro H
  obtain ⟨h01, h12, h20⟩ := ht.2.1
  have ht0 := FurtherTheorems.NahmPole.ne_zero_of_isPrincipalTriple hG ht
  have ht1 : t 1 ≠ 0 := fun h => ht0 (funext fun a => by
    have h2 : t 2 = 0 := by rw [← h01, h, mul_zero, zero_mul, sub_zero]
    have h0 : t 0 = 0 := by rw [← h12, h, mul_zero, zero_mul, sub_zero]
    fin_cases a
    exacts [h0, h, h2])
  have ht2 : t 2 ≠ 0 := fun h => ht1 (by rw [← h20, h, mul_zero, zero_mul, sub_zero])
  obtain ⟨a, b, hab, h⟩ := H flatMetric orientation (isProductNearBoundary _) (bundle G)
    (solution hG ht) (isSolution_solution hG ht) (isNahmPole_solution hG ht)
  obtain ⟨𝒰, h𝒰⟩ := exists_atlas G
  have hx := mem_boundary (X := Manifold.FlatTorus 3) 0 (t := 0) (.inl rfl)
  obtain ⟨c, hc⟩ := 𝒰.exists_mem_core (toProd.symm ((0 : Manifold.FlatTorus 3), 0))
  rcases lt_or_ge a (3 / 2) with ha | ha
  · obtain ⟨lam, h1, h2⟩ := exists_between (lt_min hab ha)
    exact not_isPolyhomogeneousIn_kernel ht2 h𝒰 hc hx ((h lam ⟨h1, h2.trans_le (min_le_left _ _)⟩
      𝒰).2 _ (isKernelElement_kernel hG ht h𝒰 (h2.trans_le (min_le_right _ _))) c)
  · obtain ⟨lam, h1, h2⟩ := exists_between hab
    obtain ⟨T, hT, hT'⟩ := (h lam ⟨h1, h2⟩ 𝒰).1
    obtain ⟨-, -, hw, hF⟩ := isElliptic_and_isFredholm_of_isNahmPole hG ht
      (isNahmPole_solution hG ht)
    obtain ⟨T₁, hT₁, hT₁'⟩ : ∃ T₁ : EdgeSobolev 𝒰 1 →L[ℝ] EdgeLebesgue 𝒰 (1 - 1),
        IsLinearisationOn flatMetric (solution hG ht) T₁ ∧ T₁.IsFredholm := by
      have h1 := (hF (1 / 2) (hw _ (by norm_num))).2 𝒰
      rwa [add_halves] at h1
    let τ : Matrix n n ℂ →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ Matrix.traceLinearMap n ℝ ℂ
    have hs : (t 1)ᴴ = -t 1 :=
      Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup (ht.1 1)
    refine not_isFredholm h𝒰 (fun c z hz => ?_) (Submodule.subset_span (ht.1 1)) h01 h12 h20
      (τ := LinearMap.toContinuousLinearMap τ)
      (fun X Y => congrArg Complex.re (Matrix.trace_mul_comm X Y)) (fun h => ht1 ?_)
      (ha.trans_lt h1) hT hT₁ hT₁' hc hx hT'
    · obtain ⟨σ, hσ⟩ := h𝒰 c
      exact components_solution hG ht hσ (𝒰.triv c) hz.1.1 hz.2
    · refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext ?_ (Complex.le_def.1
        (Matrix.posSemidef_conjTranspose_mul_self (t 1)).trace_nonneg).2.symm)
      rw [hs, neg_mul, Matrix.trace_neg, Complex.neg_re]
      exact neg_eq_zero.2 h

end KapustinWitten

end
