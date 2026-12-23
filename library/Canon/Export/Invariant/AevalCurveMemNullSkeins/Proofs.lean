import Canon.Export.Invariant.AevalCurveMemNullSkeins.Statements
import Canon.Bridge.Proofs.Export.Invariant.ColourNullCurve
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The skein of a curve coloured by `r - 1` is null: proof

The circle is run through by the line at the speed `2π`, which gives the curve period one.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Export

/-- The skein of a curve coloured by `r - 1` is null.

Route: the text has no book at hand; it is Blanchet–Habegger–Masbaum–Vogel's vanishing of the colour
`r - 1`. Under an embedding into space beside a link the polynomial in the curve becomes a threading
of bands with the colour `r - 1` on one band (`Export.unionRight_aeval_curveClass_range_eq_zero`);
the brackets of these threadings vanish by
`Canon.Skein.SpaceBracket.spaceBracket_threadEach_colour_eq_zero` of the other part of the library. Departures:
the nullity is shown directly from cables of a vertical band, without that library's
`aeval_flatLift_mem_nullSkeinIdeal`, so a boundary is allowed. -/
theorem aeval_curveClass_mem_nullSkeins_proved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] [SecondCountableTopology F] (o : Manifold.Orientation I F)
    (R : Type*) [CommRing R] (A : Rˣ)
    (hreg : IsRegular ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2))
    (r : ℕ) (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : IsRegular (r : R))
    (c : C(Circle, F)) (hc : Function.Injective c)
    (hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => c (Circle.exp t))
    (hne : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => c (Circle.exp t)) t ≠ 0)
    (hint : ∀ z : Circle, I.IsInteriorPoint (c z)) :
    Polynomial.aeval (Skein.curveClass o R A (Set.range c))
        (Polynomial.Chebyshev.S R ((r : ℤ) - 1)) ∈ nullSkeins o R A := by
  set g : ℝ → F := fun t => c (Circle.exp t) with hg
  set γ : ℝ → F := fun t => g (2 * Real.pi * t) with hγ
  have hlin : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t
      ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) := fun t =>
    ((hasFDerivAt_id t).const_mul (2 * Real.pi)).hasMFDerivAt
  have hγs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    hsmooth.comp (contDiff_const.mul contDiff_id).contMDiff
  have hper : Function.Periodic γ 1 := fun t => by
    show c (Circle.exp (2 * Real.pi * (t + 1))) = c (Circle.exp (2 * Real.pi * t))
    rw [mul_add, mul_one, Circle.periodic_exp]
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0 := fun t h => by
    refine hne (2 * Real.pi * t) ?_
    have hd := (hsmooth.mdifferentiable (by simp) (2 * Real.pi * t)).hasMFDerivAt.comp t (hlin t)
    rw [show mfderiv 𝓘(ℝ, ℝ) I γ t = _ from hd.mfderiv] at h
    refine ContinuousLinearMap.ext_ring ?_
    have h1 := DFunLike.congr_fun h ((2 * Real.pi)⁻¹ : ℝ)
    have h2 : ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) ((2 * Real.pi)⁻¹ : ℝ) = (1 : ℝ) :=
      mul_inv_cancel₀ Real.two_pi_pos.ne'
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) I g (2 * Real.pi * t)) h2).symm.trans h1
  have hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k := fun t t' h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc h).symm
    exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (by ring))⟩
  have hrange : Set.range γ = Set.range c := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact Set.mem_range_self _
    rintro _ ⟨z, rfl⟩
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    show c (Circle.exp (2 * Real.pi * (Complex.arg z / (2 * Real.pi)))) = c z
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  refine (mem_nullSkeins_iff _ _).2 fun j L' hj hji ho hd => ?_
  rw [← hrange]
  exact unionRight_aeval_curveClass_range_eq_zero
    (fun x hx => hreg.left.eq_iff.1 (show _ = _ * (0 : R) by
      rw [mul_zero]; simpa [zpow_neg, Units.val_pow_eq_pow_val] using hx))
    hr hA (fun x hx => hrr.left.eq_iff.1 (show _ = _ * (0 : R) by rw [hx, mul_zero]))
    hγs hper himm hinj (fun t => hint _) hj hji ho L' hd

end Export

end
