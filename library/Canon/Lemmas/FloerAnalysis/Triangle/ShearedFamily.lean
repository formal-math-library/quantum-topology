/-
Small changes of a family over the triangle near the centre, on the torus of two angles.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.ShearFamily
import Canon.Lemmas.HeegaardFloer.TorusShearFamily

/-!
# Changes of a family at the centre of the triangle

A smooth family over the triangle of nearly symmetric structures on the torus is conjugated by
shears with a small parameter that is supported near the centre.

## Main result

* `FloerAnalysis.ShearFamily.exists_shearedFamily`: the image of the horizontal vector at the
  crossing, over the centre, gets any horizontal part near the given one.
-/

namespace FloerAnalysis

namespace ShearFamily

open Complex Metric Set HeegaardFloer HeegaardFloer.TorusShear HeegaardFloer.PathCoefficients Filter
open scoped Manifold ContDiff Topology

/-- A point whose strip coordinate is beyond `T ≥ 1` is not near the centre. -/
theorem bump_eq_zero_of_lt {T : ℝ} (hT : 1 ≤ T) {z w : ℂ} (hw : ‖w‖ = ‖z‖)
    (h : Real.exp (Real.pi * T) * ‖1 - w‖ < ‖1 + w‖) : bump (2 * z) = 0 := by
  refine bump_eq_zero ?_
  rw [norm_mul, Complex.norm_ofNat, ← hw]
  have h1 : (3 : ℝ) ≤ Real.exp (Real.pi * T) := by
    nlinarith [Real.add_one_le_exp (Real.pi * T), Real.two_le_pi]
  have h2 : ‖1 + w‖ ≤ 1 + ‖w‖ := (norm_add_le _ _).trans (by simp)
  have h3 : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa using norm_sub_norm_le (1 : ℂ) w
  nlinarith [norm_nonneg (1 - w), norm_nonneg w]

/-- A smooth family of nearly symmetric structures can be changed near the centre of the disk by as
little as one likes, in the sense of all derivatives, so that the image of the horizontal vector at
the crossing takes there any prescribed horizontal parts that tend to the given one. -/
theorem exists_shearedFamily {J : ℂ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x} {D : Set ℂ}
    {a b c : Fin 1 → Set AngleTorus} {B : Set AngleTorus} (hD : UniqueDiffOn ℝ D) (h0 : 0 ∈ D)
    (hJ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
        (⟨p.2.1, J p.1 p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))) (D ×ˢ univ))
    (hs : ∀ z ∈ D, IsNearlySymmetric a b B cornerSet AngleTorus.flatMetric (J z) ∧
      IsNearlySymmetric b c B cornerSet AngleTorus.flatMetric (J z))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 (horizontalImage (J 0 crossing)).re)) :
    ∃ F : ℕ → ℂ → ∀ x : SymmetricProductSpace AngleTorus 1,
        TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x,
      (∀ n, (horizontalImage (F n 0 crossing)).re = r n ∧
        (∀ z, bump (2 * z) = 0 → F n z = J z) ∧
        ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
          (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
            (⟨p.2.1, F n p.1 p.2.1 p.2.2⟩ :
              TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))) (D ×ˢ univ) ∧
        ∀ z ∈ D, IsNearlySymmetric a b B cornerSet AngleTorus.flatMetric (F n z) ∧
          IsNearlySymmetric b c B cornerSet AngleTorus.flatMetric (F n z)) ∧
      ∀ (x₀ : SymmetricProductSpace AngleTorus 1) (k : ℕ) (K : Set (ℂ × (Fin 1 → ℂ))), IsCompact K →
        K ⊆ D ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target →
        TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ k (fun p : ℂ × (Fin 1 → ℂ) =>
              coefficients (E := Fin 1 → ℂ) (fun _ => F n p.1) x₀ (0, p.2))
            (D ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target))
          (iteratedFDerivWithin ℝ k (fun p : ℂ × (Fin 1 → ℂ) =>
              coefficients (E := Fin 1 → ℂ) (fun _ => J p.1) x₀ (0, p.2))
            (D ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target)) atTop K := by
  set w := horizontalImage (J 0 crossing) with hw
  set t : ℕ → ℝ := fun n => (r n - w.re) / w.im
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa using (hr.sub_const w.re).div_const w.im
  have hb : ContDiff ℝ ∞ fun z : ℂ => bump (2 * z) :=
    contDiff_bump.comp (contDiff_const.mul contDiff_id)
  exact ⟨fun n => shearedFamily (fun z => t n * bump (2 * z)) J, fun n =>
    ⟨re_horizontalImage_shearedFamily (fun v => (hs 0 h0).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ crossing v)
        (by rw [mul_zero, bump_eq_one (by simp), mul_one]),
      fun z hz => shearedFamily_of_eq_zero (by simp [hz]),
      contMDiffOn_shearedFamily (contDiff_const.mul hb) hJ,
      fun z hz => ⟨isNearlySymmetric_shearedFamily (hs z hz).1,
        isNearlySymmetric_shearedFamily (hs z hz).2⟩⟩, fun x₀ k K hK hKs =>
    tendstoUniformlyOn_shearedFamily hb hD hJ ht0 x₀ k hK hKs⟩

end ShearFamily

end FloerAnalysis
