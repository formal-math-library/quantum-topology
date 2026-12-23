/-
The Borel resummation conjecture, as we formalise it, fails in Lean for both mirror images of the knot `5₂`.
-/
import Canon.Lemmas.Disproofs.GukovManolescu.Proofs.MirrorKnot
import Canon.Lemmas.Disproofs.GukovManolescu.Proofs.MordellSum
import Canon.Lemmas.Disproofs.GukovManolescu.Proofs.SeriesValue

/-!
# Borel resummation without a Stokes ray

For one mirror image of the knot `5₂` the Borel transform at `x ^ (1 / 2)` is singular on the
negative axis, so there is no Borel sum there
(`ConjectureProofs.GukovManolescu.not_exists_borelSum_series`), and one may think of taking
the average of the lateral sums instead.  For the other mirror image the transform continues
analytically along the whole negative axis, so every way of summation gives the Borel sum.  It is a
Mordell integral, and no series in rational powers of `q` that converges in the unit disc takes
its values.

* `Disproofs.GukovManolescu.exists_hasBorelSum_and_not_series`: the knot, its Borel sums, and
  that no series has these values.
-/

open scoped Manifold LaurentPolynomial

open ConjectureProofs.GukovManolescu

namespace Disproofs.GukovManolescu

/-- A series has at most one Borel sum at a point, by the identity theorem on the ray. -/
theorem hasBorelSum_unique {f : PowerSeries ℂ} {τ s s' : ℂ} (h : PowerSeries.HasBorelSum f τ s)
    (h' : PowerSeries.HasBorelSum f τ s') : s = s' := by
  obtain ⟨g, ⟨r, hg⟩, ha, hs⟩ := h
  obtain ⟨g', ⟨r', hg'⟩, ha', hs'⟩ := h'
  simp only [Circle.exp_zero, Circle.coe_one, mul_one] at ha ha' hs hs'
  have hc : Continuous fun t : ℝ => (t : ℂ) * τ := by fun_prop
  have he : g =ᶠ[nhds 0] g' := by
    filter_upwards [hg.eventually_hasSum, hg'.eventually_hasSum] with z hz hz'
    simpa using hz.unique hz'
  have key := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := g) (g := g')
    (by rintro z ⟨t, ht, rfl⟩; exact ha t ht) (by rintro z ⟨t, ht, rfl⟩; exact ha' t ht)
    (isPreconnected_Ici.image _ hc.continuousOn) ⟨0, Set.self_mem_Ici, by simp⟩ he
  refine tendsto_nhds_unique hs (hs'.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hR] at ht
  simp only [key ⟨t, ht.1, rfl⟩]

/-- **The Borel sums of a knot `5₂` exist and come from no series in `q`.**  The knot has a large
colour expansion with the polynomials `P`, no other ones.  The series in `h` at `x ^ (1 / 2)` of the
balanced expansion has a Borel sum at every `h < 0`, and no series in rational powers of `q`
with rational coefficients that converges in the unit disc takes twice these values at `q = e ^ h`
for all `h < 0` near `0`. -/
theorem exists_hasBorelSum_and_not_series :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]),
      MelvinMorton.IsRozanskyExpansion K Δ P ∧
      (∀ P', MelvinMorton.IsRozanskyExpansion K Δ P' → P' = P) ∧
      (∀ h : ℝ, h < 0 → ∃ s : ℝ, PowerSeries.HasBorelSum
        (PowerSeries.mk fun k => (_root_.GukovManolescu.boundaryCoeff Δ P k 1 : ℂ)) (h : ℂ)
        (s : ℂ)) ∧
      ∀ f : HahnSeries ℚ ℚ, _root_.GukovManolescu.ConvergesInUnitDisc f → ∀ δ : ℝ, 0 < δ →
        ∃ h ∈ Set.Ioo (-δ) 0, ¬ PowerSeries.HasBorelSum
          (PowerSeries.mk fun k => (_root_.GukovManolescu.boundaryCoeff Δ P k 1 : ℂ)) (h : ℂ)
          ((_root_.GukovManolescu.evalExp f h / 2 : ℝ) : ℂ) := by
  obtain ⟨K, Δ, P, hP, huniq, hcoeff⟩ := exists_mirror_boundaryCoeff
  have hser : (PowerSeries.mk fun k => (_root_.GukovManolescu.boundaryCoeff Δ P k 1 : ℂ)) =
      PowerSeries.mk fun k : ℕ => ((-(1 / (4 * sechMass)) * ((k.factorial : ℝ)⁻¹ *
        ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure) : ℝ) : ℂ) := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hcoeff]
    have h := abelValue_thetaPoly_eq_integral k
    have hm := sechMass_pos.ne'
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h1 : ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure =
        (-1) ^ k * ((abelValue (thetaPoly k) : ℝ) * (2 * sechMass) * k.factorial) := by
      rw [h, ← mul_assoc, ← mul_pow]
      norm_num
    have h2 : ((-((-1) ^ k * abelValue (thetaPoly k)) / 2 : ℚ) : ℝ) = -(1 / (4 * sechMass)) *
        ((k.factorial : ℝ)⁻¹ * ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure) := by
      rw [h1]
      push_cast
      field_simp
      ring
    rw [← h2]
    norm_cast
  have hsum : ∀ h : ℝ, h < 0 → PowerSeries.HasBorelSum
      (PowerSeries.mk fun k => (_root_.GukovManolescu.boundaryCoeff Δ P k 1 : ℂ)) (h : ℂ)
      ((-(1 / (4 * sechMass)) * ∫ t, Real.exp (h * mordellExponent t) ∂sechMeasure : ℝ) : ℂ) :=
    fun h hh => by
      rw [hser]
      exact hasBorelSum_mordell _ hh
  refine ⟨K, Δ, P, hP, huniq, fun h hh => ⟨_, hsum h hh⟩, fun f hf δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  refine not_forall_evalExp_eq hf (c := 2 * -(1 / (4 * sechMass))) (δ := δ) ?_ hδ fun x hx => ?_
  · have := sechMass_pos
    simp [this.ne']
  · have h1 := hasBorelSum_unique (hcon x hx) (hsum x hx.2)
    rw [Complex.ofReal_inj] at h1
    linarith

end Disproofs.GukovManolescu

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
