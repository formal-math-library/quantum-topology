/-
Forms on smooth functions of two variables are determined by their values on products.
-/
import Canon.Lemmas.Analysis.JetBoundedForm
import Canon.Lemmas.Analysis.SmoothFamilyFunctional
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Products of functions span densely

A linear form on the smooth functions of two variables that takes smooth families to smooth
functions, and vanishes on products of a function of each, vanishes on the functions with compact
support in the first variable: these are limits, along a smooth family, of integrals of products.

## Main results

* `SmoothFamily.isSmoothDual_integral`: integration against a weight with compact support.
* `SmoothFamily.IsSmoothDual.apply_eq_zero_of_forall_mul`: the vanishing.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace SmoothFamily

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] {ν : Measure A}

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
/-- **Integration against a continuous weight with compact support** takes smooth families to
smooth functions. -/
theorem isSmoothDual_integral [IsFiniteMeasureOnCompacts ν] {η : A → ℝ} (hη : Continuous η)
    (hc : HasCompactSupport η) : IsSmoothDual fun h : A → ℝ => ∫ u, η u * h u ∂ν := by
  have hint : ∀ h : A → ℝ, ContDiff ℝ ∞ h → Integrable (fun u => η u * h u) ν := fun h hh =>
    (hη.mul hh.continuous).integrable_of_hasCompactSupport hc.mul_right
  have hadd : ∀ f g : A → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ∫ u, η u * (f + g) u ∂ν = (∫ u, η u * f u ∂ν) + ∫ u, η u * g u ∂ν := fun f g hf hg => by
    simp only [Pi.add_apply, mul_add]
    exact integral_add (hint f hf) (hint g hg)
  have hsmul : ∀ (a : ℝ) (f : A → ℝ), ContDiff ℝ ∞ f →
      ∫ u, η u * (a • f) u ∂ν = a * ∫ u, η u * f u ∂ν := fun a f _ => by
    simp [mul_left_comm, integral_const_mul]
  refine ⟨hadd, hsmul, fun m g hg => JetBoundedForm.contDiff_apply_family
    (H := fun h : A → ℝ => ∫ u, η u * h u ∂ν) (N := 0) hc
    (integral_nonneg (μ := ν) fun u => abs_nonneg (η u)) hadd hsmul (fun h hh c hc0 hb => ?_) hg⟩
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hη.abs.integrable_of_hasCompactSupport hc.abs).mul_const c)
    (.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hu : u ∈ tsupport η
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa using hb 0 le_rfl u hu
  · simp [image_eq_zero_of_notMem_tsupport hu]

/-- **A form vanishing on products** vanishes on the smooth functions with compact support in the
first variable. -/
theorem IsSmoothDual.apply_eq_zero_of_forall_mul {d : ℕ} {Λ : ((Fin d → ℝ) × B → ℝ) → ℝ}
    (hΛ : IsSmoothDual Λ)
    (h : ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → Λ (fun z => f z.1 * g z.2) = 0)
    {g : (Fin d → ℝ) × B → ℝ} (hg : ContDiff ℝ ∞ g) {L : Set (Fin d → ℝ)} (hL : IsCompact L)
    (hgL : ∀ a b, a ∉ L → g (a, b) = 0) : Λ g = 0 := by
  obtain ⟨ψ⟩ : Nonempty (ContDiffBump (0 : Fin d → ℝ)) := inferInstance
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  let η : ContDiffBump (0 : Fin d → ℝ) :=
    ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  have hη1 : ∀ u ∈ L, η u = 1 := fun u hu => η.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall ((le_max_left R 0).trans (by linarith [le_refl R]))
      (hR hu))
  have hI := isSmoothDual_integral (ν := (volume : Measure (Fin d → ℝ))) ψ.continuous
    ψ.hasCompactSupport
  have hΓ := isSmoothDual_integral (ν := (volume : Measure (Fin d → ℝ))) η.continuous
    η.hasCompactSupport
  -- the smoothing in the first variable
  let G : ℝ × ((Fin d → ℝ) × B) → ℝ := fun p => ∫ u, ψ u * g (p.2.1 - p.1 • u, p.2.2)
  have hG : ContDiff ℝ ∞ G :=
    hI.contDiff_param (g := fun q : (ℝ × ((Fin d → ℝ) × B)) × (Fin d → ℝ) =>
      g (q.1.2.1 - q.1.1 • q.2, q.1.2.2)) (hg.comp ((((contDiff_fst.comp contDiff_snd).comp
        contDiff_fst).sub ((contDiff_fst.comp contDiff_fst).smul contDiff_snd)).prodMk
          ((contDiff_snd.comp contDiff_snd).comp contDiff_fst)))
  have hzero : ∀ t : ℝ, t ≠ 0 → Λ (fun z => G (t, z)) = 0 := by
    intro t ht
    let f : ((Fin d → ℝ) × B) × (Fin d → ℝ) → ℝ := fun q =>
      |(t⁻¹) ^ d| * ψ (t⁻¹ • (q.1.1 - q.2)) * g (q.2, q.1.2)
    have hd : ContDiff ℝ ∞ fun q : ((Fin d → ℝ) × B) × (Fin d → ℝ) =>
        t⁻¹ • (q.1.1 - q.2) :=
      ((contDiff_fst.comp contDiff_fst).sub contDiff_snd).const_smul t⁻¹
    have hswap : ContDiff ℝ ∞ fun q : ((Fin d → ℝ) × B) × (Fin d → ℝ) => (q.2, q.1.2) :=
      contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
    have hψd : ContDiff ℝ ∞ fun q : ((Fin d → ℝ) × B) × (Fin d → ℝ) =>
        ψ (t⁻¹ • (q.1.1 - q.2)) := ψ.contDiff.comp hd
    have hf : ContDiff ℝ ∞ f := (contDiff_const.mul hψd).mul (hg.comp hswap)
    have e : (fun z => G (t, z)) = fun z => ∫ u, η u * f (z, u) := funext fun z => by
      let φ : (Fin d → ℝ) → ℝ := fun u => ψ (t⁻¹ • (z.1 - u)) * g (u, z.2)
      have e1 : ∀ u, ψ u * g (z.1 - t • u, z.2) = φ (z.1 - t • u) := fun u => by
        simp [φ, smul_smul, inv_mul_cancel₀ ht]
      show ∫ u, ψ u * g (z.1 - t • u, z.2) = _
      simp only [e1]
      rw [Measure.integral_comp_smul volume (fun v => φ (z.1 - v)) t,
        integral_sub_left_eq_self φ volume z.1, smul_eq_mul, ← integral_const_mul,
        Module.finrank_fin_fun, ← inv_pow]
      refine integral_congr_ae (.of_forall fun u => ?_)
      by_cases hu : u ∈ L
      · simp [f, φ, hη1 u hu]; ring
      · simp [f, φ, hgL u z.2 hu]
    rw [e, hΛ.fubini hΓ hf]
    have hz : ∀ u, Λ (fun z => f (z, u)) = 0 := fun u =>
      h (fun a => |(t⁻¹) ^ d| * ψ (t⁻¹ • (a - u))) (fun b => g (u, b))
        (contDiff_const.mul (ψ.contDiff.comp
          ((contDiff_id.sub contDiff_const).const_smul t⁻¹)))
        (hg.comp (contDiff_const.prodMk contDiff_id))
    simp [hz]
  have hlim : Tendsto (fun t : ℝ => Λ fun z => G (t, z)) (𝓝[≠] 0) (𝓝 (Λ fun z => G (0, z))) :=
    ((hΛ.contDiff_param hG).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : Λ (fun z => G (0, z)) = 0 := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hzero t ht).symm))
  have e0 : (fun z => G (0, z)) = (∫ u, ψ u) • g := funext fun z => by
    simp [G, integral_mul_const]
  rw [e0, hΛ.map_smul _ _ hg] at h0
  exact (mul_eq_zero.1 h0).resolve_left ψ.integral_pos.ne'

end SmoothFamily
