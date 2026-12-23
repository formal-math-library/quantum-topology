/-
Tests of the non-perturbative root with its base point at a ramification point.
-/
import Canon.FurtherTheory.RamifiedRoot
import Canon.Lemmas.FurtherTheory.ArctanCurve.Kernel
import Canon.Lemmas.FurtherTheory.ArctanCurve.Series
import Canon.Lemmas.FurtherTheory.FigureEightCurve.Root
import Canon.Lemmas.FurtherTheory.FinitePart.Periods
import Canon.Lemmas.FurtherTheory.RamifiedRoot.ThetaArgument
import Canon.Lemmas.FurtherTheory.ThetaCharacteristic
import Canon.Lemmas.FurtherTheory.ThetaMean
import Canon.Lemmas.FurtherTheory.TorusRoot.Cycles
import Canon.Lemmas.FurtherTheory.TorusRoot.Kernel
import Canon.Lemmas.FurtherNotions.FigureEightComplete
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel.Sanity
import Canon.Lemmas.FurtherTheory.RamifiedRoot.Cases
import Canon.Lemmas.Supplements.RamifiedRoot.CutKernel
import Canon.Lemmas.Supplements.RamifiedRoot.RamifiedBase
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.AiryLimit
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.RamifiedSeries
import Canon.Lemmas.AdditionalLemmas.TopologicalRecursion.EvalNeg
import Canon.Lemmas.AdditionalLemmas.AiryCorrection

/-!
# The root with its base point at a ramification point

On a curve on the sphere its number and its first coefficient are computed.  On a torus its number
is computed and roots exist where the theta function does not vanish.  The curve of the
figure-eight knot has roots near each ramification point.  In any genus the finite parts exist, the
root is unique up to the sign of its number, its first coefficient is the expected one, near the
base point that of the Airy function, it depends on the characteristics modulo the integers only,
and its number is the limit of those with base points near the ramification point.  If the
involution acts as `-1` on the cycles its series does not depend on `ħ`, and if the periods of
`v du` are rational multiples of `2π²` it is periodic in `iπ / ħ`.

With any other base point the root is the square root of the kernel itself, its number is the limit
of those with base points near that one, and finite parts give the same series.  It is computed on
the curve of the trefoil knot, and its first coefficient on the curve on the sphere.
-/

noncomputable section

open Filter Set TopologicalRecursion Supplements.RamifiedRoot AdditionalLemmas.TopologicalRecursion
open scoped Topology Manifold OnePoint Real

namespace FurtherTheory.RamifiedRootSanity

section Sphere

open Canon.Models.RiemannSphereOnePoint ArctanCurve

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- On the sphere with `u = i arctan s²` and `v = -2i arctan s` there is a root along the path from
the ramification point `0` to the number `p`. -/
theorem exists_isRamifiedRoot {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (ħ : ℂ) :
    ∃ r T, IsRamifiedRoot curve (isPeriodData ![] 0) isInversion ![] ![] ![] ![] (path p) (branch p)
      (coordinate p) ħ r T ∧
        r ^ 2 =
          Complex.exp (2 * (∫ t in (0 : ℝ)..1, branch p t * formAlong curve.du (path p) t) / ħ) *
            (Complex.exp (π / 4 * Complex.I) * ((1 - p ^ 2) * (1 + p ^ 4) / (4 * p ^ 3))) ∧
        PowerSeries.coeff 1 T = 5 / 96 * (p + (p : ℂ)⁻¹) ^ 3 - (p + (p : ℂ)⁻¹) / 48 := by
  obtain ⟨T, hT, hT0, hT1⟩ := exists_sq_eq_evalNegHom (constantCoeff_finitePartSeries curve
    (coordinate p) (fun _ => 1) ![path p, sphereInv ∘ path p])
  obtain ⟨r, hr⟩ : ∃ r, r ^ 2 = limit p ħ := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  refine ⟨r, T, (isRamifiedRoot_and_mem_iff.2 ⟨fun i => i.elim0, isLogBranch_path p,
    contMDiff_path p, fun s _ => path_mem_ramification hp.ne' s,
    (continuous_coordinate p).continuousOn, fun s _ => coordinate_sq p s, ?_, ?_, ?_, hT0⟩).1, hr,
      ?_⟩
  · refine fun h => limit_ne_zero hp hp1 ħ (hr.symm.trans ?_)
    rw [h, zero_pow two_ne_zero]
  · rw [hr]
    exact tendsto_kernel hp hp1 _ _ _ _ _
  · rw [IsRamifiedRoot.thetaQuotient, thetaMean_of_genus_zero, thetaMean_of_genus_zero,
      chainSeries_of_isEmpty, map_one, inv_one, mul_one, finitePartSeries_sumElim]
    exact hT
  · rw [hT1, coeff_one_series_pair hp]
    ring

/-- Where `p` comes near the ramification point, the first coefficient of the series is that of
Airy's equation (`AdditionalLemmas.AiryCorrection.isBigO_defect_iff`): it is `5/72` divided by the
integral of `(v - v(0)) du`. -/
theorem tendsto_coeff_one {ħ : ℂ} {r : ℝ → ℂ} {T : ℝ → PowerSeries ℂ} (h : ∀ᶠ p in 𝓝[>] (0 : ℝ),
    IsRamifiedRoot curve (isPeriodData ![] 0) isInversion ![] ![] ![] ![] (path p) (branch p)
      (coordinate p) ħ (r p) (T p)) : Tendsto (fun p : ℝ => PowerSeries.coeff 1 (T p) *
        ∫ t in (0 : ℝ)..1, (branch p t - branch p 0) * formAlong curve.du (path p) t) (𝓝[>] 0)
          (𝓝 (5 / 72)) := by
  have h1 : Tendsto (fun p : ℝ => (5 / 96 * (p + p⁻¹) ^ 3 - (p + p⁻¹) / 48) * p ^ 3) (𝓝[>] 0)
      (𝓝 (5 / 96)) := by
    refine ((Continuous.tendsto' (f := fun p : ℝ => 5 / 96 * (p ^ 2 + 1) ^ 3 -
      p ^ 2 * (p ^ 2 + 1) / 48) (by fun_prop) 0 (5 / 96) (by norm_num)).mono_left
        nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    field_simp
  have h2 := AdditionalLemmas.AiryCorrection.tendsto_mul_integral h1
  rw [show ((5 / 96 * (4 / 3) : ℝ) : ℂ) = 5 / 72 by norm_num] at h2
  refine h2.congr' ?_
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with p h hp
  obtain ⟨_, _, h3, -, h4⟩ := exists_isRamifiedRoot hp.1 hp.2 ħ
  obtain ⟨_, _, _, _, _, _, _, _, hT, h0⟩ := isRamifiedRoot_and_mem_iff.1
    ⟨h, (path_mem_ramification hp.1.ne' 0).2 rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, hT', h0'⟩ := isRamifiedRoot_and_mem_iff.1
    ⟨h3, (path_mem_ramification hp.1.ne' 0).2 rfl⟩
  rw [eq_of_sq_eq_sq (hT.trans hT'.symm) h0' h0, h4]
  push_cast
  rfl

/-- Its series is not trivial. -/
theorem not_isRamifiedRoot_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (ħ r : ℂ) :
    ¬IsRamifiedRoot curve (isPeriodData ![] 0) isInversion ![] ![] ![] ![] (path p) (branch p)
      (coordinate p) ħ r 1 := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ :=
    isRamifiedRoot_and_mem_iff.1 ⟨h, (path_mem_ramification hp.ne' 0).2 rfl⟩
  rw [IsRamifiedRoot.thetaQuotient, thetaMean_of_genus_zero, thetaMean_of_genus_zero,
    chainSeries_of_isEmpty, map_one, inv_one, mul_one, finitePartSeries_sumElim] at h
  have h1 := (congrArg (PowerSeries.coeff 1) h).trans (coeff_evalNegHom _ 1)
  rw [one_pow, PowerSeries.coeff_one, if_neg one_ne_zero, pow_one, neg_one_mul, eq_comm,
    neg_eq_zero, coeff_one_series_pair hp, eq_comm] at h1
  have h2 : 0 = -5 / 48 * (p + p⁻¹) ^ 3 + (p + p⁻¹) / 24 := by exact_mod_cast h1
  have h3 : 1 < p⁻¹ := (one_lt_inv₀ hp).2 hp1
  have h4 : 1 < p + p⁻¹ := by linarith
  generalize p + p⁻¹ = q at h2 h4
  nlinarith [mul_pos (sub_pos.2 h4) (sub_pos.2 h4), pow_pos (zero_lt_one.trans h4) 3]

/-- There is none along a path that meets the ramification point `∞` after its start, as a path from
`0` to `∞` does: finite parts are taken at the base point only. -/
theorem not_isRamifiedRoot_of_eq_infty {γ : ℝ → OnePoint ℂ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (h1 : γ s = ∞) (v z : ℝ → ℂ) (ħ r : ℂ) (T : PowerSeries ℂ) :
    ¬IsRamifiedRoot curve (isPeriodData ![] 0) isInversion ![] ![] ![] ![] γ v z ħ r T :=
  fun ⟨_, _, _, _, h, _⟩ => h s hs (mem_ramification.2 (Or.inr h1))

/-- The coordinate is continuous along the path: there is no root with one that jumps to the other
square root half-way. -/
theorem not_isRamifiedRoot_jump {p : ℝ} (hp : 0 < p) (ħ r : ℂ) (T : PowerSeries ℂ) :
    ¬IsRamifiedRoot curve (isPeriodData ![] 0) isInversion ![] ![] ![] ![] (path p) (branch p)
      (fun s => if s ≤ 1 / 2 then coordinate p s else -coordinate p s) ħ r T := by
  rintro ⟨_, _, _, _, _, h, _⟩
  have : NeBot (𝓝[Ioc (1 / 2 : ℝ) 1] (1 / 2)) := left_nhdsWithin_Ioc_neBot (by norm_num)
  have h1 := (h (1 / 2) ⟨by norm_num, by norm_num⟩).mono fun s (hs : s ∈ Ioc (1 / 2 : ℝ) 1) =>
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1.le, hs.2⟩
  have h2 := tendsto_nhds_unique h1 <| ((continuous_coordinate p).neg.continuousWithinAt
    (s := Ioc (1 / 2) 1) (x := 1 / 2)).congr' <| eventually_nhdsWithin_of_forall fun s hs =>
      (if_neg hs.1.not_ge).symm
  beta_reduce at h2
  rw [if_pos le_rfl, Pi.neg_apply, self_eq_neg, coordinate] at h2
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_ h2
  exact_mod_cast (Real.sqrt_pos.2 (Real.arctan_pos.2 (by positivity))).ne'

end Sphere

section Torus

open Manifold TopologicalRecursion.SquareTorusCurve SquareTorus TorusRoot

attribute [local instance] EynardOrantin.Torus.riemannSurface

/-- On the square torus let `m²` be the multiple of `℘ - ℘ (1 / 2)` that the translation by `1 / 2`
inverts, and `ℓ` its translate by `i / 4`.  For `ħ` such that the periods of `v du / (2πiħ)` give
`ζ = κ`, there is a root along the path from the ramification point `i / 2` to `i / 2 + p` exactly
if the theta function does not vanish at `ζ` and at `ζ + 2p`, and its number is up to constants the
root of the quotient of these values. -/
theorem exists_isRamifiedRoot_iff_of_torus {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ {vA vB : Fin 1 → ℝ → ℂ} {v : ℝ → ℂ} {κ : ℝ} {ħ : ℂ} (ν r : ℂ),
      (∀ i, IsLogBranch ℓ (cycleA (3 / 4) i) (vA i) ∧ IsLogBranch ℓ (cycleB (1 / 4) i) (vB i)) →
      IsLogBranch ℓ (path p) v → κ ∈ Ico (0 : ℝ) 1 → ħ ≠ 0 →
      actionB vB - Complex.I * actionA vA = 2 * π * Complex.I * ħ * κ →
      ((∃ T, IsRamifiedRoot curve (isPeriodData (3 / 4) (1 / 4)) isInversion vA vB 0 (fun _ => ν)
        (path p) v (coordinate p) ħ r T) ↔
          jacobiTheta₂ (κ + ν) Complex.I ≠ 0 ∧ jacobiTheta₂ (κ + 2 * p + ν) Complex.I ≠ 0 ∧
            r ^ 2 = C * Complex.exp
              (2 * (∫ t in (0 : ℝ)..1, v t * formAlong curve.du (path p) t) / ħ) *
                (jacobiTheta₂ (κ + 2 * p + ν) Complex.I / jacobiTheta₂ (κ + ν) Complex.I)) := by
  obtain ⟨C, hC, hlim⟩ := exists_tendsto_kernel hp hp'
  refine ⟨C, hC, fun {vA vB v κ ħ} ν r h hv hκ hħ hζ => ?_⟩
  have hζ' := thetaArgument_eq hκ hħ hζ
  have hlim' := fun hv' => hlim vA vB v h hv hv' (fun _ => ν) ħ
  simp only [hζ'] at hlim'
  have ha : (fun _ : Fin 1 => (κ : ℂ)) + (fun _ => integralAlong (fun _ => 1) (path p) +
      integralAlong (fun _ => 1) (translation ∘ path p)) = fun _ => (κ + 2 * p : ℂ) := by
    rw [integralAlong_path]
    rfl
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨_, _, _, _, _, _, hr0, hr, -⟩ := isRamifiedRoot_and_mem_iff.1
      ⟨hT, (path_mem_ramification hp hp' (left_mem_Icc.2 zero_le_one)).2 rfl⟩
    have h1 := tendsto_nhds_unique hr (hlim' _)
    have h2 := h1 ▸ pow_ne_zero 2 hr0
    have h3 := div_ne_zero_iff.1 (right_ne_zero_of_mul h2)
    exact ⟨h3.2, h3.1, h1⟩
  · rintro ⟨h1, h2, hr⟩
    have h3 : r ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hr
      exact mul_ne_zero (mul_ne_zero hC (Complex.exp_ne_zero _)) (div_ne_zero h2 h1) hr.symm
    obtain ⟨T, hT, hT0⟩ := (exists_sq_eq_thetaMean_iff (τ := !![Complex.I]) (μ := 0)
      (ν := fun _ => ν) (w := fun _ => κ + 2 * p) (w' := fun _ => κ)
      (fun q => constantCoeff_finitePartSeries curve (coordinate p) (Sum.elim (fun _ => 1) q)
        (Sum.elim ![path p, translation ∘ path p] (cycleB (1 / 4))))
      (fun q => constantCoeff_chainSeries curve q (cycleB (1 / 4)))).2
      (by simpa only [TopologicalRecursion.SquareLatticeTheta.eq_jacobiTheta₂] using ⟨h2, h1⟩)
    refine ⟨T, (isRamifiedRoot_and_mem_iff.2 ⟨h, hv, contMDiff_path p,
      fun s hs => path_mem_ramification hp hp' hs, (continuous_coordinate p).continuousOn,
      fun s _ => coordinate_sq p s, h3, ?_, ?_, hT0⟩).1⟩
    · rw [hr]
      exact hlim' _
    · rw [hζ', IsRamifiedRoot.thetaQuotient, ha]
      exact hT

/-- So there are roots in genus one, with every value `ζ = κ` between `0` and `1`. -/
theorem exists_isRamifiedRoot_of_torus {p κ : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hκ : κ ∈ Ioo (0 : ℝ) 1) : ∃ (vA vB : Fin 1 → ℝ → ℂ) (v : ℝ → ℂ) (ħ : ℂ), ħ ≠ 0 ∧
      actionB vB - Complex.I * actionA vA = 2 * π * Complex.I * ħ * κ ∧
      ∃ r T, IsRamifiedRoot curve (isPeriodData (3 / 4) (1 / 4)) isInversion vA vB 0 0 (path p) v
        (coordinate p) ħ r T := by
  obtain ⟨C, -, h⟩ := exists_isRamifiedRoot_iff_of_torus hp hp'
  obtain ⟨vA, vB, hv, h0, -⟩ := exists_branches
  obtain ⟨v, hv'⟩ := exists_isLogBranch_path p
  have hκ0 : 2 * π * Complex.I * κ ≠ 0 :=
    mul_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast hκ.1.ne')
  have h1 := jacobiTheta₂_ofReal_ne_zero κ
  have h2 := jacobiTheta₂_ofReal_ne_zero (κ + 2 * p)
  push_cast at h2
  have hħ := div_ne_zero h0 hκ0
  have hζ : actionB vB - Complex.I * actionA vA = 2 * π * Complex.I *
      ((actionB vB - Complex.I * actionA vA) / (2 * π * Complex.I * κ)) * κ := by
    rw [mul_right_comm, mul_div_cancel₀ _ hκ0]
  exact ⟨vA, vB, v, _, hħ, hζ, _, (h 0 _ hv hv' ⟨hκ.1.le, hκ.2⟩ hħ hζ).2 ⟨by rwa [add_zero],
    by rwa [add_zero], Complex.cpow_nat_inv_pow _ two_ne_zero⟩⟩

end Torus

section FigureEight

open FigureEightCurve

/-- **The figure-eight knot**: the geometric component of its A-polynomial has ramification points,
and roots at all points near each of them. -/
theorem exists_isRamifiedRoot_of_figureEight :
    Knot.IsGeometricCurve Knot.figureEight.toSphere meridianSq longitude complete ∧
      ∃ (A B : Fin 1 → ℝ → Surface) (S : EynardOrantin.SpectralCurve meridianSq longitude A B)
        (η : Fin 1 → Surface → ℂ) (τ : Matrix (Fin 1) (Fin 1) ℂ) (hη : IsPeriodData A B η τ)
        (vA vB : Fin 1 → ℝ → ℂ), S.ramification.Nonempty ∧
          ∀ a ∈ S.ramification, ∀ᶠ q in 𝓝[≠] a,
            ∃ (γ : ℝ → Surface) (v z : ℝ → ℂ), γ 0 = a ∧ γ 1 = q ∧
              ∀ (μ : Fin 1 → ℂ) (ħ : ℂ), ∃ ν r T,
                IsRamifiedRoot S hη isInversion vA vB μ ν γ v z ħ r T := by
  obtain ⟨A, B, S, η, τ, hη, vA, vB, h⟩ := FigureEightCurve.exists_isRamifiedRoot
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = -3 := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hc : ((-1 + s) / 2, (0 : ℂ)).2 ^ 2 = poly ((-1 + s) / 2, (0 : ℂ)).1 := by
    simp only [poly]
    linear_combination -(((-1 + s) / 2) ^ 2 - 3 * ((-1 + s) / 2) + 1) / 4 * hs
  exact ⟨FurtherNotions.FigureEightComplete.isGeometricCurve, A, B, S, η, τ, hη, vA, vB,
    ⟨_, (mem_ramification S hc).2 rfl⟩, h⟩

end FigureEight

/-- The finite part is the only number with its property. -/
theorem finitePart_eq {z f : ℝ → ℂ} {c : ℂ} (h : HasFinitePart z f c) : finitePart z f = c :=
  h.finitePart_eq

/-- In genus one the weights of the theta quotient give the logarithmic derivatives of the theta
function at `ζ + a` and at `ζ`. -/
theorem coeff_one_thetaQuotient {τ ζ a : ℂ} (h : jacobiTheta₂ ζ τ ≠ 0)
    (h' : jacobiTheta₂ (ζ + a) τ ≠ 0) :
    let F : (Fin 1 → ℂ) → PowerSeries ℂ := fun p => 1 - PowerSeries.C (p 0) * PowerSeries.X
    PowerSeries.coeff 1 (IsRamifiedRoot.thetaQuotient !![τ] 0 0 (fun _ => ζ) (fun _ => a) F F) =
      (2 * π * Complex.I)⁻¹ * (jacobiTheta₂' (ζ + a) τ / jacobiTheta₂ (ζ + a) τ -
        jacobiTheta₂' ζ τ / jacobiTheta₂ ζ τ) := by
  intro F
  have hF : ∀ p, PowerSeries.constantCoeff (F p) = 1 := fun p => by simp [F]
  have h0 : ∀ w : ℂ, jacobiTheta₂ w τ ≠ 0 →
      PowerSeries.constantCoeff (thetaMean !![τ] 0 0 (fun _ => w) F) = 1 := fun w hw => by
    rw [constantCoeff_thetaMean _ _ _ _ hF, thetaWithCharacteristic_fin_one, div_self hw]
  have h1 : IsRamifiedRoot.thetaQuotient !![τ] 0 0 (fun _ => ζ) (fun _ => a) F F *
      thetaMean !![τ] 0 0 (fun _ => ζ) F = thetaMean !![τ] 0 0 (fun _ => ζ + a) F :=
    (PowerSeries.eq_mul_inv_iff_mul_eq (by rw [h0 ζ h]; exact one_ne_zero)).1 rfl
  have h2 := congrArg PowerSeries.constantCoeff h1
  have h3 := congrArg (PowerSeries.coeff 1) h1
  rw [map_mul, h0 ζ h, h0 _ h', mul_one] at h2
  rw [PowerSeries.coeff_one_mul, h0 ζ h, h2, coeff_one_thetaMean, coeff_one_thetaMean] at h3
  linear_combination h3

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : X → X} {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ} {vA vB : Fin g → ℝ → ℂ}
  {μ ν : Fin g → ℂ} {γ : ℝ → X} {v z : ℝ → ℂ} {ħ r r' : ℂ} {T T' : PowerSeries ℂ}

/-- With a base point that is no ramification point it is the square root of the kernel itself. -/
theorem isRamifiedRoot_iff_isNonperturbativeRoot (h0 : γ 0 ∉ S.ramification)
    (h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) γ) (h2 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (h3 : ContinuousOn z (Icc 0 1))
    (h4 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
    IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T ↔
      IsNonperturbativeRoot S hσ vA vB μ ν γ v ħ r T :=
  (isRamifiedRoot_iff_of_notMem h0).trans
    ⟨fun h => h.2.2.2.2, fun h => ⟨h1, h2, h3, h4, h⟩⟩

/-- The root is unique up to the sign of its number. -/
theorem eq_of_isRamifiedRoot (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T)
    (h' : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r' T') : (r' = r ∨ r' = -r) ∧ T' = T := by
  by_cases ha : γ 0 ∈ S.ramification
  · obtain ⟨_, _, _, _, _, _, _, hr, hT, h0⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h, ha⟩
    obtain ⟨_, _, _, _, _, _, _, hr', hT', h0'⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h', ha⟩
    exact ⟨sq_eq_sq_iff_eq_or_eq_neg.1 (tendsto_nhds_unique hr' hr),
      eq_of_sq_eq_sq (hT'.trans hT.symm) h0 h0'⟩
  · obtain ⟨-, -, -, -, _, _, _, hr, hT, h0⟩ := (isRamifiedRoot_iff_of_notMem ha).1 h
    obtain ⟨-, -, -, -, _, _, _, hr', hT', h0'⟩ := (isRamifiedRoot_iff_of_notMem ha).1 h'
    exact ⟨sq_eq_sq_iff_eq_or_eq_neg.1 (hr'.trans hr.symm),
      eq_of_sq_eq_sq (hT'.trans hT.symm) h0 h0'⟩

/-- The opposite of a root is one. -/
theorem isRamifiedRoot_neg (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T) :
    IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ (-r) T := by
  obtain ⟨h1, h2, K, h3, h4, h5, h6, h7, h8, hr, hT, h0⟩ := h
  exact ⟨h1, h2, K, h3, h4, h5, h6, h7, h8, neg_ne_zero.2 hr,
    (Prod.ext (neg_sq r) rfl : (-r, T) ^ 2 = (r, T) ^ 2).trans hT, h0⟩

/-- At a ramification point the other coordinate `√(u - u(o))` has the same series. -/
theorem isRamifiedRoot_neg_coordinate (ha : γ 0 ∈ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T) :
    IsRamifiedRoot S hη hσ vA vB μ ν γ v (fun s => -1 * z s) ħ (Complex.I * r) T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hr, hT⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h, ha⟩
  refine (isRamifiedRoot_and_mem_iff (z := fun s => -1 * z s).2 ⟨h1, h2, h3, h4,
    h5.const_smul (-1 : ℂ), fun s hs => ?_, mul_ne_zero Complex.I_ne_zero h7, ?_, ?_⟩).1
  · rw [← h6 s hs]
    ring
  · rw [mul_pow, Complex.I_sq]
    exact (hr.const_mul (-1)).congr fun s => (mul_assoc _ _ _).symm
  · simpa only [finitePartSeries_const_mul S _ _ _ (neg_ne_zero.2 one_ne_zero)] using hT

/-- The image of the path under the involution, with the coordinate `√(-(u - u(o)))`, has the same
series. -/
theorem eq_of_involution {v' : ℝ → ℂ} (ha : γ 0 ∈ S.ramification)
    (ha' : σ (γ 0) ∈ S.ramification) (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T)
    (h' : IsRamifiedRoot S hη hσ vA vB μ ν (σ ∘ γ) v' (fun s => Complex.I * z s) ħ r' T') :
    T' = T := by
  obtain ⟨_, _, _, _, _, _, _, _, hT, h0⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h, ha⟩
  obtain ⟨_, _, _, _, _, _, _, _, hT', h0'⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h', ha'⟩
  have hσγ : σ ∘ σ ∘ γ = γ := funext fun t => hσ.involutive (γ t)
  have hF : ∀ p : Fin g → ℂ, finitePartSeries S (fun s => Complex.I * z s)
      (Sum.elim (fun _ => 1) p) (Sum.elim ![σ ∘ γ, γ] B) =
        finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B) := fun p => by
    rw [finitePartSeries_const_mul S _ _ _ Complex.I_ne_zero, ← finitePartSeries_comp_equiv S _ _ _
      ((Equiv.swap (0 : Fin 2) 1).sumCongr (Equiv.refl (Fin g)))]
    congr 1
    · funext i
      rcases i with i | i <;> rfl
    · funext i
      rcases i with i | i
      · fin_cases i <;> rfl
      · rfl
  simp only [hσγ, hF, add_comm (integralAlong _ (σ ∘ γ))] at hT'
  exact eq_of_sq_eq_sq (hT'.trans hT.symm) h0 h0'

/-- The function `√(u - u(o))` is a coordinate near a ramification point. -/
theorem tendsto_of_isRamifiedRoot (ha : γ 0 ∈ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T) : Tendsto z (𝓝[>] 0) (𝓝[≠] 0) :=
  h.tendsto_coordinate μ ν ha

/-- An integral that converges is its own finite part. -/
theorem finitePart_of_intervalIntegrable (ha : γ 0 ∈ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T)
    {f : ℝ → ℂ} (hf : IntervalIntegrable f MeasureTheory.volume 0 1) :
    finitePart z f = ∫ t in (0 : ℝ)..1, f t :=
  (hasFinitePart_of_intervalIntegrable (tendsto_of_isRamifiedRoot ha h) hf).finitePart_eq

/-- The finite part is the value of a primitive at the end point, less its constant term at the
ramification point. -/
theorem finitePart_of_hasDerivAt (ha : γ 0 ∈ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T) {F f : ℝ → ℂ} {d : ℂ}
    (hF : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt F (f t) t)
    (hf : ContinuousOn f (Ioc 0 1)) (P : Polynomial ℂ) (hP : P.coeff 0 = 0)
    (h0 : Tendsto (fun s => F s - P.eval (z s)⁻¹) (𝓝[>] 0) (𝓝 d)) : finitePart z f = F 1 - d :=
  (hasFinitePart_of_hasDerivAt (tendsto_of_isRamifiedRoot ha h) hF hf P hP h0).finitePart_eq

variable (S η τ σ A B vA vB μ ν γ z ħ) in
/-- The first coefficient of the series of the kernel at `-ħ`: the integrals of `ω^0_3 / 3!` and
`ω^1_1` over the paths and the cycles `B i`, the latter with the weights that the terms of the theta
function give them, less those over the cycles alone. -/
def firstCoefficient : ℂ :=
  let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
  let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
  let a : Fin g → ℂ := fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)
  let mean (w : Fin g → ℂ) (F : (Fin g → ℂ) → ℂ) : ℂ :=
    (∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν w p * F fun i => p i + μ i) /
      ∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν w p
  mean (ζ + a) (fun p =>
    (∑ e : Fin 3 → Fin 2 ⊕ Fin g, (∏ i, Sum.elim (fun _ => 1) p (e i)) *
      iteratedFinitePart z 3 (Sum.elim ![γ, σ ∘ γ] B ∘ e) (S.form 0 3)) / 6 +
    ∑ i, Sum.elim (fun _ => 1) p i * finitePart z
      (formAlong (fun q => S.form 1 1 fun _ => q) (Sum.elim ![γ, σ ∘ γ] B i))) -
  mean ζ (fun p =>
    (∑ e : Fin 3 → Fin g, (∏ i, p (e i)) * iteratedIntegral 3 (B ∘ e) (S.form 0 3)) / 6 +
    ∑ i, p i * integralAlong (fun q => S.form 1 1 fun _ => q) (B i))

/-- The first coefficient of the series, whose square is that of the kernel, is minus half of it. -/
theorem coeff_one_of_isRamifiedRoot (ha : γ 0 ∈ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T) :
    2 * PowerSeries.coeff 1 T = -firstCoefficient A B S η τ σ vA vB μ ν γ z ħ := by
  unfold firstCoefficient
  extract_lets +lift action ζ a mean
  obtain ⟨_, _, _, _, _, _, _, _, hT, h0⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h, ha⟩
  rw [IsRamifiedRoot.thetaQuotient] at hT
  set M := thetaMean τ μ ν (ζ + a) fun p => finitePartSeries S z
    (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B)
  set N := thetaMean τ μ ν ζ fun p => chainSeries S p B
  have h1 := congrArg PowerSeries.constantCoeff hT
  rw [map_pow, h0, one_pow, map_mul, PowerSeries.constantCoeff_inv] at h1
  have hN : PowerSeries.constantCoeff N ≠ 0 := fun h2 => by simp [h2] at h1
  have hN1 : PowerSeries.constantCoeff N = 1 := by
    have h2 := constantCoeff_thetaMean τ μ ν ζ fun p => constantCoeff_chainSeries S p B
    rw [h2] at hN ⊢
    exact div_self (left_ne_zero_of_mul hN)
  have h2 := congrArg (PowerSeries.coeff 1) ((PowerSeries.eq_mul_inv_iff_mul_eq hN).1 hT)
  rw [PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, hN1, map_pow, h0] at h2
  have h3 : PowerSeries.coeff 1 M = (-1) ^ 1 * mean (ζ + a) fun p => PowerSeries.coeff 1
    (finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B)) :=
      (coeff_evalNegHom _ 1).trans (congrArg _ (PowerSeries.coeff_mk _ _))
  have h4 : PowerSeries.coeff 1 N =
      (-1) ^ 1 * mean ζ fun p => PowerSeries.coeff 1 (chainSeries S p B) :=
    (coeff_evalNegHom _ 1).trans (congrArg _ (PowerSeries.coeff_mk _ _))
  simp only [coeff_one_finitePartSeries, coeff_one_chainSeries] at h3 h4
  linear_combination h2 + h3 - h4

/-- **The first correction near the base point** is that of the Airy function, on every curve.  As
the end point of the path tends to the ramification point `o`, the first coefficient of the series,
times the integral of `(v - v(o)) du`, tends to `5 / 72`. -/
theorem tendsto_coeff_one_mul_integral (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0)
    (hB : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, B i t ∉ S.ramification) (ha : γ 0 ∈ S.ramification)
    {ρ : ℝ → ℂ} {U : ℝ → PowerSeries ℂ} (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsRamifiedRoot S hη hσ vA vB μ ν
      (fun t => γ (s * t)) (fun t => v (s * t)) (fun t => z (s * t)) ħ (ρ s) (U s)) :
    Tendsto (fun s => PowerSeries.coeff 1 (U s) *
      ∫ t in (0 : ℝ)..s, (v t - v 0) * formAlong S.du γ t) (𝓝[>] 0) (𝓝 (5 / 72)) :=
  RefinedNotions.TopologicalRecursion.tendsto_coeff_one_of_isRamifiedRoot hv hB ha h

/-- **The formula of p. 27 for `J^np`** from a ramification point: its square is made of the forms
`(-1)^n S.form k n`, in powers of `ħ` itself, with the finite parts of the integrals from the base
point and its image, and there is no other sign in it. -/
theorem sq_eq_formula (ha : γ 0 ∈ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T) :
    let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
    let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
    let a : Fin g → ℂ := fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)
    let form (k n : ℕ) : (Fin n → X) → ℂ := (-1 : ℂ) ^ n • S.form k n
    let series (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) {ι : Type} [Fintype ι]
        (w : ι → ℂ) (γ : ι → ℝ → X) : PowerSeries ℂ :=
      (PowerSeries.exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
        ∑ k ∈ Finset.range (χ + 2), ((χ + 2 - 2 * k).factorial : ℂ)⁻¹ *
          ∑ e : Fin (χ + 2 - 2 * k) → ι, (∏ i, w (e i)) *
            I (χ + 2 - 2 * k) (γ ∘ e) (form k (χ + 2 - 2 * k)))
    let mean (z : Fin g → ℂ) (F : (Fin g → ℂ) → PowerSeries ℂ) : PowerSeries ℂ :=
      PowerSeries.mk fun χ => (∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν z p *
        PowerSeries.coeff χ (F fun i => p i + μ i)) / RiemannSurface.thetaWithCharacteristic τ μ ν z
    T ^ 2 = mean (ζ + a) (fun p => series (iteratedFinitePart z) (Sum.elim (fun _ => 1) p)
      (Sum.elim ![γ, σ ∘ γ] B)) * (mean ζ fun p => series iteratedIntegral p B)⁻¹ :=
  RefinedNotions.TopologicalRecursion.sq_eq_of_isRamifiedRoot S h ha

/-- The series of a kernel is the same quotient, with the integrals themselves. -/
theorem nonperturbativeKernel_snd (hη : IsPeriodData A B η τ) {N : ℕ} {γ : Fin N → ℝ → X}
    {v : Fin N → ℝ → ℂ}
    (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
    (hv : ∀ k, IsLogBranch ℓ (γ k) (v k)) :
    (nonperturbativeKernel S h hv μ ν ħ).2 = IsRamifiedRoot.thetaQuotient τ μ ν
      (thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
        (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ)
      (fun i => ∑ k, integralAlong (η i) (γ k))
      (fun p => chainSeries S (Sum.elim (fun _ => 1) p) (Sum.elim γ B))
      (fun p => chainSeries S p B) :=
  congrArg Prod.snd (nonperturbativeKernel_eq S μ ν ħ h hv hη)

variable (S η τ σ B γ z) in
/-- Each taken with its image under the involution, the path `γ'` is the path `γ` moved across the
cycles `∑ i, n i A i + m i B i`: the holomorphic forms change by their periods, and so do the finite
parts of the integrals of the one-forms of a set `Φ` of which the forms `ω^h_n` are made, whose
integrals over the cycles `A i` are zero. -/
structure IsMovedPath (γ' : ℝ → X) (z' : ℝ → ℂ) (m n : Fin g → ℤ) (Φ : Set (X → ℂ)) : Prop where
  form_eq : ∀ k l, 2 < 2 * k + l → ∃ (N : ℕ) (c : Fin N → ℂ) (φ : Fin N → X → ℂ), (∀ a, φ a ∈ Φ) ∧
    ∀ q : Fin l → X, (∀ i, q i ∉ S.ramification) → S.form k l q = ∑ a, c a * ∏ i, φ a (q i)
  cycle_notMem : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, B i t ∉ S.ramification
  path_notMem : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ S.ramification ∧ σ (γ t) ∉ S.ramification
  moved_notMem : ∀ t ∈ Ioc (0 : ℝ) 1, γ' t ∉ S.ramification ∧ σ (γ' t) ∉ S.ramification
  period : ∀ i, integralAlong (η i) γ' + integralAlong (η i) (σ ∘ γ') =
    integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ) + (n i + ∑ j, τ i j * m j)
  finitePart : ∀ φ ∈ Φ, ∃ c c' : Fin 2 → ℂ,
    (∀ k, HasFinitePart z (formAlong φ (![γ, σ ∘ γ] k)) (c k)) ∧
    (∀ k, HasFinitePart z' (formAlong φ (![γ', σ ∘ γ'] k)) (c' k)) ∧
    (∀ i, IntervalIntegrable (formAlong φ (B i)) MeasureTheory.volume 0 1) ∧
    c' 0 + c' 1 = c 0 + c 1 + ∑ i, m i * integralAlong φ (B i)

/-- The series does not change if the path is moved across cycles, as the theta functions are
quasi-periodic. -/
theorem eq_of_isMovedPath {γ' : ℝ → X} {v' z' : ℝ → ℂ} {m n : Fin g → ℤ} {Φ : Set (X → ℂ)}
    (ha : γ 0 ∈ S.ramification) (ha' : γ' 0 ∈ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T)
    (h' : IsRamifiedRoot S hη hσ vA vB μ ν γ' v' z' ħ r' T') (hτ : τ.IsSymm)
    (hm : IsMovedPath B S η τ σ γ z γ' z' m n Φ) : T' = T :=
  h.series_eq μ ν m n h' ha ha' hτ hm.form_eq hm.cycle_notMem hm.path_notMem hm.moved_notMem
    hm.period hm.finitePart

/-- The roots depend on the characteristics modulo the integers. -/
theorem isRamifiedRoot_add_int (m n : Fin g → ℤ) :
    IsRamifiedRoot S hη hσ vA vB (fun i => μ i + m i) (fun i => ν i + n i) γ v z ħ r T ↔
      IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T := by
  simp only [IsRamifiedRoot, nonperturbativeKernel_eq _ _ _ _ _ _ hη,
    thetaWithCharacteristic_add_int,
    IsRamifiedRoot.thetaQuotient, thetaMean_add_int, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-- If the involution acts as `-1` on the cycles, so that the holomorphic forms change their signs
and `v du` has no periods, the theta functions are taken at `0`. -/
theorem sq_eq_of_neg (ha : γ 0 ∈ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T)
    (hσ' : ∀ i, integralAlong (η i) (σ ∘ γ) = -integralAlong (η i) γ)
    (h0 : ∀ i, ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t = 0)
    (h0' : ∀ i, ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t = 0) :
    T ^ 2 = IsRamifiedRoot.thetaQuotient τ μ ν 0 0
      (fun p => finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B))
      (fun p => chainSeries S p B) := by
  obtain ⟨_, _, _, _, _, _, _, _, hT, _⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h, ha⟩
  simp only [hσ', h0, h0', add_neg_cancel] at hT
  rw [hT]
  exact congrArg₂ (fun ζ a => IsRamifiedRoot.thetaQuotient τ μ ν ζ a _ _)
    (thetaArgument_zero τ ħ) rfl

/-- So the series does not depend on `ħ` then. -/
theorem eq_of_neg {ħ' : ℂ} (ha : γ 0 ∈ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T)
    (h' : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ' r' T')
    (hσ' : ∀ i, integralAlong (η i) (σ ∘ γ) = -integralAlong (η i) γ)
    (h0 : ∀ i, ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t = 0)
    (h0' : ∀ i, ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t = 0) : T' = T := by
  have h1 := (sq_eq_of_neg ha h' hσ' h0 h0').trans (sq_eq_of_neg ha h hσ' h0 h0').symm
  obtain ⟨_, _, _, _, _, _, _, _, _, hT⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h, ha⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hT'⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h', ha⟩
  exact eq_of_sq_eq_sq h1 hT hT'

/-- If the periods of `v du` are multiples of `2π² / ς`, the series at `ħ = iπ / k` depends on `k`
modulo `ς` only. -/
theorem eq_of_modEq {ς k k' : ℤ} (ha : γ 0 ∈ S.ramification) (hς : ς ≠ 0) (hk : k ≠ 0)
    (hk' : k' ≠ 0) (hkk' : k ≡ k' [ZMOD ς]) (hτ : IsUnit (τ.map Complex.im).det) (m n : Fin g → ℤ)
    (hm : ∀ i, ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t = 2 * π ^ 2 / ς * m i)
    (hn : ∀ i, ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t = 2 * π ^ 2 / ς * n i)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z (Complex.I * π / k) r T)
    (h' : IsRamifiedRoot S hη hσ vA vB μ ν γ v z (Complex.I * π / k') r' T') : T' = T := by
  obtain ⟨l, hl⟩ := hkk'.dvd
  obtain ⟨_, _, _, _, _, _, _, _, hT, h0⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h, ha⟩
  obtain ⟨_, _, _, _, _, _, _, _, hT', h0'⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h', ha⟩
  have h1 : ∀ (k : ℤ) (c : ℂ), k ≠ 0 → (2 * π * Complex.I * (Complex.I * π / k))⁻¹ *
      (2 * π ^ 2 / ς * c) = -k * c / ς := fun k c hk => by
    have h2 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have h3 : (ς : ℂ) ≠ 0 := by exact_mod_cast hς
    have h4 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    rw [Complex.I_sq]
    ring
  have h2 : ∀ j : ℤ, (-k' * j / ς : ℂ) = -k * j / ς + ((-l * j : ℤ) : ℂ) := fun j => by
    have h3 : (ς : ℂ) ≠ 0 := by exact_mod_cast hς
    have h4 : (k' : ℂ) - k = ς * l := by exact_mod_cast hl
    field_simp
    push_cast
    linear_combination (-j : ℂ) * h4
  have h3 := thetaArgument_eq_of_sub_int (ħ := Complex.I * π / k) (ħ' := Complex.I * π / k') hτ
    (fun i => -l * m i) (fun i => -l * n i)
    (a := fun i => 2 * π ^ 2 / ς * (m i : ℂ)) (a' := fun i => 2 * π ^ 2 / ς * (m i : ℂ))
    (b := fun i => 2 * π ^ 2 / ς * (n i : ℂ)) (b' := fun i => 2 * π ^ 2 / ς * (n i : ℂ))
    (fun i => by rw [h1 _ _ hk', h1 _ _ hk, h2]) (fun i => by rw [h1 _ _ hk', h1 _ _ hk, h2])
  simp only [hm, hn] at hT hT'
  rw [h3] at hT'
  exact eq_of_sq_eq_sq (hT'.trans hT.symm) h0 h0'

/-- The number of a root is the limit of those with base points near the ramification point, times
the coordinate. -/
theorem tendsto_of_isNonperturbativeRoot (ha : γ 0 ∈ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T)
    {ρ : ℝ → ℂ} {U : ℝ → PowerSeries ℂ} (hρ : ∀ s ∈ Ioo (0 : ℝ) 1,
      IsNonperturbativeRoot S hσ vA vB μ ν (cut s γ) (cut s v) ħ (ρ s) (U s)) :
    Tendsto (fun s => z s * ρ s ^ 2) (𝓝[>] 0) (𝓝 (r ^ 2)) := by
  obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := isRamifiedRoot_and_mem_iff.1 ⟨h, ha⟩
  refine hr.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  obtain ⟨_, _, _, h1, _⟩ := hρ s hs
  rw [h1]

/-- If the base point is no ramification point, the number of a root is the limit of those with base
points near it as well, now without a factor.  Here `γ` is embedded and misses its image under the
involution and the zeros and poles of `x`, and `u` is injective along it. -/
theorem tendsto_of_isNonperturbativeRoot_of_notMem (ha : γ 0 ∉ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T) {ρ : ℝ → ℂ} {U : ℝ → PowerSeries ℂ}
    (hρ : ∀ s ∈ Ioo (0 : ℝ) 1,
      IsNonperturbativeRoot S hσ vA vB μ ν (cut s γ) (cut s v) ħ (ρ s) (U s))
    (hi : InjOn γ (Icc 0 1)) (hσγ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, γ a ≠ σ (γ b))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) (γ t)).symm)
      (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∧ x (γ t) ≠ 0) (hz : InjOn (fun s => z s ^ 2) (Icc 0 1)) :
    Tendsto (fun s => ρ s ^ 2) (𝓝[>] 0) (𝓝 (r ^ 2)) := by
  obtain ⟨hAB, hv, K, hγ, hram, -, hzu, hK, -, -, hr, -⟩ := h
  have h1 := tendsto_nonperturbativeKernel_cut hη hσ hAB hv (hγ.of_le (by simp)) hi hσγ hx
    (fun t ht => (eq_or_lt_of_le ht.1).elim (fun h => h ▸ ha) fun h => hram t ⟨h, ht.2⟩)
    (hz.congr hzu) μ ν ħ
  rw [← hK ha, ← hr] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  obtain ⟨_, _, _, h1, _⟩ := hρ s hs
  rw [h1]

/-- From a ramification point all finite parts in the series exist: the default value `0` does not
occur. -/
theorem hasFiniteParts (ha : γ 0 ∈ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T)
    (hB : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, B i t ∉ S.ramification) {k n : ℕ} (hn : 2 < 2 * k + n)
    (e : Fin n → Fin 2 ⊕ Fin g) :
    HasFiniteParts z n (Sum.elim ![γ, σ ∘ γ] B ∘ e) (S.form k n) := by
  obtain ⟨_, _, _, hγ, h1, hz, hz2, _⟩ := h
  exact hasFiniteParts_form_of_mem_ramification hσ (hγ.of_le (by simp)) ha h1 hB hz hz2 hn e

/-- With any other base point the finite parts are the integrals themselves, so that the series is
given in the same way. -/
theorem sq_eq_thetaQuotient_of_notMem (ha : γ 0 ∉ S.ramification)
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T) (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    (hB : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (B i) ∧ ∀ t ∈ Icc (0 : ℝ) 1, B i t ∉ S.ramification) :
    T ^ 2 = IsRamifiedRoot.thetaQuotient τ μ ν
      (thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
        (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ)
      (fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ))
      (fun p => finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B))
      (fun p => chainSeries S p B) := by
  obtain ⟨hAB, hv, K, hγ, hram, -, -, hK, -, -, hr, -⟩ := h
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ S.ramification := fun t ht =>
    (eq_or_lt_of_le ht.1).elim (fun h => h ▸ ha) fun h => hram t ⟨h, ht.2⟩
  have hγ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := hγ.of_le (by simp)
  have h2 : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (Sum.elim ![γ, σ ∘ γ] B j) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Sum.elim ![γ, σ ∘ γ] B j t ∉ S.ramification :=
    Sum.rec (Fin.forall_fin_two.2 ⟨⟨hγ1, h1⟩, ((contMDiff_real hσ.contMDiff).of_le (by simp)).comp
      hγ1, fun t ht h => h1 t ht ((involution_mem_ramification hσ).1 h)⟩) hB
  have h3 (p : Fin g → ℂ) := finitePartSeries_eq_chainSeries S hz (Sum.elim (fun _ => 1) p)
    (fun j => (h2 j).1) fun j => (h2 j).2
  refine (congrArg Prod.snd (hr.trans (hK ha))).trans
    ((nonperturbativeKernel_snd hη hAB _).trans ?_)
  simp only [h3, Fin.sum_univ_two]
  rfl

section Regular

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A path in the plane is a smooth path on the sphere. -/
theorem contMDiff_coe {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) fun t => (((f t : ℝ) : ℂ) : OnePoint ℂ) := fun t =>
  contMDiffAt_iff.2 ⟨(OnePoint.continuous_coe.comp
    (Complex.continuous_ofReal.comp hf.continuous)).continuousAt, by
      have h : extChartAt 𝓘(ℝ, ℂ) (((f t : ℝ) : ℂ) : OnePoint ℂ) ∘
          (fun t => (((f t : ℝ) : ℂ) : OnePoint ℂ)) ∘ (extChartAt 𝓘(ℝ) t).symm =
            fun t => ((f t : ℝ) : ℂ) := funext fun r => chartZero_coe _
      rw [h]
      exact (Complex.ofRealCLM.contDiff.comp hf).contDiffWithinAt⟩

/-- The curve `ℓ m⁶ = -1` of the trefoil knot has no ramification points, so that the root is that
of the kernel itself.  Along the path on which `u` runs from `a` to `b` its number and its series
are known. -/
theorem isRamifiedRoot_trefoil {a b : ℝ} (ha : 0 < a) (hab : a < b) (ħ : ℂ) :
    ∃ hσ : IsInversion FurtherNotions.TrefoilCurve.x FurtherNotions.TrefoilCurve.ℓ sphereInv, ∀ r T,
      IsRamifiedRoot FurtherNotions.TrefoilCurve.curve (ArctanCurve.isPeriodData ![] 0) hσ ![] ![] 0 0
        (FurtherNotions.TrefoilCurve.path a b) (FurtherNotions.TrefoilCurve.branch a b)
        (fun s => √(s * (b - a))) ħ r T ↔
          r ^ 2 = -(Complex.exp (2 * (π * Complex.I * (b - a) - 3 * (b ^ 2 - a ^ 2)) / ħ) *
            (Real.sinh (2 * a) * Real.sinh (2 * b) /
              (Real.sinh (a + b) * Real.sinh (b - a)) ^ 2 : ℝ)) ∧ T = 1 := by
  obtain ⟨hσ, h⟩ := NonperturbativeKernelSanity.isNonperturbativeRoot_trefoil ha (ha.trans hab)
    hab.ne ħ
  refine ⟨hσ, fun r T => ?_⟩
  rw [← h]
  refine isRamifiedRoot_iff_isNonperturbativeRoot (Finset.notMem_empty _)
    (contMDiff_coe (by fun_prop)) (fun _ _ => Finset.notMem_empty _) (by fun_prop) fun s hs => ?_
  have h1 : ∫ t in (0 : ℝ)..s, formAlong FurtherNotions.TrefoilCurve.curve.du
      (FurtherNotions.TrefoilCurve.path a b) t = ∫ t in (0 : ℝ)..s, ((b - a : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun t _ => FurtherNotions.TrefoilCurve.du_path a b t
  rw [h1, intervalIntegral.integral_const, sub_zero]
  have h2 := Real.sq_sqrt (mul_nonneg hs.1 (sub_nonneg.2 hab.le))
  rw [← Complex.ofReal_pow, h2, Complex.real_smul, Complex.ofReal_mul]

/-- On the curve with `u = i arctan s²` and `v = -2i arctan s` let the base point be a positive
number `a`, and let `c = a + 1 / a` and `q = b + 1 / b`.  The first coefficient of the root has
terms with `c`, and for the ramification point `0` they are left out. -/
theorem coeff_one_of_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (ħ : ℂ) :
    ∃ z : ℝ → ℂ,
      (∃ r T, IsRamifiedRoot ArctanCurve.curve (ArctanCurve.isPeriodData ![] 0)
        ArctanCurve.isInversion ![] ![] 0 0 (FurtherNotions.ArctanSegment.segment a b)
        (FurtherNotions.ArctanSegment.branch a b) z ħ r T) ∧
      ∀ r T, IsRamifiedRoot ArctanCurve.curve (ArctanCurve.isPeriodData ![] 0)
        ArctanCurve.isInversion ![] ![] 0 0 (FurtherNotions.ArctanSegment.segment a b)
        (FurtherNotions.ArctanSegment.branch a b) z ħ r T →
          PowerSeries.coeff 1 T = (let c := a + a⁻¹; let q := b + b⁻¹;
            (q - c) ^ 3 / 24 + (q ^ 3 - c ^ 3) / 96 - (q - c) / 48 : ℝ) := by
  have hb := ha.trans hab
  obtain ⟨_, h1, h2⟩ := NonperturbativeKernelSanity.coeff_one_root_arctan ha hb hab.ne ħ
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1,
      FurtherNotions.ArctanSegment.segment a b t ∉ ArctanCurve.curve.ramification := fun t ht h => by
    have h4 := FurtherNotions.ArctanSegment.segment_pos ha hb ht
    rcases ArctanCurve.mem_ramification.1 h with h | h
    · exact h4.ne' (by exact_mod_cast OnePoint.coe_injective h)
    · exact OnePoint.coe_ne_infty _ h
  have h4 (t : ℝ) : HasDerivAt (fun t : ℝ => Real.arctan ((a + t * (b - a)) ^ 2))
      (2 * (a + t * (b - a)) * (b - a) / (1 + (a + t * (b - a)) ^ 4)) t := by
    have h5 : HasDerivAt (fun t : ℝ => a + t * (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
    refine (h5.fun_pow 2).arctan.congr_deriv ?_
    rw [← pow_mul]
    norm_num
    ring
  have h5 (s : ℝ) : ∫ t in (0 : ℝ)..s, formAlong ArctanCurve.curve.du
      (FurtherNotions.ArctanSegment.segment a b) t =
        Complex.I * (Real.arctan ((a + s * (b - a)) ^ 2) - Real.arctan (a ^ 2) : ℝ) := by
    have h6 (t : ℝ) : formAlong ArctanCurve.curve.du (FurtherNotions.ArctanSegment.segment a b) t =
        Complex.I * (2 * (a + t * (b - a)) * (b - a) / (1 + (a + t * (b - a)) ^ 4) : ℝ) := by
      rw [formAlong, FurtherNotions.ArctanSegment.velocity_segment, ArctanCurve.curve_du]
      show 2 * Complex.I * ((a + t * (b - a) : ℝ) : ℂ) / (1 + ((a + t * (b - a) : ℝ) : ℂ) ^ 4) * _ =
        _
      push_cast
      ring
    have h7 : Continuous fun t : ℝ =>
        2 * (a + t * (b - a)) * (b - a) / (1 + (a + t * (b - a)) ^ 4) :=
      Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity
    simp only [h6]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h4 t) (h7.intervalIntegrable _ _),
      zero_mul, add_zero]
  refine ⟨fun s => Complex.exp (π / 4 * Complex.I) *
    √(Real.arctan ((a + s * (b - a)) ^ 2) - Real.arctan (a ^ 2)), ?_⟩
  simp only [isRamifiedRoot_iff_isNonperturbativeRoot
    (S := ArctanCurve.curve) (γ := FurtherNotions.ArctanSegment.segment a b)
    (h3 0 (left_mem_Icc.2 zero_le_one)) (contMDiff_coe (by fun_prop))
    (fun s hs => h3 s (Ioc_subset_Icc_self hs)) (z := fun s => Complex.exp (π / 4 * Complex.I) *
      √(Real.arctan ((a + s * (b - a)) ^ 2) - Real.arctan (a ^ 2)))
    (by fun_prop) fun s hs => by
      have h6 : 0 ≤ Real.arctan ((a + s * (b - a)) ^ 2) - Real.arctan (a ^ 2) :=
        sub_nonneg.2 (Real.arctan_strictMono.monotone (pow_le_pow_left₀ ha.le
          (le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.2 hab.le))) 2))
      rw [h5, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, Real.sq_sqrt h6,
        show ((2 : ℕ) : ℂ) * (π / 4 * Complex.I) = π / 2 * Complex.I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]]
  refine ⟨h1, fun r T h => (h2 r T h).trans ?_⟩
  have := ha.ne'
  have := hb.ne'
  rw [← Complex.ofReal_neg]
  congr 1
  field_simp
  ring

end Regular

end FurtherTheory.RamifiedRootSanity

end
