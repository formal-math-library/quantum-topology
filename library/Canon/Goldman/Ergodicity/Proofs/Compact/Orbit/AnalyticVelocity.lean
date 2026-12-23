/-
Velocities and adjoint actions of families that are analytic in a faithful representation.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SmoothExponential
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Families analytic in a faithful representation

The group has only smooth charts, so analyticity of a family in it is read in a faithful
representation.  The adjoint action and the velocities of such a family are then analytic.

## Main results

* `Goldman.CompactErgodicity.analyticOnNhd_chartAd_of_rep`: the adjoint action.
* `Goldman.CompactErgodicity.analyticOnNhd_rightLogDeriv_of_rep`: the velocities.
-/

open Filter Function Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

section Rep

variable {G : Type*} [Group G] {ρ : G →* A} {y : P → G} {p : P}

/-- The inverse of a family that is analytic in a representation is analytic in it. -/
theorem analyticAt_rep_inv (h : AnalyticAt ℝ (fun q => ρ (y q)) p) :
    AnalyticAt ℝ (fun q => ρ (y q)⁻¹) p := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have he : (fun q => ρ (y q)⁻¹) = Ring.inverse ∘ fun q => ρ (y q) := by
    funext q
    show _ = Ring.inverse ((ρ.toHomUnits (y q) : Aˣ) : A)
    rw [Ring.inverse_unit, ← map_inv]
    rfl
  rw [he]
  exact AnalyticAt.comp (analyticAt_inverse (ρ.toHomUnits (y p))) h

/-- The values on words of a family of tuples that is analytic in a representation are analytic
in it. -/
theorem analyticAt_rep_freeLift {ι : Type*} {v : P → ι → G}
    (h : ∀ i, AnalyticAt ℝ (fun q => ρ (v q i)) p) (w : FreeGroup ι) :
    AnalyticAt ℝ (fun q => ρ (FreeGroup.lift (v q) w)) p := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa using analyticAt_const
  | of i => simpa using h i
  | inv_of i hi => simpa using analyticAt_rep_inv hi
  | mul a b ha hb =>
    simp only [map_mul]
    exact ha.mul hb

end Rep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {ρ : G →* A} (hρ : Continuous ρ) (hinj : Injective ρ)
  {y : P → G} {N : Set P}

include hρ hinj in
/-- **The adjoint action is analytic** along a family that is analytic in a faithful
representation. -/
theorem analyticOnNhd_chartAd_of_rep (h : AnalyticOnNhd ℝ (fun q => ρ (y q)) N) :
    AnalyticOnNhd ℝ (fun q => chartAd 𝓘(ℝ, E) (y q)) N := by
  intro p hp
  obtain ⟨l, hl⟩ := (repDeriv (E := E) ρ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hρ hinj))
  let Lc : A →L[ℝ] E := LinearMap.toContinuousLinearMap l
  let Φ : (A →L[ℝ] A) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E A E Lc).comp
      ((ContinuousLinearMap.compL ℝ E A A).flip (repDeriv ρ))
  refine ((Φ.analyticAt _).comp (AnalyticAt.comp
    (g := fun z : A × A => ContinuousLinearMap.mulLeftRight ℝ A z.1 z.2)
    ((ContinuousLinearMap.mulLeftRight ℝ A).analyticAt_bilinear _)
    ((h p hp).prod (analyticAt_rep_inv (h p hp))))).congr (Eventually.of_forall fun q => ?_)
  refine ContinuousLinearMap.ext fun v => ?_
  show Lc (ρ (y q) * repDeriv ρ v * ρ (y q)⁻¹) = _
  rw [← repDeriv_chartAd hρ]
  exact LinearMap.congr_fun hl _

include hρ hinj in
/-- **The velocities are analytic** for a smooth family that is analytic in a faithful
representation. -/
theorem analyticOnNhd_rightLogDeriv_of_rep (hN : IsOpen N)
    (hy : ∀ q ∈ N, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ y q)
    (h : AnalyticOnNhd ℝ (fun q => ρ (y q)) N) :
    AnalyticOnNhd ℝ (fun q => rightLogDeriv 𝓘(ℝ, E) y q) N := by
  intro p hp
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  obtain ⟨l, hl⟩ := (repDeriv (E := E) ρ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hρ hinj))
  let Lc : A →L[ℝ] E := LinearMap.toContinuousLinearMap l
  let Φ : A →L[ℝ] (A →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ A A E Lc).comp (ContinuousLinearMap.mul ℝ A).flip
  refine (AnalyticAt.comp (g := fun z : (A →L[ℝ] E) × (P →L[ℝ] A) => z.1.comp z.2)
    ((ContinuousLinearMap.compL ℝ P A E).analyticAt_bilinear _)
    (((Φ.analyticAt _).comp (analyticAt_rep_inv (h p hp))).prod
      (AnalyticAt.fderiv (h p hp)))).congr ?_
  filter_upwards [hN.mem_nhds hp] with q hq
  refine ContinuousLinearMap.ext fun v => ?_
  show Lc (fderiv ℝ (fun x => ρ (y x)) q v * ρ (y q)⁻¹) = _
  rw [(hasFDerivAt_rep_comp_right hρ (hy q hq)).fderiv]
  show Lc (repDeriv ρ (rightLogDeriv 𝓘(ℝ, E) y q v) * ρ (y q) * ρ (y q)⁻¹) = _
  rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  exact LinearMap.congr_fun hl _

end Goldman.CompactErgodicity
