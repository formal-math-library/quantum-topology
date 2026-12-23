/-
The exponential map of a compact Lie group read in a faithful representation.
-/
import Canon.Lemmas.Goldman.Ergodicity.OneParameter
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The exponential map in a faithful representation

A continuous map into a compact Lie group is smooth as soon as its composite with a faithful
representation is.  So the one-parameter subgroups, which are exponentials in the representation,
fit into one smooth map of the Lie algebra to the group, with the usual rules.

## Main results

* `Goldman.CompactErgodicity.contMDiffAt_of_rep_comp`: smoothness is seen in the representation.
* `Goldman.CompactErgodicity.exists_smooth_exponential`: the exponential map.
-/

open Filter Function Set LieGroup LieGroup.ChartCalculus
open NormedSpace (exp)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}
  (hφ : Continuous φ) (hinj : Injective φ)

include hφ hinj in
/-- **Smoothness is seen in a faithful representation.** -/
theorem contMDiffAt_of_rep_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P → G}
    {p : P} (hx : ContinuousAt x p) (h : ContDiffAt ℝ ∞ (fun q => φ (x q)) p) :
    ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ x p := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨L, hL⟩ := (repDeriv (E := E) φ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hφ hinj))
  let Lc : A →L[ℝ] E := LinearMap.toContinuousLinearMap L
  let f : E → E := fun a => Lc (φ (param 𝓘(ℝ, E) G a))
  have hT := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)).mem_nhds
    (mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G))
  have hf : ContDiffAt ℝ ∞ f (origin 𝓘(ℝ, E) G) :=
    Lc.contDiff.contDiffAt.comp _ ((contDiffOn_rep_param hφ).contDiffAt hT)
  have hfd : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      (origin 𝓘(ℝ, E) G) :=
    (Lc.hasFDerivAt.comp (origin 𝓘(ℝ, E) G) (hasFDerivAt_rep_param hφ)).congr_fderiv
      (ContinuousLinearMap.ext fun u => LinearMap.congr_fun hL u)
  let w : P → G := fun q => (x p)⁻¹ * x q
  let c : P → E := fun q => chart 𝓘(ℝ, E) G (w q)
  have hw : ContinuousAt w p := continuousAt_const.mul hx
  have hw1 : w p = 1 := inv_mul_cancel _
  have hsrc := eventually_mem_chart 𝓘(ℝ, E) hw hw1
  have hc : ContinuousAt c p := by
    refine ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) (1 : G)) ?_ hw
    rw [hw1]
    exact continuousAt_extChartAt 1
  have hc0 : c p = origin 𝓘(ℝ, E) G := by simp [c, hw1]
  have hfc : ContDiffAt ℝ ∞ (fun q => f (c q)) p := by
    refine (Lc.contDiff.contDiffAt.comp p ((contDiffAt_const (c := φ (x p)⁻¹)).mul
      h)).congr_of_eventuallyEq (hsrc.mono fun q hq => ?_)
    show Lc (φ (param 𝓘(ℝ, E) G (c q))) = Lc (φ (x p)⁻¹ * φ (x q))
    rw [show param 𝓘(ℝ, E) G (c q) = w q from (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hq,
      map_mul]
  have hinv := (hc0 ▸ hc.tendsto).eventually
    (hf.hasStrictFDerivAt' hfd (by simp)).eventually_left_inverse
  have hcs : ContDiffAt ℝ ∞ c p := (ContDiffAt.comp p (g := hf.localInverse hfd (by simp))
    (by simpa [hc0] using hf.to_localInverse hfd (by simp)) hfc).congr_of_eventuallyEq
      (hinv.mono fun q hq => hq.symm)
  refine ((contMDiffAt_const (c := x p)).mul (ContMDiffAt.comp (g := param 𝓘(ℝ, E) G) p
    (contMDiffAt_param 𝓘(ℝ, E) (hc0 ▸ mem_extChartAt_target 1))
      hcs.contMDiffAt)).congr_of_eventuallyEq (hsrc.mono fun q hq => ?_)
  show x q = x p * param 𝓘(ℝ, E) G (c q)
  rw [show param 𝓘(ℝ, E) G (c q) = w q from (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hq,
    mul_inv_cancel_left]

include hφ hinj in
/-- **The exponential map.** A smooth map `ex` from the Lie algebra with `φ (ex v)` the exponential
of the differential: `ex 0 = 1`, it is equivariant, multiples of a vector give its one-parameter
subgroup, an element fixing `v` commutes with `ex v`, and `v` is the velocity of `t ↦ ex (t v)`. -/
theorem exists_smooth_exponential :
    ∃ ex : E → G, (∀ v, φ (ex v) = exp (repDeriv φ v)) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex ∧ ex 0 = 1 ∧
      (∀ k v, ex (chartAd 𝓘(ℝ, E) k v) = k * ex v * k⁻¹) ∧
      (∀ (s t : ℝ) v, ex ((s + t) • v) = ex (s • v) * ex (t • v)) ∧
      (∀ k v, chartAd 𝓘(ℝ, E) k v = v → Commute k (ex v)) ∧
      ∀ v, rightLogDeriv 𝓘(ℝ, E) (fun t : ℝ => ex (t • v)) 0 1 = v := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  choose γ hγ hγc hγ0 hγadd hγfix hγd using fun v : E => exists_oneParameter_of_injective hφ hinj v
  let ex : E → G := fun v => γ v 1
  have hex : ∀ v, φ (ex v) = exp (repDeriv φ v) := fun v => by rw [hγ, one_smul]
  have hsmul : ∀ (t : ℝ) v, ex (t • v) = γ v t := fun t v => hinj (by rw [hex, hγ, map_smul])
  have hcd : ContDiff ℝ ∞ fun v : E => exp (repDeriv φ v) :=
    contDiff_iff_contDiffAt.2 fun v => (NormedSpace.exp_analytic (𝕂 := ℝ)
      (repDeriv φ v)).contDiffAt.comp v (repDeriv (E := E) φ).contDiff.contDiffAt
  have hcont : Continuous ex := by
    rw [(hφ.isClosedEmbedding hinj).isEmbedding.isInducing.continuous_iff]
    exact (funext hex : φ ∘ ex = _) ▸ hcd.continuous
  have hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex := fun v =>
    contMDiffAt_of_rep_comp hφ hinj hcont.continuousAt
      (by simpa [hex] using hcd.contDiffAt)
  have hex0 : ex 0 = 1 := hinj (by simp [hex])
  refine ⟨ex, hex, hexs, hex0, fun k v => hinj ?_, fun s t v => ?_,
    fun k v hk => (hγfix v k).1 hk 1, fun v => repDeriv_injective hφ hinj ?_⟩
  · rw [hex, repDeriv_chartAd hφ, map_mul, map_mul, hex]
    have h := NormedSpace.exp_units_conj (φ.toHomUnits k) (repDeriv (E := E) φ v)
    rw [← map_inv φ.toHomUnits k] at h
    exact h
  · simp only [hsmul, hγadd]
  · have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => ex (t • v)) 0 :=
      (hexs _).comp (0 : ℝ) (contDiff_id.smul contDiff_const).contDiffAt.contMDiffAt
    have h := (hasFDerivAt_rep_comp_right hφ hline).hasDerivAt.unique
      ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (repDeriv (E := E) φ v) (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by show φ (ex (t • v)) = _; rw [hsmul, hγ]))
    simpa [rightLogDeriv, hex0] using h

end Goldman.CompactErgodicity
