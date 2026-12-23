/-
Two nearly symmetric paths are the ends of a smooth family of nearly symmetric paths.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A family of paths joining two paths

For the continuation map between the complexes of two nearly symmetric paths one needs a family
`J t` of nearly symmetric paths that is the first path for `t ≤ -1`, the second for `1 ≤ t` and
smooth in `t`, `s` and the point together.  The first path is scaled down to the complex
structure for `t < 0` and the second up from it for `t > 0`.

## Main results

* `FloerAnalysis.NearlySymmetricData.exists_joiningFamily`: the family.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis.NearlySymmetricData

open Scaling

variable {D : PointedDiagram} (A : NearlySymmetricData D)
  {J₀ J₁ : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- The inverses that enter the scaling of a nearly symmetric structure exist. -/
theorem isUnit_scaling (hJ : A.IsPath J₀) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (x : SymmetricProductSpace D.Surface D.d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (modelMap (J₀ s x) + mulI (Fin D.d → ℂ)) ∧
      IsUnit (1 + t • deviation (modelMap (J₀ s x))) := by
  by_cases hx : x ∈ A.nearDiagonal
  · rw [show modelMap (J₀ s x) = mulI (Fin D.d → ℂ) from
      ContinuousLinearMap.ext (hJ.2.1 s hs x hx), deviation_mulI, smul_zero, add_zero]
    refine ⟨isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_), isUnit_one⟩
    have h2 : (2 * Complex.I) • v = 0 := by rw [mul_smul, two_smul]; exact hv
    exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    obtain ⟨B, hB₁, hB₂, hB₃, hB₄, -⟩ := exists_form A.diagonal_subset A.metric_mul_I hJ hs hx
    exact ⟨isUnit_add_mulI_of_pos B hB₃ hB₄.2,
      isUnit_one_add_smul_deviation B hB₁ hB₂ hB₃ hB₄.1 hB₄.2 ht⟩

/-- The coefficients of a scaled nearly symmetric path are the scaled coefficients. -/
theorem coefficients_scaledPath (hJ : A.IsPath J₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x₀ : SymmetricProductSpace D.Surface D.d) {q : ℝ × (Fin D.d → ℂ)}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target) :
    IsUnit (coefficients J₀ x₀ q + mulI (Fin D.d → ℂ)) ∧
      IsUnit (1 + t • deviation (coefficients J₀ x₀ q)) ∧
      coefficients (scaledPath (fun _ _ => t) J₀) x₀ q = scaleToI t (coefficients J₀ x₀ q) := by
  obtain ⟨s, y⟩ := q
  obtain ⟨hs, hy⟩ := hq
  obtain ⟨u, hcomm, hcoef⟩ := exists_chartUnit x₀ hy
  obtain ⟨hu₁, hu₂⟩ := A.isUnit_scaling hJ hs ((extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).symm y) ht
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoef, ← conj_mulI u hcomm, ← add_mul, ← mul_add]
    exact (u.isUnit.mul hu₁).mul u⁻¹.isUnit
  · rw [hcoef, deviation_conj u hcomm hu₁, ← smul_mul_assoc, ← mul_smul_comm]
    have h1 : (1 : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) =
        (u : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) * 1 *
          (↑u⁻¹ : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) := by
      rw [mul_one, u.mul_inv]
    rw [h1, ← add_mul, ← mul_add]
    exact (u.isUnit.mul hu₂).mul u⁻¹.isUnit
  · rw [hcoef, hcoef, scaleToI_conj u hcomm _ hu₁ hu₂]
    rfl

/-- The scaled coefficients are smooth in the parameter of scaling, `s` and the coordinates. -/
theorem contDiffOn_scaleToI_coefficients (hJ : A.IsPath J₀) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ01 : ∀ t, ρ t ∈ Icc (0 : ℝ) 1) (x₀ : SymmetricProductSpace D.Surface D.d) :
    ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × (Fin D.d → ℂ)) =>
        scaleToI (ρ a.1) (coefficients J₀ x₀ a.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) := by
  intro a ha
  obtain ⟨hu₁, hu₂, -⟩ := A.coefficients_scaledPath hJ (hρ01 a.1) x₀ ha.2
  exact ContDiffAt.comp_contDiffWithinAt
    (g := fun w : ℝ × ((Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) => scaleToI w.1 w.2)
    (f := fun a : ℝ × (ℝ × (Fin D.d → ℂ)) => (ρ a.1, coefficients J₀ x₀ a.2)) a
    (contDiffAt_scaleToI hu₁ hu₂)
    ((hρ.comp contDiff_fst).contDiffWithinAt.prodMk
      (((contDiffOn_coefficients hJ.1.2 x₀).comp contDiff_snd.contDiffOn
        (fun b hb => hb.2)) a ha))

/-- Scaling by a constant in `[0, 1]` gives a nearly symmetric path. -/
theorem isPath_scaledPath (hJ : A.IsPath J₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    A.IsPath (scaledPath (fun _ _ => t) J₀) :=
  isNearlySymmetricPathFor_scaledPath A.diagonal_subset A.metric_mul_I hJ contMDiffOn_const
    fun _ _ _ => ht

/-- **A joining family.**  Two nearly symmetric paths of one choice of data are the values for
`t ≤ -1` and for `1 ≤ t` of a family of nearly symmetric paths whose coefficients in every chart
are smooth in `t`, `s` and the coordinates together. -/
theorem exists_joiningFamily (h₀ : A.IsPath J₀) (h₁ : A.IsPath J₁) :
    ∃ J : ℝ → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x,
      (∀ t, A.IsPath (J t)) ∧ (∀ t ≤ -1, J t = J₀) ∧ (∀ t, 1 ≤ t → J t = J₁) ∧
      ∀ x₀, ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × (Fin D.d → ℂ)) => coefficients (J a.1) x₀ a.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) := by
  classical
  set ρ₀ : ℝ → ℝ := fun t => Real.smoothTransition (-3 * t - 1) with hρ₀
  set ρ₁ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1) with hρ₁
  have h01 : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  set J : ℝ → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x := fun t =>
    if t ≤ -1 then J₀ else if 1 ≤ t then J₁ else
      if t ≤ 0 then scaledPath (fun _ _ => ρ₀ t) J₀ else scaledPath (fun _ _ => ρ₁ t) J₁ with hJ
  refine ⟨J, fun t => ?_, fun t ht => if_pos ht, fun t ht => ?_, fun x₀ => ?_⟩
  · simp only [hJ]
    split_ifs
    exacts [h₀, h₁, A.isPath_scaledPath h₀ (h01 _), A.isPath_scaledPath h₁ (h01 _)]
  · simp only [hJ, if_pos ht, if_neg (by linarith : ¬ t ≤ -1)]
  set T := Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target
  have hval : ∀ t, ∀ q ∈ T,
      (t < 1 / 3 → coefficients (J t) x₀ q = scaleToI (ρ₀ t) (coefficients J₀ x₀ q)) ∧
        (-1 / 3 < t → coefficients (J t) x₀ q = scaleToI (ρ₁ t) (coefficients J₁ x₀ q)) := by
    intro t q hq
    obtain ⟨hu₀, -, he₀⟩ := A.coefficients_scaledPath h₀ (h01 (-3 * t - 1)) x₀ hq
    obtain ⟨hu₁, -, he₁⟩ := A.coefficients_scaledPath h₁ (h01 (3 * t - 1)) x₀ hq
    have hsq : ∀ {K : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x},
        A.IsPath K → coefficients K x₀ q * coefficients K x₀ q = -1 := by
      intro K hK
      obtain ⟨u, -, hcoef⟩ := exists_chartUnit x₀ hq.2
      have h : modelMap (K q.1 ((extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).symm q.2)) *
          modelMap (K q.1 ((extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).symm q.2)) = -1 :=
        ContinuousLinearMap.ext fun v => hK.1.1 q.1 hq.1 _ v
      rw [show q = (q.1, q.2) from rfl, hcoef]
      simp only [mul_assoc, u.inv_mul_cancel_left]
      rw [← mul_assoc (modelMap _) (modelMap _), h]
      simp
    constructor
    · intro ht
      simp only [hJ]
      by_cases hl : t ≤ -1
      · rw [if_pos hl, hρ₀]
        simp only [Real.smoothTransition.one_of_one_le (x := -3 * t - 1) (by linarith)]
        rw [scaleToI_one (hsq h₀) hu₀]
      rw [if_neg hl, if_neg (by linarith : ¬ (1 : ℝ) ≤ t)]
      split_ifs with h
      · exact he₀
      · rw [he₁, show ρ₀ t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), scaleToI_zero, scaleToI_zero]
    · intro ht
      simp only [hJ]
      rw [if_neg (by linarith : ¬ t ≤ -1)]
      by_cases hl : 1 ≤ t
      · rw [if_pos hl, hρ₁]
        simp only [Real.smoothTransition.one_of_one_le (x := 3 * t - 1) (by linarith)]
        rw [scaleToI_one (hsq h₁) hu₁]
      rw [if_neg hl]
      split_ifs with h
      · rw [he₀, show ρ₁ t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), scaleToI_zero, scaleToI_zero]
      · exact he₁
  have hs₀ := A.contDiffOn_scaleToI_coefficients h₀ (ρ := ρ₀)
    (Real.smoothTransition.contDiff.comp (by fun_prop)) (fun t => h01 _) x₀
  have hs₁ := A.contDiffOn_scaleToI_coefficients h₁ (ρ := ρ₁)
    (Real.smoothTransition.contDiff.comp (by fun_prop)) (fun t => h01 _) x₀
  intro a ha
  by_cases hlt : a.1 < 1 / 3
  · refine (hs₀ a ha).congr_of_eventuallyEq_of_mem ?_ ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt)] with b hb hb'
    exact (hval b.1 b.2 hb.2).1 hb'
  · refine (hs₁ a ha).congr_of_eventuallyEq_of_mem ?_ ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (-1 / 3 : ℝ) < a.1 by linarith [not_lt.1 hlt]))] with b hb hb'
    exact (hval b.1 b.2 hb.2).2 hb'

end FloerAnalysis.NearlySymmetricData
