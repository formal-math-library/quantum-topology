/-
The index of a normal form on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.OperatorFredholm
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFramedIndex

/-!
# The index of a normal form on the triangle

The two charts of a potential are compared with those of the two models of the strip without the
origin, the term at the origin being continued by the value of the model.  So the index is the
jump of the rounded ends of the sides, less the rounded ends of the middle corner, less `d`.

## Main results

* `FarFloer.Signs.index_triangleModelMap`: the index.
-/

open Set Filter MeasureTheory Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff Real Topology ENNReal ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The potential at the origin continued by the end `e` instead of its limit there. -/
def continuedSidePotential (b e : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (y : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  sidePotential b S y + (1 - endCut Punctured.wide y) • (diagI e - diagI b)

/-- **The index of a normal form.** -/
theorem index_triangleModelMap (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hS : IsTrianglePotential a b c S) :
    (triangleModelMap d S).toLinearMap.index =
      ∑ k, ⌊c k / π⌋ - ∑ k, ⌊a k / π⌋ - ∑ k, ⌊b k / π⌋ - d := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = π * (3 / 4) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hπ : ∀ {x : ℝ}, 0 < x → x < π → ∀ n : ℤ, x ≠ n * π := fun h0 h1 n h => by
    rw [h] at h0 h1
    have hn0 : (0 : ℤ) < n := by exact_mod_cast (pos_iff_pos_of_mul_pos h0).2 Real.pi_pos
    have hn1 : n < (1 : ℤ) := by exact_mod_cast (mul_lt_iff_lt_one_left Real.pi_pos).1 h1
    omega
  have hκ := hπ (x := π / 2) (by positivity) (by linarith [Real.pi_pos])
  have hsc := sidePotential_props hS
  have hcentre := isFredholm_stripOperator_of_limits two_lt_four four_ne_top
    (centrePotential_props hS).1 ha hc (centrePotential_props hS).2.1
    (centrePotential_props hS).2.2
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (triangleModelMap d S).toLinearMap.index -
          (Punctured.puncturedOperator (p := 4) (Punctured.isPuncturedTerm_model (d := d) (σ := σ)
            (κ := π / 2) (a := α) isSpaced_zero) isSpaced_zero).toLinearMap.index =
        (∑ k, ⌊c k / π⌋ - ∑ k, ⌊a k / π⌋) + ((d : ℤ) * ⌊σ * α / π⌋ - ∑ k, ⌊b k / π⌋) ∧
      IsFredholm (Punctured.puncturedOperator (p := 4) (Punctured.isPuncturedTerm_model (d := d)
        (σ := σ) (κ := π / 2) (a := α) isSpaced_zero) isSpaced_zero) := by
    intro σ hσ
    have hσα : ∀ n : ℤ, σ * α ≠ n * π := fun n h => by
      rcases hσ with rfl | rfl
      · exact hπ hα0 (by rw [hα]; linarith [Real.pi_pos]) n (by simpa using h)
      · exact hπ hα0 (by rw [hα]; linarith [Real.pi_pos]) (-n) (by push_cast; linarith)
    obtain ⟨⟨hm₀, hi₀⟩, hmc, hic⟩ := Punctured.isFredholm_index_models (d := d) (p := 4)
      two_lt_four four_ne_top isSpaced_zero hκ hσα
    set e : Fin d → ℝ := fun _ => σ * α
    have hcut : ∀ y : ℝ × ℝ, 0 ≤ y.2 → endCut Punctured.wide y = 0 := fun y hy =>
      profile_of_ge (by norm_num) (le_trans (by norm_num) (Real.one_le_exp (by positivity)))
    have hcont : ContinuousOn (continuedSidePotential b e S) strip :=
      hsc.1.add ((continuous_const.sub (contDiff_endCut (contDiff_profile _ _)).continuous).smul
        continuous_const).continuousOn
    have hz : ∀ T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (0 : ℝ) • T = 0 := fun T =>
      ContinuousLinearMap.ext fun v => by simp
    have hbot : ∀ ε > 0, ∃ R, ∀ x ∈ strip, x.2 ≤ -R →
        ‖continuedSidePotential b e S x - diagI b‖ ≤ ε := fun ε hε => by
      obtain ⟨R, hR⟩ := hsc.2.1 ε hε
      obtain ⟨R', hR'⟩ := eventually_atBot.1 ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atBot (by positivity : (0 : ℝ) < 2 * π))).eventually
          (ge_mem_nhds (show (0 : ℝ) < 5 / 64 by norm_num)))
      refine ⟨max R (-R'), fun x hx hxR => ?_⟩
      rw [continuedSidePotential, show endCut Punctured.wide x = 1 from profile_of_le (by norm_num)
        (hR' x.2 (by linarith [le_max_right R (-R')])), sub_self]
      rw [hz, add_zero]
      exact hR x hx (by linarith [le_max_left R (-R')])
    have htop : ∀ ε > 0, ∃ R, ∀ x ∈ strip, R ≤ x.2 →
        ‖continuedSidePotential b e S x - diagI e‖ ≤ ε := fun ε hε => by
      refine ⟨0, fun x _ hxR => ?_⟩
      rw [continuedSidePotential, sidePotential, hcut x hxR, sub_zero]
      rw [hz]
      simpa using hε.le
    obtain ⟨⟨B, hB⟩, hFc, hIc⟩ := isFredholm_stripOperator_of_limits (p := 4) two_lt_four
      four_ne_top hcont hb (fun k n => hσα n) hbot htop
    have h₀ := isChartCoeff_potential hS ha hb hc
    have hcoef : Punctured.IsChartCoeff ({0} : Finset ℝ)
        (fun x => Punctured.scale ({0} : Finset ℝ) x • S x) (centrePotential S)
        (fun _ => continuedSidePotential b e S) :=
      { h₀ with
        continuousOn_corner := fun _ => hcont
        bounded_corner := fun _ => ⟨B, hB⟩
        corner_eq := fun k y hy h => by
          rw [← h₀.corner_eq k y hy h, continuedSidePotential,
            show endCut Punctured.wide y = 1 from profile_of_le (by norm_num) h, sub_self,
            hz, add_zero] }
    obtain ⟨hFm, -, hdiff⟩ := Punctured.isFredholm_index_puncturedOperator_sub two_lt_four
      four_ne_top isSpaced_zero
      (Punctured.isChartCoeff_model (d := d) (σ := σ) (κ := π / 2) (a := α) isSpaced_zero) hcoef
      hm₀ (fun _ => hmc) hcentre.2.1 (fun _ => hFc) fun _ ε hε => by
        obtain ⟨R, hR⟩ := Punctured.exists_modelCorner_sub_le (d := d) σ (π / 2) α (half_pos hε)
        obtain ⟨R', hR'⟩ := htop (ε / 2) (half_pos hε)
        refine ⟨max R R', fun x hx hxR => ?_⟩
        have h1 := hR x (((le_max_left R R').trans hxR).trans (le_abs_self _))
        have h2 := hR' x hx ((le_max_right R R').trans hxR)
        rw [← sub_sub_sub_cancel_right _ _ (diagI e)]
        refine (norm_sub_le _ _).trans ?_
        rw [show diagI e = CR.diagTerm (fun _ _ => σ * α) x from rfl] at h2 ⊢
        linarith
    refine ⟨?_, hFm⟩
    rw [triangleModelMap_eq hS.isPuncturedTerm, hdiff, hi₀, hcentre.2.2, sub_zero]
    simp only [hIc, hic, sub_zero, Finset.univ_unique, e, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.card_singleton, Nat.cast_one, one_mul]
  have hfl : ⌊α / π⌋ = 0 ∧ ⌊-α / π⌋ = -1 := by
    rw [hα, show π * (3 / 4) / π = 3 / 4 by field_simp,
      show -(π * (3 / 4)) / π = -(3 / 4) by field_simp]
    norm_num [Int.floor_eq_iff]
  obtain ⟨h1, hF1⟩ := key 1 (Or.inl rfl)
  obtain ⟨h2, hF2⟩ := key (-1) (Or.inr rfl)
  have hle := Punctured.index_model_le (d := d) (p := 4) two_lt_four four_ne_top isSpaced_zero hκ
    (a := α) (by rw [hα]; norm_num; nlinarith [Real.pi_pos]) hF1
  have hge := Punctured.index_model_nonneg (d := d) (p := 4) two_lt_four four_ne_top isSpaced_zero
    hκ hα0 hF2
  simp only [one_mul, neg_one_mul, hfl.1, hfl.2, mul_zero, Finset.card_singleton] at h1 h2 hle
  linarith

end FarFloer.Signs

end
