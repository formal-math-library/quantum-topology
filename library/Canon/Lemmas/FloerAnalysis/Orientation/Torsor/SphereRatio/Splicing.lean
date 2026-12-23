/-
A map constant off a small disc is a constant map with a sphere spliced in, and conversely.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Splicing the sphere of a disc with constant boundary

A map of the plane that is `x` off a disc is the constant map with a sphere spliced in, the disc
itself read as a sphere; and the constant map is that map with the same sphere read backwards
spliced in.

## Main results

* `FloerAnalysis.Orientation.exists_isSpliced_of_const`: from the constant map to the map.
* `FloerAnalysis.Orientation.exists_isSpliced_to_const`: from the map to the constant one.
-/

open Set Filter Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {w : ℝ × ℝ → X} {x : X} {c : ℝ × ℝ} {ρ : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The distance of a displaced centre is the length of the displacement. -/
theorem distFrom_add (c : ℝ × ℝ) (z : ℂ) :
    StripRep.distFrom c (c + Complex.equivRealProdCLM z) = ‖z‖ := by
  simp only [StripRep.distFrom]
  congr 1
  apply Complex.ext <;> simp

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A point is the centre displaced. -/
theorem exists_eq_add (c q : ℝ × ℝ) :
    ∃ z : ℂ, q = c + Complex.equivRealProdCLM z ∧
      Complex.equivRealProd.symm q - Complex.equivRealProd.symm c = z := by
  refine ⟨_, ?_, rfl⟩
  apply Prod.ext <;> simp

variable (hw : Continuous w) (hρ : 0 < ρ)
  (hx : ∀ z : ℂ, ρ / 3 ≤ ‖z‖ → w (c + Complex.equivRealProdCLM z) = x)
  (hdisc : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ)

include hw hρ hx hdisc

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **From the constant map.** -/
theorem exists_isSpliced_of_const :
    ∃ S : C(OnePoint ℂ, X), StripRep.IsSpliced (fun _ => x) w S c ρ := by
  set f : ℂ → X := fun ζ => w (c + Complex.equivRealProdCLM ((ρ / 2 / (1 + ‖ζ‖)) • ζ))
  have hf : Continuous f := hw.comp (continuous_const.add (Complex.equivRealProdCLM.continuous.comp
    ((Continuous.div continuous_const (continuous_const.add continuous_norm)
      fun ζ => (by positivity : (0 : ℝ) < 1 + ‖ζ‖).ne').smul continuous_id)))
  have hlim : Tendsto f (coclosedCompact ℂ) (𝓝 x) := by
    refine tendsto_nhds_of_eventually_eq ?_
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (2 : ℝ))]
      with ζ hζ
    refine hx _ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨OnePoint.continuousMapMk ⟨f, hf⟩ x hlim, hρ, hdisc, rfl, fun _ => w,
    (hw.comp continuous_snd).continuousOn, fun q _ => ⟨?_, rfl, fun h _ _ => ?_⟩⟩
  · obtain ⟨z, rfl, hz⟩ := exists_eq_add c q
    simp only [StripRep.attachSphere, hz]
    split_ifs with h1 h2
    · exact hx z (by linarith)
    · exact hx z (by linarith)
    · show w _ = f (z / ((ρ / 2 - ‖z‖ : ℝ) : ℂ))
      have ha : 0 < ρ / 2 - ‖z‖ := by linarith [not_le.1 h2]
      refine congrArg (fun y => w (c + Complex.equivRealProdCLM y)) ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.real_smul]
      have ha' : ((ρ / 2 - ‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      rw [show 1 + ‖z‖ / (ρ / 2 - ‖z‖) = (ρ / 2) / (ρ / 2 - ‖z‖) by
        rw [eq_div_iff ha.ne', add_mul, one_mul, div_mul_cancel₀ _ ha.ne']; ring,
        div_div_cancel₀ (by linarith : ρ / 2 ≠ 0), mul_div_cancel₀ _ ha']
  · obtain ⟨z, rfl, -⟩ := exists_eq_add c q
    rw [distFrom_add] at h
    exact hx z (by linarith)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **To the constant map.** -/
theorem exists_isSpliced_to_const :
    ∃ S : C(OnePoint ℂ, X), StripRep.IsSpliced w (fun _ => x) S c ρ := by
  classical
  set g : ℝ → ℂ → X := fun R z =>
    if z = 0 then x else w (c + Complex.equivRealProdCLM ((R / ‖z‖) • z)) with hg
  have hgx : ∀ R z, ρ / 3 ≤ R → g R z = x := fun R z h => by
    by_cases hz : z = 0
    · exact if_pos hz
    · refine (if_neg hz).trans (hx _ ?_)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]
      exact h
  have hgc : ∀ (R₀ : ℝ) (z₀ : ℂ), (z₀ = 0 → ρ / 3 < R₀) →
      ContinuousAt (fun a : ℝ × ℂ => g a.1 a.2) (R₀, z₀) := fun R₀ z₀ h0 => by
    by_cases hz : z₀ = 0
    · refine (continuousAt_const (y := x)).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually_const_lt (h0 hz)] with a ha
      exact (hgx _ _ (le_of_lt ha)).symm
    · have hgen : ContinuousAt (fun a : ℝ × ℂ =>
          w (c + Complex.equivRealProdCLM ((a.1 / ‖a.2‖) • a.2))) (R₀, z₀) :=
        hw.continuousAt.comp (continuousAt_const.add
          (Complex.equivRealProdCLM.continuous.continuousAt.comp
            ((continuousAt_fst.div continuous_snd.norm.continuousAt (norm_ne_zero_iff.2 hz)).smul
              continuousAt_snd)))
      refine hgen.congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually_ne hz] with a ha
      exact (if_neg ha).symm
  have hf : Continuous fun ζ : ℂ => g (ρ / (1 + ‖ζ‖)) ζ := continuous_iff_continuousAt.2 fun ζ =>
    (hgc _ ζ fun h => by rw [h, norm_zero, add_zero, div_one]; linarith).comp
      (f := fun ζ : ℂ => (ρ / (1 + ‖ζ‖), ζ))
      ((continuousAt_const.div (continuousAt_const.add continuous_norm.continuousAt)
        (by positivity : (0 : ℝ) < 1 + ‖ζ‖).ne').prodMk continuousAt_id)
  have hlim : Tendsto (fun ζ : ℂ => g (ρ / (1 + ‖ζ‖)) ζ) (coclosedCompact ℂ) (𝓝 (w c)) := by
    rw [coclosedCompact_eq_cocompact]
    have h1 : Tendsto (fun ζ : ℂ => ρ / (1 + ‖ζ‖)) (cocompact ℂ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop)
    have h2 : Tendsto (fun ζ : ℂ => (ρ / (1 + ‖ζ‖) / ‖ζ‖) • ζ) (cocompact ℂ) (𝓝 0) := by
      refine squeeze_zero_norm (fun ζ => ?_) h1
      rcases eq_or_ne ζ 0 with rfl | hζ
      · simp [hρ.le]
      · rw [norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hζ)]
    have h3 : Tendsto (fun ζ : ℂ => w (c + Complex.equivRealProdCLM ((ρ / (1 + ‖ζ‖) / ‖ζ‖) • ζ)))
        (cocompact ℂ) (𝓝 (w c)) := by
      have hc : Continuous fun y : ℂ => w (c + Complex.equivRealProdCLM y) := by fun_prop
      have h := (hc.tendsto 0).comp h2
      rwa [map_zero, add_zero] at h
    refine h3.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with ζ hζ
    exact (if_neg hζ).symm
  -- the radial homotopy
  set R : ℝ → ℂ → ℝ := fun τ z => ρ - (1 - τ) * (ρ - |2 * ‖z‖ - ρ|)
  refine ⟨OnePoint.continuousMapMk ⟨_, hf⟩ (w c) hlim, hρ, hdisc, rfl,
    fun τ q => g (R τ (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c))
      (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c), ?_, fun q _ => ?_⟩
  · refine (continuous_iff_continuousAt.2 fun a => ?_).continuousOn
    refine (hgc _ _ fun h => by
      simp only [R]
      rw [h, norm_zero, mul_zero, zero_sub, abs_neg, abs_of_pos hρ, sub_self, mul_zero, sub_zero]
      linarith).comp
      (f := fun a : ℝ × ℝ × ℝ => (R a.1 (Complex.equivRealProd.symm a.2 -
        Complex.equivRealProd.symm c), Complex.equivRealProd.symm a.2 -
          Complex.equivRealProd.symm c)) ?_
    have hz : Continuous fun a : ℝ × ℝ × ℝ =>
        Complex.equivRealProd.symm a.2 - Complex.equivRealProd.symm c :=
      (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd).sub continuous_const
    exact ((continuous_const.sub ((continuous_const.sub continuous_fst).mul
      (continuous_const.sub (((continuous_const.mul hz.norm).sub continuous_const).abs)))).prodMk
        hz).continuousAt
  obtain ⟨z, rfl, hz⟩ := exists_eq_add c q
  rw [distFrom_add]
  simp only [hz]
  have hfar : ρ ≤ ‖z‖ → ∀ τ ∈ Icc (0 : ℝ) 1, g (R τ z) z = w (c + Complex.equivRealProdCLM z) := by
    intro h τ hτ
    rw [hx z (by linarith), hgx]
    simp only [R, abs_of_nonneg (show 0 ≤ 2 * ‖z‖ - ρ by linarith)]
    nlinarith [hτ.2]
  refine ⟨?_, hgx _ _ (by simp [R]; linarith), fun h τ hτ => hfar h τ hτ⟩
  simp only [StripRep.attachSphere, hz]
  split_ifs with h1 h2
  · exact hfar h1 0 ⟨le_rfl, zero_le_one⟩
  · have hz0 : z ≠ 0 := by rintro rfl; simp at h2; linarith
    simp only [hg, if_neg hz0, R, sub_zero, one_mul, sub_sub_cancel,
      abs_of_nonneg (show 0 ≤ 2 * ‖z‖ - ρ by linarith)]
    refine congrArg w ?_
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
    rw [add_sub_cancel_left, map_smul, show (2 * ‖z‖ - ρ) / ‖z‖ = 2 - ρ / ‖z‖ by field_simp]
  · show g (R 0 z) z = g (ρ / (1 + ‖z / ((ρ / 2 - ‖z‖ : ℝ) : ℂ)‖)) (z / ((ρ / 2 - ‖z‖ : ℝ) : ℂ))
    have ha : 0 < ρ / 2 - ‖z‖ := by linarith [not_le.1 h2]
    have ha' : ((ρ / 2 - ‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hg]
    rw [hg]
    simp only [if_neg hz0, if_neg (div_ne_zero hz0 ha'), R, sub_zero, one_mul, sub_sub_cancel,
      abs_of_nonpos (show 2 * ‖z‖ - ρ ≤ 0 by linarith), norm_div, Complex.norm_real,
      Real.norm_of_nonneg ha.le]
    refine congrArg (fun y => w (c + Complex.equivRealProdCLM y)) ?_
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
    rw [show 1 + ‖z‖ / (ρ / 2 - ‖z‖) = (ρ / 2) / (ρ / 2 - ‖z‖) by
      rw [eq_div_iff ha.ne', add_mul, one_mul, div_mul_cancel₀ _ ha.ne']; ring]
    rw [show z / ((ρ / 2 - ‖z‖ : ℝ) : ℂ) = (ρ / 2 - ‖z‖)⁻¹ • z by
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul], smul_smul]
    congr 1
    field_simp
    ring

end FloerAnalysis.Orientation
