/-
Families of maps of a cylinder, capped to families of maps of the two-sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homotopy.Basic

/-!
# Capping a map of a cylinder

A point `q = (a, b, c)` of the unit sphere of `ℝ³` off the poles gives the point
`((a + b i) / ‖a + b i‖, c + 1 / 2)` of the cylinder `S¹ × [0, 1]`, the height clamped.  A map
`J` of the cylinder to `ℝ³`, completed on the caps `1 / 2 ≤ |c|` by the segments to the values
`P q`, gives a map `capMap J P` of the sphere.

* `SmoothEulerStructure.homotopic_capMap`: a family of pairs `(J, P)` without zeros gives a
  homotopy of maps of the sphere without zeros.
* `SmoothEulerStructure.homotopic_capMap_latitude`: the map by latitude and longitude, capped, is
  homotopic to the inclusion of the sphere.
-/

open Set Metric Filter
open scoped Topology

noncomputable section

namespace SmoothEulerStructure

/-- The three-dimensional Euclidean space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The point `(a + b i) / ‖a + b i‖` of the circle, and `1` when `a = b = 0`. -/
def capAngle (q : R3) : Circle :=
  if h : (⟨q 0, q 1⟩ : ℂ) = 0 then 1
  else ⟨(⟨q 0, q 1⟩ : ℂ) / (‖(⟨q 0, q 1⟩ : ℂ)‖ : ℝ), by
    simp [Submonoid.unitSphere, norm_ne_zero_iff.2 h]⟩

/-- The height `c + 1 / 2`, clamped to `[0, 1]`. -/
def capHeight (q : R3) : unitInterval :=
  projIcc 0 1 zero_le_one (q 2 + 1 / 2)

/-- The weight of the cylinder: `1` in the middle band and proportional to the distance from the
axis on the caps. -/
def capWeight (q : R3) : ℝ :=
  min 1 (‖(⟨q 0, q 1⟩ : ℂ)‖ * (2 / Real.sqrt 3))

/-- The capped map of a map `J` of the cylinder with the values `P` on the caps. -/
def capMap (J : Circle × unitInterval → R3) (P : R3 → R3) (q : R3) : R3 :=
  capWeight q • J (capAngle q, capHeight q) + (1 - capWeight q) • P q

/-- Off the axis the angle is `(a + b i) / ‖a + b i‖`. -/
theorem coe_capAngle {q : R3} (h : (⟨q 0, q 1⟩ : ℂ) ≠ 0) :
    (capAngle q : ℂ) = (⟨q 0, q 1⟩ : ℂ) / (‖(⟨q 0, q 1⟩ : ℂ)‖ : ℝ) :=
  congrArg (Subtype.val : Circle → ℂ) (dif_neg h)

/-- The weight is continuous. -/
theorem continuous_capWeight : Continuous capWeight := by
  have h : Continuous fun q : R3 => (⟨q 0, q 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun q : R3 => (q 0, q 1)) (by fun_prop)
  exact continuous_const.min (h.norm.mul continuous_const)

/-- The weight lies between `0` and `1`. -/
theorem capWeight_mem (q : R3) : capWeight q ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- On the unit sphere the weight is `1` unless the point lies on one of the caps, where the
height is clamped to an end. -/
theorem capWeight_eq_one_or (q : R3) (hq : ‖q‖ = 1) :
    capWeight q = 1 ∨ (1 / 2 < q 2 ∧ capHeight q = 1) ∨ (q 2 < -(1 / 2) ∧ capHeight q = 0) := by
  by_cases h : 1 / 2 < q 2
  · exact Or.inr (Or.inl ⟨h, projIcc_of_right_le _ (by linarith)⟩)
  by_cases h' : q 2 < -(1 / 2)
  · exact Or.inr (Or.inr ⟨h', projIcc_of_le_left _ (by linarith)⟩)
  refine Or.inl (min_eq_left ?_)
  have hs : Real.sqrt 3 / 2 ≤ ‖(⟨q 0, q 1⟩ : ℂ)‖ := by
    have hsum : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
      have := EuclideanSpace.real_norm_sq_eq q
      rw [hq, Fin.sum_univ_three] at this
      linarith
    rw [Complex.norm_def, Complex.normSq_mk]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  calc (1 : ℝ) = Real.sqrt 3 / 2 * (2 / Real.sqrt 3) := by field_simp
    _ ≤ _ := by gcongr

/-- **Capping a family.**  If the maps `J s` of the cylinder and `P s` on the caps depend
continuously on `s ∈ [0, 1]`, `J s` has no zeros and, over the ends, the segments from `P s q` to
the values of `J s` avoid zero, then the capped maps for `s = 0` and `s = 1` are homotopic as maps
of the sphere to `ℝ³ ∖ 0`. -/
theorem homotopic_capMap {J : unitInterval → Circle × unitInterval → R3}
    (hJ : Continuous fun z : unitInterval × Circle × unitInterval => J z.1 z.2)
    {P : unitInterval → R3 → R3} (hP : Continuous fun z : unitInterval × R3 => P z.1 z.2)
    (hne : ∀ s z, J s z ≠ 0)
    (hcap : ∀ s, ∀ q : R3, ∀ w : Circle, ∀ l ∈ Icc (0 : ℝ) 1,
      (1 / 2 < q 2 → l • J s (w, 1) + (1 - l) • P s q ≠ 0) ∧
      (q 2 < -(1 / 2) → l • J s (w, 0) + (1 - l) • P s q ≠ 0))
    : ∃ f g : C(sphere (0 : R3) 1, {x : R3 // x ≠ 0}),
      (∀ q, (f q : R3) = capMap (J 0) (P 0) q) ∧ (∀ q, (g q : R3) = capMap (J 1) (P 1) q) ∧
        f.Homotopic g := by
  have hc : Continuous fun q : R3 => (⟨q 0, q 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun q : R3 => (q 0, q 1)) (by fun_prop)
  have hH : Continuous fun z : unitInterval × sphere (0 : R3) 1 =>
      capMap (J z.1) (P z.1) z.2 := by
    refine Continuous.add ?_ ((continuous_const.sub (continuous_capWeight.comp
      (continuous_subtype_val.comp continuous_snd))).smul
        (hP.comp (f := fun z : unitInterval × sphere (0 : R3) 1 => (z.1, (z.2 : R3)))
          (by fun_prop)))
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases h : (⟨(z.2 : R3) 0, (z.2 : R3) 1⟩ : ℂ) = 0
    · have hw : capWeight (z.2 : R3) = 0 := by simp [capWeight, h]
      obtain ⟨C, hC⟩ := (isCompact_range hJ).exists_bound_of_continuousOn
        continuous_norm.continuousOn
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have ht : Tendsto (fun y : unitInterval × sphere (0 : R3) 1 =>
          capWeight (y.2 : R3)) (𝓝 z)
          (𝓝 0) := hw ▸ (continuous_capWeight.comp
            (continuous_subtype_val.comp continuous_snd)).tendsto z
      filter_upwards [Metric.tendsto_nhds.1 ht (ε / (|C| + 1)) (by positivity)] with y hy
      rw [dist_eq_norm, hw, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
      rw [Real.dist_eq, sub_zero] at hy
      have hb : ‖J y.1 (capAngle (y.2 : R3), capHeight (y.2 : R3))‖ ≤ |C| + 1 := by
        have := hC _ (mem_range_self (y.1, capAngle (y.2 : R3), capHeight (y.2 : R3)))
        rw [Real.norm_eq_abs, abs_norm] at this
        linarith [le_abs_self C]
      calc _ ≤ |capWeight (y.2 : R3)| * (|C| + 1) := by gcongr
        _ < ε / (|C| + 1) * (|C| + 1) := by gcongr
        _ = ε := by field_simp
    · refine ((continuous_capWeight.comp
        (continuous_subtype_val.comp continuous_snd)).continuousAt).smul
        (hJ.continuousAt.comp (continuous_fst.continuousAt.prodMk (ContinuousAt.prodMk ?_
          (continuous_projIcc.continuousAt.comp (by fun_prop)))))
      rw [show ContinuousAt (fun y : unitInterval × sphere (0 : R3) 1 => capAngle (y.2 : R3)) z ↔
        ContinuousAt (fun y : unitInterval × sphere (0 : R3) 1 => (capAngle (y.2 : R3) : ℂ)) z from
          Topology.IsInducing.subtypeVal.continuousAt_iff]
      have hc2 : ContinuousAt (fun y : unitInterval × sphere (0 : R3) 1 =>
          (⟨(y.2 : R3) 0, (y.2 : R3) 1⟩ : ℂ)) z :=
        (hc.comp (continuous_subtype_val.comp continuous_snd)).continuousAt
      refine (hc2.div (Complex.continuous_ofReal.continuousAt.comp hc2.norm) ?_).congr ?_
      · simpa using h
      · filter_upwards [hc2.eventually_ne h] with y hy
        exact (coe_capAngle hy).symm
  have hne' : ∀ (s : unitInterval) (q : sphere (0 : R3) 1), capMap (J s) (P s) q ≠ 0 := by
    intro s q
    rcases capWeight_eq_one_or q (norm_eq_of_mem_sphere q) with h | ⟨h, he⟩ | ⟨h, he⟩
    · simp [capMap, h, hne s]
    · simpa [capMap, he] using (hcap s q (capAngle q) _ (capWeight_mem q)).1 h
    · simpa [capMap, he] using (hcap s q (capAngle q) _ (capWeight_mem q)).2 h
  let H : C(unitInterval × sphere (0 : R3) 1, {x : R3 // x ≠ 0}) :=
    ⟨fun z => ⟨capMap (J z.1) (P z.1) z.2, hne' z.1 z.2⟩, hH.subtype_mk _⟩
  exact ⟨H.comp ⟨fun q => (0, q), by fun_prop⟩, H.comp ⟨fun q => (1, q), by fun_prop⟩,
    fun _ => rfl, fun _ => rfl, ⟨⟨H, fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- The map `(w, h) ↦ (sin (π h) w, -cos (π h))` of the cylinder onto the sphere, which sends
the two ends to the poles. -/
def latitudeMap (z : Circle × unitInterval) : R3 :=
  !₂[Real.sin (Real.pi * z.2) * (z.1 : ℂ).re, Real.sin (Real.pi * z.2) * (z.1 : ℂ).im,
    -Real.cos (Real.pi * z.2)]

/-- The map `q ↦ (0, 0, q 2)` on the caps. -/
def axisMap (q : R3) : R3 := !₂[0, 0, q 2]

/-- The map on the caps is continuous. -/
theorem continuous_axisMap : Continuous axisMap :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)

/-- The capped latitude map makes an angle of at most a right angle with the position vector, so
the segment between them gives a homotopy to the inclusion of the sphere. -/
theorem homotopic_capMap_latitude (f : C(sphere (0 : R3) 1, {x : R3 // x ≠ 0}))
    (hf : ∀ q, (f q : R3) = capMap latitudeMap axisMap q) :
    f.Homotopic ⟨fun q => ⟨q, ne_zero_of_mem_unit_sphere q⟩, by fun_prop⟩ := by
  have hin : ∀ q : sphere (0 : R3) 1, 0 ≤ inner ℝ (f q : R3) (q : R3) := by
    intro q
    rw [hf q, capMap, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    obtain ⟨hw0, hw1⟩ := capWeight_mem (q : R3)
    have hs : 0 ≤ Real.sin (Real.pi * (capHeight (q : R3) : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by have := (capHeight (q : R3)).2.1; positivity)
        (mul_le_of_le_one_right Real.pi_nonneg (capHeight (q : R3)).2.2)
    have hr : 0 ≤ (q : R3) 0 * (capAngle (q : R3) : ℂ).re +
        (q : R3) 1 * (capAngle (q : R3) : ℂ).im := by
      by_cases h : (⟨(q : R3) 0, (q : R3) 1⟩ : ℂ) = 0
      · have h0 := congrArg Complex.re h
        simp only [Complex.zero_re] at h0
        have h1 := congrArg Complex.im h
        simp only [Complex.zero_im] at h1
        simp [h0, h1]
      · rw [coe_capAngle h, Complex.div_ofReal_re, Complex.div_ofReal_im, ← mul_div_assoc,
          ← mul_div_assoc, ← add_div]
        exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (norm_nonneg _)
    have hc : 0 ≤ -Real.cos (Real.pi * (capHeight (q : R3) : ℝ)) * (q : R3) 2 := by
      rcases le_total 0 ((q : R3) 2) with h | h
      · refine mul_nonneg (neg_nonneg.2 (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_)) h
        · have : (1 : ℝ) / 2 ≤ capHeight (q : R3) := by
            rw [capHeight, coe_projIcc]
            exact le_max_of_le_right (le_min (by norm_num) (by linarith))
          nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos, (capHeight (q : R3)).2.2]
      · refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (Real.cos_nonneg_of_mem_Icc
          ⟨?_, ?_⟩)) h
        · nlinarith [Real.pi_pos, (capHeight (q : R3)).2.1]
        · have : (capHeight (q : R3) : ℝ) ≤ 1 / 2 := by
            rw [capHeight, coe_projIcc]
            exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
          nlinarith [Real.pi_pos]
    have hJ : inner ℝ (latitudeMap (capAngle (q : R3), capHeight (q : R3))) (q : R3) =
        Real.sin (Real.pi * (capHeight (q : R3) : ℝ)) * ((q : R3) 0 * (capAngle (q : R3) : ℂ).re +
          (q : R3) 1 * (capAngle (q : R3) : ℂ).im) +
          -Real.cos (Real.pi * (capHeight (q : R3) : ℝ)) * (q : R3) 2 := by
      simp [latitudeMap, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    have hP : inner ℝ (axisMap (q : R3)) (q : R3) = (q : R3) 2 * (q : R3) 2 := by
      simp [axisMap, PiLp.inner_apply, Fin.sum_univ_three]
    rw [hJ, hP]
    exact add_nonneg (mul_nonneg hw0 (add_nonneg (mul_nonneg hs hr) hc))
      (mul_nonneg (sub_nonneg.2 hw1) (mul_self_nonneg _))
  have hne : ∀ (s : unitInterval) (q : sphere (0 : R3) 1),
      (1 - (s : ℝ)) • (f q : R3) + (s : ℝ) • (q : R3) ≠ 0 := by
    intro s q h0
    rcases s.2.1.eq_or_lt with h | h
    · rw [← h] at h0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
      exact (f q).2 h0
    · have h1 := congrArg (fun v => inner ℝ v (q : R3)) h0
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow, mul_one] at h1
      nlinarith [hin q, s.2.2]
  exact ⟨{ toFun := fun z =>
             ⟨(1 - (z.1 : ℝ)) • (f z.2 : R3) + (z.1 : ℝ) • (z.2 : R3), hne z.1 z.2⟩
           continuous_toFun := Continuous.subtype_mk (by fun_prop) _
           map_zero_left := fun q => Subtype.ext (by simp)
           map_one_left := fun q => Subtype.ext (by simp) }⟩

end SmoothEulerStructure
