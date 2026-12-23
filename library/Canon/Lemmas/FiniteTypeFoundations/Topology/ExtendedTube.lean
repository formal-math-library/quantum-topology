/-
The tubes of the standard surface extended a little onto the square.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig

/-!
# Extended tubes

The tube of a handle of the standard surface with the two rings of the square around its feet is
an annulus, parametrised by a parameter in `[-1, 2]` and the angle.

## Main definitions

* `FiniteTypeFoundations.extendedTube`: the extended tubes.
-/

open Set Topology
open scoped unitInterval Real

noncomputable section

namespace FiniteTypeFoundations

variable {n : ℕ}

/-- The distance factor from the core at the parameter `u` of an extended tube. -/
def ringRadius (u : ℝ) : ℝ :=
  1 + |u - projIcc (0 : ℝ) 1 zero_le_one u|

/-- The point of the extended tube of handle `i` with parameter `u` and angle `ζ`. -/
def ringPoint (i : Fin n) (u : ℝ) (ζ : Circle) : Space :=
  let p : ℝ := projIcc (0 : ℝ) 1 zero_le_one u
  handlePoint i ((1 / 4 + ringRadius u * (ζ : ℂ).im / 12) * Real.cos (π * p))
    (-(ringRadius u * (ζ : ℂ).re / 12))
    ((1 / 4 + ringRadius u * (ζ : ℂ).im / 12) * Real.sin (π * p))

theorem ringRadius_le {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 2) : ringRadius u ≤ 2 := by
  rw [ringRadius, coe_projIcc]
  rcases le_total u 0 with h | h
  · rw [max_eq_left (min_le_right _ _ |>.trans h)]
    rw [sub_zero, abs_of_nonpos h]
    linarith [hu.1]
  · rcases le_total u 1 with h1 | h1
    · simp [h, h1]
    · rw [min_eq_left h1, max_eq_right zero_le_one, abs_of_nonneg (sub_nonneg.2 h1)]
      linarith [hu.2]

theorem one_le_ringRadius (u : ℝ) : 1 ≤ ringRadius u :=
  le_add_of_nonneg_right (abs_nonneg _)

/-- The coefficient of the first axis is between `1/12` and `5/12`. -/
theorem ring_bounds {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 2) (ζ : Circle) :
    1 / 12 ≤ 1 / 4 + ringRadius u * (ζ : ℂ).im / 12 ∧
      1 / 4 + ringRadius u * (ζ : ℂ).im / 12 ≤ 5 / 12 ∧ |ringRadius u * (ζ : ℂ).re / 12| ≤ 1 / 6 := by
  have hr := ringRadius_le hu
  have hr1 := one_le_ringRadius u
  have hi := abs_le.1 ((Complex.abs_im_le_norm (ζ : ℂ)).trans_eq (Circle.norm_coe ζ))
  have hre := abs_le.1 ((Complex.abs_re_le_norm (ζ : ℂ)).trans_eq (Circle.norm_coe ζ))
  refine ⟨by nlinarith, by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

theorem ringPoint_mem (i : Fin n) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 2) (ζ : Circle) :
    ringPoint i u ζ ∈ standardSurface n := by
  by_cases h : u ∈ Icc (0 : ℝ) 1
  · have hp : ringPoint i u ζ = tubePoint i u ζ := by
      simp [ringPoint, ringRadius, tubePoint, projIcc_of_mem zero_le_one h]
    rw [hp]
    exact tubePoint_mem i ⟨u, h⟩ ζ
  obtain ⟨hR, hR', hy⟩ := ring_bounds hu ζ
  set R := 1 / 4 + ringRadius u * (ζ : ℂ).im / 12
  set p : ℝ := (projIcc (0 : ℝ) 1 zero_le_one u : I).1 with hpdef
  have hp : p = 0 ∨ p = 1 := by
    rw [hpdef, coe_projIcc]
    rcases not_and_or.1 h with h | h
    · left; simp [(not_le.1 h).le]
    · right; simp [(not_le.1 h).le]
  have hs : Real.sin (π * p) = 0 := by rcases hp with h | h <;> simp [h]
  have hc : |R * Real.cos (π * p)| = R := by
    rcases hp with h | h <;> simp [h, abs_of_nonneg (by linarith : 0 ≤ R)]
  have hX : |R * Real.cos (π * p)| ≤ 1 := by rw [hc]; linarith
  refine ⟨abs_handlePoint_zero_le i hX _ _, ?_, ?_, Or.inl ⟨?_, fun k => ?_⟩⟩
  · show |-(ringRadius u * (ζ : ℂ).re / 12)| ≤ 1
    rw [abs_neg]; linarith
  · show 0 ≤ R * Real.sin (π * p)
    rw [hs, mul_zero]
  · show R * Real.sin (π * p) = 0
    rw [hs, mul_zero]
  · rcases eq_or_ne k i with rfl | hne
    · rw [coreDistSq, ringPoint, handleCoord_handlePoint, sub_self, add_zero]
      show _ ≤ (√((R * Real.cos (π * p)) ^ 2 + (R * Real.sin (π * p)) ^ 2) - 1 / 4) ^ 2 +
        (-(ringRadius u * (ζ : ℂ).re / 12)) ^ 2
      rw [hs, mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, hc]
      have e : (R - 1 / 4) ^ 2 + (-(ringRadius u * (ζ : ℂ).re / 12)) ^ 2 =
          ringRadius u ^ 2 / 144 * ((ζ : ℂ).re * (ζ : ℂ).re + (ζ : ℂ).im * (ζ : ℂ).im) := by
        simp only [R]; ring
      rw [e, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      nlinarith [one_le_ringRadius u]
    · refine (lt_coreDistSq_of_ne hne ?_).le
      rw [ringPoint, handleCoord_handlePoint, sub_self, add_zero, hc]
      linarith

/-- The extended tubes of all the handles. -/
def extendedTube (n : ℕ) : C(Fin n × Icc (-1 : ℝ) 2 × Circle, standardSurface n) where
  toFun p := ⟨ringPoint p.1 p.2.1 p.2.2, ringPoint_mem _ p.2.1.2 _⟩
  continuous_toFun := Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i => by
    have hr : Continuous fun p : Icc (-1 : ℝ) 2 × Circle => ringRadius p.1 := by
      unfold ringRadius
      exact continuous_const.add (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp (continuous_projIcc.comp
          (continuous_subtype_val.comp continuous_fst)))).abs)
    have hp : Continuous fun p : Icc (-1 : ℝ) 2 × Circle =>
        ((projIcc (0 : ℝ) 1 zero_le_one p.1 : I) : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp
        (continuous_subtype_val.comp continuous_fst))
    show Continuous fun p : Icc (-1 : ℝ) 2 × Circle => ringPoint i p.1 p.2
    simp only [ringPoint, handlePoint]
    fun_prop) _

/-- Between the feet an extended tube is the tube. -/
theorem extendedTube_of_mem (i : Fin n) (u : Icc (-1 : ℝ) 2) (hu : (u : ℝ) ∈ Icc (0 : ℝ) 1)
    (ζ : Circle) : extendedTube n (i, u, ζ) = handleTube n (i, ⟨u, hu⟩, ζ) :=
  Subtype.ext (by
    show ringPoint i u ζ = tubePoint i u ζ
    simp [ringPoint, ringRadius, tubePoint, projIcc_of_mem zero_le_one hu])

/-- Beyond the feet an extended tube runs over the square around them. -/
theorem extendedTube_end (i : Fin n) (l : Bool) (u : Icc (-1 : ℝ) 2) (s : I)
    (hu : (u : ℝ) = if l then 1 + (s : ℝ) else -(s : ℝ)) (ζ : Circle) :
    extendedTube n (i, u, ζ) ∈ flatPart n ∧ ∀ top,
      faceUnder top (extendedTube n (i, u, ζ)) =
        footFacePoint top i l ((1 + (s : ℝ)) • (ζ : ℂ)) := by
  have hp : ((projIcc (0 : ℝ) 1 zero_le_one u : I) : ℝ) = if l then 1 else 0 := by
    rw [hu, coe_projIcc]
    cases l <;> simp [s.2.1]
  have hr : ringRadius u = 1 + (s : ℝ) := by
    rw [ringRadius, hp, hu]
    cases l <;> simp [abs_of_nonneg s.2.1]
  refine ⟨?_, fun top => ?_⟩
  · show (1 / 4 + ringRadius u * (ζ : ℂ).im / 12) *
      Real.sin (π * (projIcc (0 : ℝ) 1 zero_le_one u : I)) = 0
    rw [hp]; cases l <;> simp
  · show facePoint top (ringPoint i u ζ 0) (ringPoint i u ζ 1) = facePoint top _ _
    simp only [ringPoint, hp, hr]
    congr 1
    · cases l <;> simp [handlePoint]
    · simp [handlePoint]

/-- An extended tube has height zero exactly off the open handle. -/
theorem extendedTube_mem_flatPart_iff (i : Fin n) (u : Icc (-1 : ℝ) 2) (ζ : Circle) :
    extendedTube n (i, u, ζ) ∈ flatPart n ↔ (u : ℝ) ∉ Ioo (0 : ℝ) 1 := by
  by_cases hu : (u : ℝ) ∈ Icc (0 : ℝ) 1
  · rw [extendedTube_of_mem i u hu, handleTube_mem_flatPart_iff]
    simp only [mem_Ioo, Subtype.ext_iff, Icc.coe_zero, Icc.coe_one, not_and_or, not_lt]
    constructor
    · rintro (h | h) <;> [left; right] <;> linarith
    · rintro (h | h) <;> [left; right] <;> linarith [hu.1, hu.2]
  · refine iff_of_true ?_ fun h => hu (Ioo_subset_Icc_self h)
    rcases not_and_or.1 hu with h | h
    · exact (extendedTube_end i false u ⟨-(u : ℝ), by linarith [not_le.1 h], by linarith [u.2.1]⟩
        (by simp) ζ).1
    · exact (extendedTube_end i true u ⟨(u : ℝ) - 1, by linarith [not_le.1 h], by linarith [u.2.2]⟩
        (by simp) ζ).1

theorem extendedTube_injective (n : ℕ) : Function.Injective (extendedTube n) := by
  rintro ⟨i, u, ζ⟩ ⟨k, v, η⟩ h
  have h' : ringPoint i u ζ = ringPoint k v η := congrArg Subtype.val h
  obtain ⟨hR, hR5, -⟩ := ring_bounds u.2 ζ
  obtain ⟨hS, hS5, -⟩ := ring_bounds v.2 η
  set p : ℝ := (projIcc (0 : ℝ) 1 zero_le_one (u : ℝ) : I).1 with hp
  set q : ℝ := (projIcc (0 : ℝ) 1 zero_le_one (v : ℝ) : I).1 with hq
  set R := 1 / 4 + ringRadius u * (ζ : ℂ).im / 12 with hRd
  set S := 1 / 4 + ringRadius v * (η : ℂ).im / 12 with hSd
  have h1 : ringRadius u * (ζ : ℂ).re = ringRadius v * (η : ℂ).re := by
    have := congrArg (fun x : Space => x 1) h'
    change -(ringRadius u * (ζ : ℂ).re / 12) = -(ringRadius v * (η : ℂ).re / 12) at this
    linarith
  have h2 : R * Real.sin (π * p) = S * Real.sin (π * q) := congrArg (fun x : Space => x 2) h'
  have h0 : R * Real.cos (π * p) + (((i : ℕ) : ℝ) - (k : ℕ)) = S * Real.cos (π * q) := by
    have := congrArg (handleCoord n k) h'
    simp only [ringPoint, handleCoord_handlePoint, sub_self, add_zero] at this
    exact this
  have hik : i = k := by
    by_contra hne
    have := one_le_abs_index_sub hne
    have hc := abs_le.1 (Real.abs_cos_le_one (π * p))
    have hc' := abs_le.1 (Real.abs_cos_le_one (π * q))
    rw [show (((i : ℕ) : ℝ) - (k : ℕ)) = S * Real.cos (π * q) - R * Real.cos (π * p) by linarith,
      le_abs] at this
    rcases this with t | t <;> nlinarith
  subst hik
  rw [sub_self, add_zero] at h0
  have hRS : R = S := by
    have : R ^ 2 = S ^ 2 := by
      calc R ^ 2 = (R * Real.cos (π * p)) ^ 2 + (R * Real.sin (π * p)) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
        _ = (S * Real.cos (π * q)) ^ 2 + (S * Real.sin (π * q)) ^ 2 := by rw [h0, h2]
        _ = S ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    exact (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 this
  have hpq : p = q := by
    rw [hRS] at h0
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le (projIcc (0 : ℝ) 1 zero_le_one (u : ℝ)).2.1,
        mul_le_of_le_one_right Real.pi_pos.le (projIcc (0 : ℝ) 1 zero_le_one (u : ℝ)).2.2⟩
      ⟨mul_nonneg Real.pi_pos.le (projIcc (0 : ℝ) 1 zero_le_one (v : ℝ)).2.1,
        mul_le_of_le_one_right Real.pi_pos.le (projIcc (0 : ℝ) 1 zero_le_one (v : ℝ)).2.2⟩
      (mul_left_cancel₀ (by linarith) h0))
  have hz : (ringRadius u : ℂ) * (ζ : ℂ) = (ringRadius v : ℂ) * (η : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    · exact h1
    · simp only [hRd, hSd] at hRS; linarith
  have hr : ringRadius u = ringRadius v := by
    have := congrArg (fun z : ℂ => ‖z‖) hz
    simpa [Circle.norm_coe, abs_of_nonneg (zero_le_one.trans (one_le_ringRadius _))] using this
  rw [hr] at hz
  obtain rfl : ζ = η := Circle.ext (mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (one_pos.trans_le (one_le_ringRadius v)).ne') hz)
  have ha : |(u : ℝ) - p| = |(v : ℝ) - p| := by
    simp only [ringRadius, ← hp, ← hq, ← hpq] at hr; linarith
  have huv : (u : ℝ) = v := by
    rcases abs_eq_abs.1 ha with e | e
    · linarith
    · rw [coe_projIcc] at hp hq
      rcases le_total (u : ℝ) 0 with a | a <;> rcases le_total (v : ℝ) 0 with b | b <;>
        rcases le_total (u : ℝ) 1 with c | c <;> rcases le_total (v : ℝ) 1 with d | d <;>
        simp [a, b, c, d] at hp hq <;> linarith
  exact Prod.ext rfl (Prod.ext (Subtype.ext huv) rfl)

end FiniteTypeFoundations

end
