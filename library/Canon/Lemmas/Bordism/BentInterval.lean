/-
Diffeomorphisms of the interval of class `C¹` that are not twice differentiable at a given point.
-/
import Canon.Lemmas.Analysis.MulSqrt
import Canon.Lemmas.Bordism.Interval

/-!
# Bent diffeomorphisms of the interval

For `0 ≤ a`, the function `s ↦ (s + (s - a) √(s - a)) / (1 + (1 - a) √(1 - a))` is an increasing
`C¹` diffeomorphism of the line which fixes `0` and `1`.  For `a < 1` it is not twice differentiable
at `a`, and not even so from the right: for `a = 0` it is a `C¹` diffeomorphism of the interval
`[0, 1]` that is not smooth at the end point `0`.

## Main definitions

* `BordismB.bentInterval`: this diffeomorphism of the interval.
-/

open scoped ContDiff Topology Manifold
open Set Filter Manifold

noncomputable section

namespace BordismB

/-- The factor by which `s + (s - a) √(s - a)` has to be multiplied to be `1` at `1`. -/
def bendFactor (a : ℝ) : ℝ := (1 + (1 - a) * √(1 - a))⁻¹

theorem bendFactor_pos (a : ℝ) : 0 < bendFactor a := by
  refine inv_pos.2 ?_
  rcases le_total a 1 with h | h
  · have := mul_nonneg (sub_nonneg.2 h) (Real.sqrt_nonneg (1 - a))
    linarith
  · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)]
    norm_num

/-- The increasing function `s ↦ (s + (s - a) √(s - a)) / (1 + (1 - a) √(1 - a))`. -/
def bendFun (a s : ℝ) : ℝ := bendFactor a * (s + (s - a) * √(s - a))

theorem bendFun_zero {a : ℝ} (ha : 0 ≤ a) : bendFun a 0 = 0 := by
  rw [bendFun, Real.sqrt_eq_zero_of_nonpos (by linarith)]
  ring

theorem bendFun_one (a : ℝ) : bendFun a 1 = 1 :=
  inv_mul_cancel₀ (inv_pos.1 (bendFactor_pos a)).ne'

theorem hasDerivAt_bendFun (a s : ℝ) :
    HasDerivAt (bendFun a) (bendFactor a * (1 + 3 / 2 * √(s - a))) s :=
  ((hasDerivAt_id s).add ((Real.hasDerivAt_mul_sqrt (s - a)).comp_sub_const s a)).const_mul _

theorem contDiff_one_bendFun (a : ℝ) : ContDiff ℝ 1 (bendFun a) :=
  contDiff_const.mul (contDiff_id.add
    (Real.contDiff_one_mul_sqrt.comp (contDiff_id.sub contDiff_const)))

theorem bendDeriv_pos (a s : ℝ) : 0 < bendFactor a * (1 + 3 / 2 * √(s - a)) :=
  mul_pos (bendFactor_pos a) (by positivity)

theorem strictMono_bendFun (a : ℝ) : StrictMono (bendFun a) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_bendFun a) (bendDeriv_pos a)

theorem surjective_bendFun (a : ℝ) : Function.Surjective (bendFun a) := by
  have h : ∀ s, 0 ≤ (s - a) * √(s - a) := fun s => by
    rcases le_total a s with h | h
    · exact mul_nonneg (sub_nonneg.2 h) (Real.sqrt_nonneg _)
    · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h), mul_zero]
  refine (contDiff_one_bendFun a).continuous.surjective ?_ ?_
  · refine Tendsto.const_mul_atTop (bendFactor_pos a) (tendsto_atTop_mono (fun s => ?_) tendsto_id)
    exact le_add_of_nonneg_right (h s)
  · refine Tendsto.const_mul_atBot (bendFactor_pos a) (tendsto_id.congr' ?_)
    filter_upwards [eventually_le_atBot a] with s hs
    rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 hs), mul_zero, add_zero, id]

/-- The function as a homeomorphism of the line. -/
def bendLine (a : ℝ) : ℝ ≃ₜ ℝ :=
  ((strictMono_bendFun a).orderIsoOfSurjective _ (surjective_bendFun a)).toHomeomorph

theorem contDiff_one_bendLine_symm (a : ℝ) : ContDiff ℝ 1 ((bendLine a).symm : ℝ → ℝ) :=
  (bendLine a).contDiff_symm_deriv (f' := fun s => bendFactor a * (1 + 3 / 2 * √(s - a)))
    (fun s => (bendDeriv_pos a s).ne') (hasDerivAt_bendFun a) (contDiff_one_bendFun a)

theorem bendLine_mem_Icc {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bendLine a t ∈ Icc (0 : ℝ) 1 :=
  ⟨(bendFun_zero ha).symm.le.trans ((strictMono_bendFun a).monotone ht.1),
    ((strictMono_bendFun a).monotone ht.2).trans (bendFun_one a).le⟩

theorem bendLine_symm_mem_Icc {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (bendLine a).symm t ∈ Icc (0 : ℝ) 1 := by
  have h : bendFun a ((bendLine a).symm t) = t := (bendLine a).apply_symm_apply t
  constructor
  · rw [← (strictMono_bendFun a).le_iff_le, h, bendFun_zero ha]
    exact ht.1
  · rw [← (strictMono_bendFun a).le_iff_le, h, bendFun_one]
    exact ht.2

/-- The function as a `C¹` diffeomorphism of the interval. -/
def bentInterval {a : ℝ} (ha : 0 ≤ a) : Icc (0 : ℝ) 1 ≃ₘ^1⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 where
  toFun z := ⟨bendLine a z, bendLine_mem_Icc ha z.2⟩
  invFun z := ⟨(bendLine a).symm z, bendLine_symm_mem_Icc ha z.2⟩
  left_inv z := Subtype.ext ((bendLine a).symm_apply_apply _)
  right_inv z := Subtype.ext ((bendLine a).apply_symm_apply _)
  contMDiff_toFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨((bendLine a).continuous.comp continuous_subtype_val).subtype_mk _,
      (contDiff_one_bendFun a).contMDiff.comp (contMDiff_subtypeVal_Icc (n := 1))⟩
  contMDiff_invFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨((bendLine a).symm.continuous.comp continuous_subtype_val).subtype_mk _,
      (contDiff_one_bendLine_symm a).contMDiff.comp (contMDiff_subtypeVal_Icc (n := 1))⟩

theorem coe_bentInterval {a : ℝ} (ha : 0 ≤ a) (z : Icc (0 : ℝ) 1) :
    (bentInterval ha z : ℝ) = bendFun a z := rfl

end BordismB
