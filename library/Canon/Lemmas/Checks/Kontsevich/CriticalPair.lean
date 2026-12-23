/-
A new pair of critical points multiplies the Kontsevich integral of a knot by that of the hump.
-/
import Canon.Lemmas.ChordDiagram.OrderCount
import Canon.Lemmas.Kontsevich.FramedKnotInvariant
import Canon.Lemmas.Kontsevich.FramedReduced
import Canon.Lemmas.Kontsevich.KnotInvariant
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo

/-!
# Critical points and the Kontsevich integral of a knot

The Kontsevich integral of a Morse knot changes in an isotopy that adds critical points of the
height: each pair gives a factor `Z(H)`, where `H` is the hump.  So the integral and the isotopy
class together know the number of critical points.

## Main results

* `Checks.Kontsevich.integral_eq_pow_mul`: formula (8.2.2.1) for `j` new pairs of critical points.
* `Checks.Kontsevich.integral_eq_iff_numCritical_eq`: isotopic Morse knots have the same Kontsevich
  integral exactly when the height has the same number of critical points on both.
* `Checks.Kontsevich.framedIntegral_eq_iff`, `Checks.Kontsevich.finalFramedIntegral_eq_iff`: the
  framed integral knows besides the framing, and the final framed integral only the framing.
-/

noncomputable section

open scoped Manifold

namespace Checks.Kontsevich

open _root_.Kontsevich ChordDiagram

variable {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **New critical points.** A Morse knot that is isotopic to `K` and has `j` more pairs of
critical points of the height has the Kontsevich integral `Z(H) ^ j * Z(K)`. -/
theorem integral_eq_pow_mul (hK : K.IsMorse) (hK' : K'.IsMorse) (h : K.IsotopicB K') (j : ℕ)
    (hj : numCritical K' 0 = numCritical K 0 + 2 * j) :
    integral K' = integral hump ^ j * integral K := by
  have hu : IsUnit (integral hump) := isUnit_integral hump
  have hc : numCritical K' 0 / 2 = numCritical K 0 / 2 + j := by omega
  have e := finalIntegral_eq_of_isotopicB h
  rw [Invariance.finalIntegral_knot hK, Invariance.finalIntegral_knot hK', hc] at e
  have e' := congrArg (· * integral hump ^ (numCritical K 0 / 2 + j)) e
  simp only [mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow, mul_one] at e'
  rw [← e', pow_add, ← mul_assoc (Ring.inverse _ ^ _), ← mul_pow, Ring.inverse_mul_cancel _ hu,
    one_pow, one_mul, mul_comm]

/-- **The number of critical points is determined.** Isotopic Morse knots have the same Kontsevich
integral exactly when the height has the same number of critical points on both. -/
theorem integral_eq_iff_numCritical_eq (hK : K.IsMorse) (hK' : K'.IsMorse) (h : K.IsotopicB K') :
    integral K = integral K' ↔ numCritical K 0 = numCritical K' 0 := by
  constructor
  · intro he
    have e := congrArg (fun x : Completed ℂ 1 => (x 2 : ReducedSpace ℂ 1))
      (finalIntegral_eq_of_isotopicB h)
    simp only [finalIntegral_knot_apply_two _ hK, finalIntegral_knot_apply_two _ hK', he,
      integral_hump_apply_two, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, sub_right_inj] at e
    have e' := smul_left_injective ℂ (ReducedSpace.of_cross_ne_zero ℂ _) e
    have e'' : ((numCritical K 0 / 2 : ℕ) : ℂ) = (numCritical K' 0 / 2 : ℕ) :=
      mul_right_cancel₀ (by norm_num) e'
    have := Nat.cast_injective e''
    have h1 := Invariance.even_numCritical hK
    have h2 := Invariance.even_numCritical hK'
    rw [Nat.even_iff] at h1 h2
    omega
  · intro he
    simpa using (integral_eq_pow_mul hK hK' h 0 (by simp [he])).symm

/-- The term of degree one of a series `w / 2 • Θ` determines the framing number `w`. -/
theorem framing_eq {w w' : Fin 1 → ℤ}
    (h : ((w 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) =
      ((w' 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk (k := 1) ![[0, 0]] (by decide))) : w = w' := by
  have h1 := congrArg (Space.orderCount ℂ 1 1) h
  simp only [map_smul, Space.orderCount_of, OnCircles.order_theta, if_pos, smul_eq_mul,
    mul_one] at h1
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact_mod_cast (by linear_combination 2 * h1 : (w 0 : ℂ) = (w' 0 : ℂ))

/-- **What the framed integral knows.** Isotopic Morse knots with framing numbers have the same
framed Kontsevich integral exactly when they have the same framing number and the same number of
critical points of the height. -/
theorem framedIntegral_eq_iff (hK : K.IsMorse) (hK' : K'.IsMorse) (h : K.IsotopicB K')
    (w w' : Fin 1 → ℤ) :
    framedIntegral K w = framedIntegral K' w' ↔
      w = w' ∧ numCritical K 0 = numCritical K' 0 := by
  constructor
  · intro e
    refine ⟨framing_eq ?_, (integral_eq_iff_numCritical_eq hK hK' h).1 ?_⟩
    · rw [← framedIntegral_apply_one K, ← framedIntegral_apply_one K', e]
    · rw [← toReduced_framedIntegral K w, ← toReduced_framedIntegral K' w', e]
  · rintro ⟨rfl, e⟩
    rw [framedIntegral_eq_mul, framedIntegral_eq_mul,
      (integral_eq_iff_numCritical_eq hK hK' h).2 e]

/-- **What the final framed integral knows.** Isotopic Morse knots with framing numbers have the
same final framed Kontsevich integral exactly when they have the same framing number. -/
theorem finalFramedIntegral_eq_iff (hK : K.IsMorse) (hK' : K'.IsMorse) (h : K.IsotopicB K')
    (w w' : Fin 1 → ℤ) : finalFramedIntegral K w = finalFramedIntegral K' w' ↔ w = w' := by
  refine ⟨fun e => framing_eq ?_, ?_⟩
  · rw [← finalFramedIntegral_apply_one K, ← finalFramedIntegral_apply_one K', e]
  · rintro rfl
    exact finalFramedIntegral_eq_of_isotopic hK hK' h w

end Checks.Kontsevich

end
