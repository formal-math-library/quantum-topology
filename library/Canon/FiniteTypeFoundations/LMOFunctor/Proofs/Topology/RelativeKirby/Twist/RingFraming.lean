/-
The framings of the horizontal circle with one turn.
-/
import Canon.Other.Proofs.Lemmas.Knot.CirclePlusFraming
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy

/-!
# The framings of the circle with one turn

A framing of the horizontal circle whose push-off links it `ε = ±1` times is homotopic to the one
that makes `ε` turns from the inner normal upwards.

## Main results

* `FiniteTypeFoundations.RelativeKirby.areFramingsHomotopic_turningField`
-/

open Set Real
open Canon Canon.CircleFraming
open Canon.HopfPair (horizontalCircle)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- The field along the horizontal circle that makes `ε` turns from the inner normal upwards,
turned back by the angle `π u`. -/
def turningField (ε : ℤ) (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(cos (ε * (2 * π * t) - π * u) * cos (2 * π * t)),
    -(cos (ε * (2 * π * t) - π * u) * sin (2 * π * t)), sin (ε * (2 * π * t) - π * u)]

/-- It is a framing of the circle. -/
theorem isFraming_turningField (ε : ℤ) (u : ℝ) :
    IsFraming horizontalCircle (turningField ε u) where
  smooth := contDiff_euclidean.2 fun j => by fin_cases j <;> simp [turningField] <;> fun_prop
  periodic t := by
    have e : (ε : ℝ) * (2 * π * (t + 1)) - π * u =
        ε * (2 * π * t) - π * u + ε * (2 * π) := by ring
    simp only [turningField, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    simp [mul_add, cos_add_two_pi, sin_add_two_pi]
  ne_smul_deriv t c h := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [turningField, HopfPair.deriv_horizontalCircle] at h0 h1 h2
    have e := sin_sq_add_cos_sq (2 * π * t)
    have hc : cos (ε * (2 * π * t) - π * u) = 0 := by
      linear_combination cos (2 * π * t) * h0 - sin (2 * π * t) * h1 -
        cos (ε * (2 * π * t) - π * u) * e
    have := sin_sq_add_cos_sq (ε * (2 * π * t) - π * u)
    rw [h2, hc] at this
    simp at this

/-- With half a turn it is the field whose linking number is known. -/
theorem turningField_one (t : ℝ) :
    turningField 1 1 t = untwistedField t ∧ turningField (-1) 1 t = twistField t := by
  refine ⟨?_, ?_⟩
  · rw [turningField, show ((1 : ℤ) : ℝ) * (2 * π * t) - π * 1 = 2 * π * t - π by push_cast; ring]
    ext j
    fin_cases j <;> simp [untwistedField, Link.zReflection, twistField, sq, mul_comm]
  · rw [turningField,
      show ((-1 : ℤ) : ℝ) * (2 * π * t) - π * 1 = -(2 * π * t + π) by push_cast; ring]
    ext j
    fin_cases j <;> simp [twistField, sq, mul_comm, cos_add, sin_add]

/-- A framing of the circle with the linking number of another one is homotopic to it. -/
theorem areFramingsHomotopic_of_linking {L : Link} (hc : ∀ j, L.curve j = horizontalCircle)
    {w : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ j, IsFraming (L.curve j) (w j)) (i : Fin L.numComponents) {n : ℤ}
    (hn : (⟨L, w, hw⟩ : SpatialFramedLink).framingNumber i = n)
    {v : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : IsFraming horizontalCircle v)
    (hl : HasPushOffLinking horizontalCircle v n) :
    AreFramingsHomotopic horizontalCircle v (w i) := by
  have hv' : ∀ j, IsFraming (L.curve j) v := fun j => (hc j).symm ▸ hv
  have hn' : (⟨L, fun _ => v, hv'⟩ : SpatialFramedLink).framingNumber i = n :=
    (⟨L, fun _ => v, hv'⟩ : SpatialFramedLink).framingNumber_eq_of_hasPushOffLinking i
      (show HasPushOffLinking (L.curve i) v n from (hc i).symm ▸ hl)
  have h := SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq hv' hw i
    (hn'.trans hn.symm)
  rw [hc i] at h
  exact h

/-- **The framing with linking number `±1`.** -/
theorem areFramingsHomotopic_turningField {v : ℝ → EuclideanSpace ℝ (Fin 3)} {ε : ℤ}
    (hv : IsFraming horizontalCircle v) (hl : HasPushOffLinking horizontalCircle v ε)
    (hε : ε = 1 ∨ ε = -1) : AreFramingsHomotopic horizontalCircle v (turningField ε 0) := by
  obtain ⟨w, hw, h1⟩ : ∃ w, w = turningField ε 1 ∧ AreFramingsHomotopic horizontalCircle v w := by
    rcases hε with rfl | rfl
    · exact ⟨untwistedField, funext fun t => (turningField_one t).1.symm,
        areFramingsHomotopic_of_linking curve_unlink_one plusUnknot.isFraming (0 : Fin 1)
          (framingNumber_plusUnknot _) hv hl⟩
    · exact ⟨twistField, funext fun t => (turningField_one t).2.symm,
        areFramingsHomotopic_of_linking curve_unlink_one twistedUnknot.isFraming (0 : Fin 1)
          (framingNumber_twistedUnknot _) hv hl⟩
  subst hw
  refine h1.trans ⟨fun u => turningField ε (1 - u), ?_, fun u => isFraming_turningField ε _,
    by simp, by simp⟩
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [Function.uncurry, turningField] <;> fun_prop

end FiniteTypeFoundations.RelativeKirby

end
