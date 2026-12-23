import Canon.Lemmas.Skein.Stated.AnnulusPunctures
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The full twist of an annulus

The full twist of the annulus `S¹ × [0,1]` turns the circle `S¹ × {s}` by the angle `2πs`; it is
the identity on both boundary circles.  The two circles can be turned back freely, so the twist is
homotopic to the identity (`homotopic_twist`).  It cannot be undone while a point of each boundary
circle stays in an open half of the annulus (`not_forall_re_pos`): along a radius the angle of the
image changes by `0` before and by `2π` after the homotopy, whereas its two ends can only move by
less than a quarter of a turn each.
-/

noncomputable section

open unitInterval

namespace ComplementaryLemmas.AnnulusTwist

open AnnulusPunctures (Ann)

/-- The full twist of the annulus: the point at the height `s` is turned by the angle `2πs`. -/
def twist : C(Ann, Ann) where
  toFun p := (p.1 * Circle.exp (2 * Real.pi * p.2), p.2)

/-- The full twist is the identity on the inner circle. -/
theorem twist_zero (z : Circle) : twist (z, 0) = (z, 0) := by
  simp [twist]

/-- The full twist is the identity on the outer circle. -/
theorem twist_one (z : Circle) : twist (z, 1) = (z, 1) := by
  simp [twist]

/-- Turning the circle at the height `s` by the angle `2πts`, for `t` from `0` to `1`, is a
homotopy from the identity of the annulus to the full twist. -/
def twistHomotopy : (ContinuousMap.id Ann).Homotopy twist where
  toFun p := (p.2.1 * Circle.exp (2 * Real.pi * p.1 * p.2.2), p.2.2)
  map_zero_left p := by simp
  map_one_left p := by simp [twist]

/-- The full twist of the annulus is homotopic to the identity. -/
theorem homotopic_twist : (ContinuousMap.id Ann).Homotopic twist :=
  ⟨twistHomotopy⟩

/-- An angle that varies continuously, starts at `0` and always has positive cosine stays smaller
than a quarter of a turn. -/
theorem abs_lt_pi_div_two {a : I → ℝ} (ha : Continuous a) (h0 : a 0 = 0)
    (hcos : ∀ t, 0 < Real.cos (a t)) (t : I) : |a t| < Real.pi / 2 := by
  by_contra hcon
  obtain ⟨u, hu⟩ : ∃ u, |a u| = Real.pi / 2 :=
    mem_range_of_exists_le_of_exists_ge ha.abs
      ⟨0, by rw [h0, abs_zero]; positivity⟩ ⟨t, not_lt.1 hcon⟩
  have := hcos u
  rw [← Real.cos_abs, hu, Real.cos_pi_div_two] at this
  exact lt_irrefl 0 this

/-- The full twist of the annulus cannot be undone by a homotopy during which the point `1` of
each boundary circle stays in the half of the annulus where the real part is positive. -/
theorem not_forall_re_pos (H : C(I × Ann, Ann)) (h0 : ∀ p, H (0, p) = p)
    (h1 : ∀ p, H (1, p) = twist p) :
    ¬ ∀ t, 0 < ((H (t, (1, 0))).1 : ℂ).re ∧ 0 < ((H (t, (1, 1))).1 : ℂ).re := by
  intro hpos
  -- the angle of the image of the radius over `1`
  let G : C(I × I, Circle) := ⟨fun p => (H (p.1, (1, p.2))).1, by fun_prop⟩
  have hG0 (s : I) : G (0, s) = Circle.exp (ContinuousMap.const I (0 : ℝ) s) := by
    simp [G, h0]
  let Γ := Circle.isCoveringMap_exp.liftHomotopy G (ContinuousMap.const I 0) hG0
  have hΓ (p : I × I) : Circle.exp (Γ p) = G p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G _ hG0) p
  have hΓ0 (s : I) : Γ (0, s) = 0 :=
    Circle.isCoveringMap_exp.liftHomotopy_zero G _ hG0 s
  have hcos (p : I × I) : Real.cos (Γ p) = (G p : ℂ).re := by
    rw [← hΓ p, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  -- its two ends stay small
  have hin : |Γ (1, 0)| < Real.pi / 2 :=
    abs_lt_pi_div_two (a := fun t => Γ (t, 0)) (by fun_prop) (hΓ0 0)
      (fun t => by rw [hcos]; exact (hpos t).1) 1
  have hout : |Γ (1, 1)| < Real.pi / 2 :=
    abs_lt_pi_div_two (a := fun t => Γ (t, 1)) (by fun_prop) (hΓ0 1)
      (fun t => by rw [hcos]; exact (hpos t).2) 1
  -- after the twist it changes by a full turn
  have hG1 (s : I) : G (1, s) = Circle.exp (2 * Real.pi * s) := by
    simp [G, h1, twist]
  have hturn : (fun s : I => Γ (1, s)) = fun s : I => 2 * Real.pi * s + Γ (1, 0) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (by simp)
    funext s
    simp only [Function.comp_apply, Circle.exp_add, hΓ, hG1]
    simp
  have hend : Γ (1, 1) = 2 * Real.pi + Γ (1, 0) := by
    simpa using congrFun hturn 1
  linarith [(abs_lt.1 hin).1, (abs_lt.1 hout).2, Real.pi_pos]

end ComplementaryLemmas.AnnulusTwist
