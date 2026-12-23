/-
The total turning of a collection of decorated curves.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.TightTurning

/-!
# The total turning of a collection of decorated curves

A regular homotopy keeps the turning of a curve, reversal negates it and running round `m` times
multiplies it by `m`.  Unwinding a curve that runs `m` times round another one multiplies the rank of
its local system by `m`, and joining two local systems on one curve adds the ranks.  So equivalent
collections have the same total turning, each curve being counted with its rank and without sign.

## Main definitions

* `BorderedFloer.CurvePosition.turns`: how often a decorated curve turns, in either direction.

## Main results

* `BorderedFloer.CurvePosition.totalTurning_eq_of_isEquivalent`: the invariance.
* `BorderedFloer.CurvePosition.not_isEquivalent_of_isFreelyHomotopic`: a curve and a position of it
  without turns are not the same together with any other curves.
* `BorderedFloer.CurvePosition.rank_eq_of_isEquivalent`: one curve that turns has one rank.
* `BorderedFloer.CurvePosition.hasTurning_circle`: a circle turns once.
-/

noncomputable section

namespace BorderedFloer.CurvePosition

open RegularHomotopy

/-- How often a decorated curve turns, in either direction. -/
def turns (c : DecoratedCurve) : ℕ :=
  (exists_hasTurning c.isImmersed).choose.natAbs

/-- The number of turns is the absolute value of any turning. -/
theorem turns_eq {c : DecoratedCurve} {m : ℤ} (h : HasTurning c.curve m) : turns c = m.natAbs :=
  congrArg Int.natAbs (hasTurning_unique (exists_hasTurning c.isImmersed).choose_spec h)

/-- Regularly homotopic decorated curves turn equally often. -/
theorem turns_eq_of_isRegularlyHomotopic {c c' : DecoratedCurve}
    (h : IsRegularlyHomotopic c.curve c'.curve) : turns c = turns c' := by
  obtain ⟨m, hm⟩ := exists_hasTurning c.isImmersed
  rw [turns_eq hm, turns_eq (hasTurning_of_isRegularlyHomotopic h hm)]

/-- **The total turning.**  Equivalent collections of decorated curves turn equally often, each curve
being counted with the rank of its local system. -/
theorem totalTurning_eq_of_isEquivalent {S T : Multiset DecoratedCurve}
    (h : DecoratedCurve.IsEquivalent S T) :
    (S.map fun c => c.rank * turns c).sum = (T.map fun c => c.rank * turns c).sum := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel S T h =>
    obtain ⟨U, ⟨a, b, h, rfl, rfl⟩ | ⟨a, b, c, ⟨ha, hb, e, -⟩, rfl, rfl⟩⟩ := h
    · suffices key : a.rank * turns a = b.rank * turns b by simp [key]
      obtain ⟨m, hm⟩ := exists_hasTurning b.isImmersed
      rcases h with ⟨e, h⟩ | ⟨n, e, hn, h, -⟩
      · have hr : a.rank = b.rank := by simpa using e.finrank_eq
        rcases h with ⟨h, -⟩ | ⟨h, -⟩
        · rw [hr, turns_eq_of_isRegularlyHomotopic h]
        · obtain ⟨m', hm'⟩ := exists_hasTurning a.isImmersed
          rw [hr, turns_eq hm, turns_eq hm', hasTurning_unique
            (hasTurning_of_isRegularlyHomotopic h hm') (hasTurning_reverse hm), Int.natAbs_neg]
      · have hr : n * a.rank = b.rank := by simpa using e.finrank_eq
        obtain ⟨m', hm'⟩ := exists_hasTurning a.isImmersed
        rw [← hr, turns_eq hm, turns_eq hm', hasTurning_unique
          (hasTurning_of_isRegularlyHomotopic h hm') (hasTurning_comp_mul hm (by omega)),
          Int.natAbs_mul, Int.natAbs_natCast]
        ring
    · have hr : a.rank + b.rank = c.rank := by simpa using e.finrank_eq
      simp [turns_eq_of_isRegularlyHomotopic ha, turns_eq_of_isRegularlyHomotopic hb, ← hr, add_mul,
        add_assoc]

/-- Two decorated curves that are freely but not regularly homotopic, the second one without turns,
are not the same together with any other curves. -/
theorem not_isEquivalent_of_isFreelyHomotopic {c c' : DecoratedCurve}
    (h : IsFreelyHomotopic c.curve c'.curve) (hn : ¬ IsRegularlyHomotopic c.curve c'.curve)
    (h0 : HasTurning c'.curve 0) (U : Multiset DecoratedCurve) :
    ¬ DecoratedCurve.IsEquivalent (c ::ₘ U) (c' ::ₘ U) := fun he => by
  obtain ⟨m, hm⟩ := exists_hasTurning c.isImmersed
  have key := totalTurning_eq_of_isEquivalent he
  simp only [Multiset.map_cons, Multiset.sum_cons, add_left_inj, turns_eq hm, turns_eq h0,
    Int.natAbs_zero, mul_zero, mul_eq_zero, c.rank_pos.ne', false_or, Int.natAbs_eq_zero] at key
  exact hn (isRegularlyHomotopic_of_isFreelyHomotopic c.isImmersed c'.isImmersed h hm (key ▸ h0))

/-- Local systems on one curve that turns have one rank if they are the same up to regular homotopy
and isomorphism, unwinding and direct sums included. -/
theorem rank_eq_of_isEquivalent {c c' : DecoratedCurve} (h : DecoratedCurve.IsEquivalent {c} {c'})
    (hr : IsRegularlyHomotopic c.curve c'.curve) (h0 : ¬ HasTurning c.curve 0) :
    c.rank = c'.rank := by
  obtain ⟨m, hm⟩ := exists_hasTurning c.isImmersed
  have key := totalTurning_eq_of_isEquivalent h
  simp only [Multiset.map_singleton, Multiset.sum_singleton, ← turns_eq_of_isRegularlyHomotopic hr,
    turns_eq hm] at key
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero fun e => h0 (Int.natAbs_eq_zero.1 e ▸ hm)) key

/-- A circle turns once. -/
theorem hasTurning_circle (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    HasTurning (fun t => (p.1 + r * Real.cos (2 * Real.pi * t),
      p.2 + r * Real.sin (2 * Real.pi * t))) 1 := by
  refine ⟨fun t => 2 * Real.pi * t + Real.pi / 2, by fun_prop,
    fun t => ⟨r * (2 * Real.pi), by positivity, ?_⟩, fun t => by push_cast; ring⟩
  have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  rw [(((hl.cos.const_mul r).const_add p.1).prodMk ((hl.sin.const_mul r).const_add p.2)).deriv]
  simp only [rotate, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Prod.mk.injEq]
  constructor <;> ring

end BorderedFloer.CurvePosition
