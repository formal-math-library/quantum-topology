/-
Functions along the curves made of arcs and seam crossings.
-/
import Canon.Lemmas.BarNatan.PlanarSubst

/-!
# Functions that are constant along curves through a seam

Two involutions `a` and `b` of a finite type describe a system of curves, as in
`Canon.Lemmas.BarNatan.Through`: `a` joins the two ends of each arc and `b` joins the two sides of
each seam point.  This file collects what is needed about functions on the points that take one
value along each curve.

## Main results

* `BarNatan.apply_eq_of_curveSetoid`: a function that is unchanged along the arcs and across the
  seam is constant on every curve.
* `BarNatan.exists_curve_extension`: a function on the free ends that takes one value at the two
  ends of every curve, together with a value for every curve, extends to a function that is
  constant along the curves with these values at the free ends and on the closed curves.
-/

namespace BarNatan

section Curve

variable {Z : Type*} {a b : Z → Z}

/-- A function that is unchanged along the arcs and across the seam is constant on every
curve. -/
theorem apply_eq_of_curveSetoid (ha : Function.Involutive a) (hb : Function.Involutive b)
    {β : Type*} (Φ : Z → β) (hΦa : ∀ w, Φ (a w) = Φ w) (hΦb : ∀ w, Φ (b w) = Φ w) {x y : Z}
    (h : (curveSetoid ha hb).r x y) : Φ x = Φ y := by
  have hT : ∀ w, Φ (throughPerm ha hb w) = Φ w := fun w => by
    rw [throughPerm_apply, hΦa, hΦb]
  rcases h with h | h
  · exact CombinatorialMapB.eq_of_sameCycle hT h
  · rw [← hΦb x]
    exact CombinatorialMapB.eq_of_sameCycle hT h

/-- The two ends of an arc lie on one curve. -/
theorem curveSetoid_arc (ha : Function.Involutive a) (hb : Function.Involutive b) (w : Z) :
    (curveSetoid ha hb).r (a w) w :=
  (curveSetoid ha hb).symm (Or.inr ⟨1, by rw [zpow_one, throughPerm_apply, hb w]⟩)

/-- The two sides of a seam point lie on one curve. -/
theorem curveSetoid_seam (ha : Function.Involutive a) (hb : Function.Involutive b) (w : Z) :
    (curveSetoid ha hb).r (b w) w :=
  (curveSetoid ha hb).symm (Or.inr (Equiv.Perm.SameCycle.refl _ _))

variable [DecidableEq Z]

/-- A step along a curve stays on the curve. -/
theorem curveSetoid_throughStep (ha : Function.Involutive a) (hb : Function.Involutive b)
    (w : Z) : (curveSetoid ha hb).r (throughStep a b w) w := by
  unfold throughStep
  split_ifs with h
  · exact (curveSetoid ha hb).refl w
  · exact (curveSetoid ha hb).trans (curveSetoid_arc ha hb (b w)) (curveSetoid_seam ha hb w)

/-- Steps along a curve stay on the curve. -/
theorem curveSetoid_iterate_throughStep (ha : Function.Involutive a)
    (hb : Function.Involutive b) (n : ℕ) (w : Z) :
    (curveSetoid ha hb).r ((throughStep a b)^[n] w) w := by
  induction n with
  | zero => exact (curveSetoid ha hb).refl w
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (curveSetoid ha hb).trans (curveSetoid_throughStep ha hb _) ih

variable [Fintype Z]

/-- A function on the free ends that takes the same value at the two ends of every curve,
together with a value for every curve, extends to a function on all points that is unchanged
along the arcs and across the seam, has the given values at the free ends, and takes the value of
the curve on every closed curve. -/
theorem exists_curve_extension (ha : Function.Involutive a) (hb : Function.Involutive b)
    {β : Type*} (z' : Z → β) (hz' : ∀ e, b e = e → z' (through a b e) = z' e)
    (m : Quotient (curveSetoid ha hb) → β) :
    ∃ z : Z → β, (∀ w, z (a w) = z w) ∧ (∀ w, z (b w) = z w) ∧ (∀ e, b e = e → z e = z' e) ∧
      ∀ w, (∀ x, (curveSetoid ha hb).r x w → b x ≠ x) → z w = m ⟦w⟧ := by
  classical
  let R : Z → ℕ → Prop := fun w n => b ((throughStep a b)^[n] w) = (throughStep a b)^[n] w
  let z : Z → β := fun w => if h : ∃ n, R w n then z' ((throughStep a b)^[h.choose] w) else m ⟦w⟧
  have hz : ∀ w n, R w n → z w = z' ((throughStep a b)^[n] w) := by
    intro w n hn
    have h : ∃ n, R w n := ⟨n, hn⟩
    simp only [z, dif_pos h]
    rw [iterate_throughStep_unique h.choose_spec hn]
  have hz0 : ∀ w, (¬ ∃ n, R w n) → z w = m ⟦w⟧ := fun w h => by simp only [z, dif_neg h]
  have hza' : ∀ w, (∃ n, R w n) → z (a w) = z w := by
    rintro w ⟨n, hn⟩
    obtain ⟨k, hk⟩ := exists_iterate_throughStep_arc ha hb n w hn
    have hfree := b_through ha hb hn
    have hR : R (a w) k := by
      show b ((throughStep a b)^[k] (a w)) = (throughStep a b)^[k] (a w)
      rw [hk]
      exact hfree
    rw [hz (a w) k hR, hk, hz' _ hn, hz w n hn]
  have hza : ∀ w, z (a w) = z w := by
    intro w
    by_cases h : ∃ n, R w n
    · exact hza' w h
    · by_cases h' : ∃ n, R (a w) n
      · have := hza' (a w) h'
        rw [ha w] at this
        exact this.symm
      · rw [hz0 w h, hz0 (a w) h']
        exact congrArg m (Quotient.sound (curveSetoid_arc ha hb w))
  have hstep : ∀ w, z (throughStep a b w) = z w := by
    intro w
    by_cases h : ∃ n, R w n
    · obtain ⟨n, hn⟩ := h
      have hn' : R (throughStep a b w) n := by
        show b ((throughStep a b)^[n] (throughStep a b w)) = _
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', throughStep, if_pos hn]
        exact hn
      rw [hz _ n hn', hz w n hn, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
        throughStep, if_pos hn]
    · have h' : ¬ ∃ n, R (throughStep a b w) n := by
        rintro ⟨n, hn⟩
        exact h ⟨n + 1, by
          show b ((throughStep a b)^[n + 1] w) = (throughStep a b)^[n + 1] w
          rw [Function.iterate_succ_apply]
          exact hn⟩
      rw [hz0 w h, hz0 _ h']
      exact congrArg m (Quotient.sound (curveSetoid_throughStep ha hb w))
  refine ⟨z, hza, fun w => ?_, fun e he => hz e 0 he, fun w hw => hz0 w ?_⟩
  · by_cases hw : b w = w
    · rw [hw]
    · have h1 := hstep w
      rw [throughStep, if_neg hw, hza] at h1
      exact h1
  · rintro ⟨n, hn⟩
    exact hw _ (curveSetoid_iterate_throughStep ha hb n w) hn

end Curve

end BarNatan
