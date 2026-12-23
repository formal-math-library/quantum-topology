/-
Counting the colourings of a system of curves, and the curves of two stacked pairings.
-/
import Canon.Lemmas.BarNatan.ThroughClass
import Canon.Lemmas.TemperleyLieb.StackMatrix
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Colourings of curves

A system of curves is given by arcs `a` and seam crossings `b` of a finite type, the free ends
being named by an injection `ι`. With `N` colours, a colouring of the free ends extends to
`N ^ l` colourings constant along the curves, `l` the number of closed curves, when it is
constant along the curves with ends, and to none otherwise. So two systems with the same free
ends and the same numbers of extensions have the same induced pairing and equally many closed
curves. This identifies the stacking of pairings by splicing with the following of curves.

## Main results

* `BarNatan.card_curveColourings`: the count.
* `BarNatan.eq_of_card_colourings_eq`: what the count determines.
-/

namespace BarNatan

open TemperleyLiebB (Compat wt)

variable {Z X C : Type*} {a b : Z → Z}

/-- The colourings of the points that are constant along the curves and have the values `g` at
the free ends named by `ι`. -/
abbrev CurveColourings (a b : Z → Z) (ι : X → Z) (g : X → C) : Type _ :=
  {z : Z → C // Compat a z ∧ Compat b z ∧ ∀ x, z (ι x) = g x}

/-- The number of colourings that are constant along the curves and have given values at the free
ends. -/
theorem card_curveColourings [Fintype Z] [DecidableEq Z] [Fintype C] [Nonempty C]
    (ha : Function.Involutive a) (hb : Function.Involutive b) {ι : X → Z}
    (hι : Function.Injective ι) (hfree : ∀ w, b w = w ↔ ∃ x, ι x = w) (th : X → X)
    (hth : ∀ x, ι (th x) = through a b (ι x)) (g : X → C) :
    Nat.card (CurveColourings a b ι g) =
      Fintype.card C ^ Fintype.card (ClosedCurve ha hb) * wt th g := by
  classical
  by_cases hg : Compat th g
  · rw [wt, if_pos hg, mul_one]
    let F : CurveColourings a b ι g → ClosedCurve ha hb → C := fun z c =>
      Quotient.liftOn c.1 z.1 fun _ _ h => apply_eq_of_curveSetoid ha hb z.1 z.2.1 z.2.2.1 h
    have hF : Function.Bijective F := by
      refine ⟨fun z z' h => Subtype.ext (funext fun w => ?_), fun m => ?_⟩
      · by_cases hw : ∀ x, (curveSetoid ha hb).r x w → b x ≠ x
        · exact congrFun h ⟨⟦w⟧, fun x hx => hw x (Quotient.exact hx)⟩
        · simp only [not_forall, not_not] at hw
          obtain ⟨e, hew, he⟩ := hw
          obtain ⟨x, rfl⟩ := (hfree e).1 he
          rw [← apply_eq_of_curveSetoid ha hb z.1 z.2.1 z.2.2.1 hew,
            ← apply_eq_of_curveSetoid ha hb z'.1 z'.2.1 z'.2.2.1 hew, z.2.2.2, z'.2.2.2]
      · obtain ⟨z, hza, hzb, hzfree, hzclosed⟩ := exists_curve_extension ha hb
          (Function.extend ι g fun _ => Classical.arbitrary C)
          (fun e he => by
            obtain ⟨x, rfl⟩ := (hfree e).1 he
            rw [← hth, hι.extend_apply, hι.extend_apply, hg x])
          fun c => if hc : ∀ x, Quotient.mk _ x = c → b x ≠ x then m ⟨c, hc⟩
            else Classical.arbitrary C
        refine ⟨⟨z, hza, hzb, fun x => ?_⟩, funext fun ⟨c, hc⟩ => ?_⟩
        · rw [hzfree _ ((hfree _).2 ⟨x, rfl⟩), hι.extend_apply]
        · induction c using Quotient.inductionOn with
          | _ w =>
            show z w = m _
            rw [hzclosed w fun x hx => hc x (Quotient.sound hx), dif_pos hc]
    rw [Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_fun]
  · rw [wt, if_neg hg, mul_zero]
    have : IsEmpty (CurveColourings a b ι g) := ⟨fun z => hg fun x => by
      rw [← z.2.2.2, ← z.2.2.2, hth]
      exact apply_eq_of_curveSetoid ha hb z.1 z.2.1 z.2.2.1 (by
        unfold through
        exact (curveSetoid ha hb).trans (curveSetoid_iterate_throughStep ha hb _ _)
          (curveSetoid_arc ha hb _))⟩
    exact Nat.card_of_isEmpty

/-- Two fixed-point-free pairings with numbers of closed curves that have, with two colours, the
same count of colourings for every colouring of the ends are equal, and so are the numbers. -/
theorem eq_of_card_colourings_eq {th th' : X → X}
    (hinv : ∀ x, th (th x) = x) (hne : ∀ x, th' x ≠ x) {l l' : ℕ}
    (h : ∀ g : X → Bool, 2 ^ l * wt th g = 2 ^ l' * wt th' g) : th = th' ∧ l = l' := by
  classical
  have hconst : ∀ f : X → X, wt f (fun _ : X => true) = 1 := fun f =>
    if_pos fun _ => rfl
  have hl : l = l' := by
    have := h fun _ => true
    rw [hconst, hconst, mul_one, mul_one] at this
    exact Nat.pow_right_injective le_rfl this
  refine ⟨funext fun x => ?_, hl⟩
  have h1 := h fun y => decide (y = x ∨ y = th x)
  have hc : Compat th fun y => decide (y = x ∨ y = th x) := fun y => by
    simp only [decide_eq_decide]
    constructor <;> rintro (e | e)
    · exact Or.inr (by rw [← e, hinv])
    · exact Or.inl (by rw [← hinv y, e, hinv])
    · exact Or.inr (by rw [e])
    · exact Or.inl (by rw [e, hinv])
  rw [wt, if_pos hc, mul_one, hl] at h1
  have hc' : Compat th' fun y => decide (y = x ∨ y = th x) := by
    by_contra hn
    rw [wt, if_neg hn, mul_zero] at h1
    exact absurd h1 (by positivity)
  have h2 := hc' x
  simp only [decide_eq_decide, true_or, iff_true] at h2
  exact (h2.resolve_left (hne x)).symm

end BarNatan
