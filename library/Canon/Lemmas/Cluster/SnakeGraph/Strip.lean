/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.Length

/-!
# The snake sum of a strip of triangles

A strip of triangles is given by its first dart `d`, through which the arc leaves its first
triangle, and by one Boolean for each further triangle: with `e` the dart through which the arc
enters, `false` says that it leaves through `rot e` and `true` through `rot (rot e)`.  The state of
the strip at a triangle is the pair of the sums over the matchings of the snake graph so far that
use the one or the other of the two outer edges of the last tile, with that edge left out, and with
the coefficient of the tile on the second.  We prove that the length of the two cusps at the ends
of the strip is the final sum divided by the product of the crossed variables.

## Main definitions

* `Cluster.Farey.stripStart`, `stripSum`, `stripCross`: the first state, the sum and the product
  of the crossed variables.

## Main results

* `Cluster.Farey.Chart.signedLength_strip`, `length_strip`: the length of the ends of a strip.
-/

namespace Cluster.Farey

section Sums

variable {D R : Type*}

/-- The dart through which the arc enters the next triangle, from the one through which it
entered the present triangle and the side of its exit. -/
def stripNext (rot glue : D → D) (e : D) (b : Bool) : D :=
  glue (bif b then rot (rot e) else rot e)

/-- The darts through which the arc enters the triangles of a strip after the first. -/
def stripDarts (rot glue : D → D) : D → List Bool → List D
  | e, [] => [e]
  | e, b :: l => e :: stripDarts rot glue (stripNext rot glue e b) l

section Sum

variable [Add R] [Mul R]

/-- The state after the first tile: the first dart is the exit from the first triangle. -/
def stripStart (rot glue : D → D) (x y : D → R) (d : D) : R × R :=
  (x (rot (rot d)), y (glue d) * x (rot d))

/-- The sum over the matchings of a strip from a state at the dart through which the arc
enters a triangle. -/
def stripSum (rot glue : D → D) (x y : D → R) : D → List Bool → R × R → R
  | e, [], s => x (rot (rot e)) * s.1 + x (rot e) * s.2
  | e, false :: l, s =>
    stripSum rot glue x y (stripNext rot glue e false) l
      (x e * s.1, y (stripNext rot glue e false) * (x (rot (rot e)) * s.1 + x (rot e) * s.2))
  | e, true :: l, s =>
    stripSum rot glue x y (stripNext rot glue e true) l
      (x (rot (rot e)) * s.1 + x (rot e) * s.2, y (stripNext rot glue e true) * (x e * s.2))

/-- The sum is natural in maps that respect sums and products on a set closed under both. -/
theorem map_stripSum {S : Type*} [Add S] [Mul S] {f : R → S} (U : R → Prop)
    (hadd : ∀ {a b}, U a → U b → U (a + b) ∧ f (a + b) = f a + f b)
    (hmul : ∀ {a b}, U a → U b → U (a * b) ∧ f (a * b) = f a * f b) (rot glue : D → D)
    {x y : D → R} (hx : ∀ d, U (x d)) (hy : ∀ d, U (y d)) (e : D) (l : List Bool) {s : R × R}
    (h1 : U s.1) (h2 : U s.2) :
    U (stripSum rot glue x y e l s) ∧ f (stripSum rot glue x y e l s) =
      stripSum rot glue (fun d => f (x d)) (fun d => f (y d)) e l (f s.1, f s.2) := by
  induction l generalizing e s with
  | nil =>
    have ha := hmul (hx (rot (rot e))) h1
    have hb := hmul (hx (rot e)) h2
    exact ⟨(hadd ha.1 hb.1).1, by simp only [stripSum]; rw [(hadd ha.1 hb.1).2, ha.2, hb.2]⟩
  | cons b l ih =>
    have ha := hmul (hx (rot (rot e))) h1
    have hb := hmul (hx (rot e)) h2
    have hs := hadd ha.1 hb.1
    cases b with
    | false =>
      have hp := hmul (hx e) h1
      have hq := hmul (hy (stripNext rot glue e false)) hs.1
      have h := ih (stripNext rot glue e false) (s := (_, _)) hp.1 hq.1
      refine ⟨h.1, h.2.trans ?_⟩
      rw [hp.2, hq.2, hs.2, ha.2, hb.2]
      rfl
    | true =>
      have hp := hmul (hx e) h2
      have hq := hmul (hy (stripNext rot glue e true)) hp.1
      have h := ih (stripNext rot glue e true) (s := (_, _)) hs.1 hq.1
      refine ⟨h.1, h.2.trans ?_⟩
      rw [hs.2, hq.2, hp.2, ha.2, hb.2]
      rfl

end Sum

/-- The product of the variables of the crossed edges. -/
def stripCross [CommMonoid R] (rot glue : D → D) (x : D → R) (e : D) (l : List Bool) : R :=
  ((stripDarts rot glue e l).map x).prod

/-- The product of the crossed variables, one crossing at a time. -/
theorem stripCross_cons [CommMonoid R] (rot glue : D → D) (x : D → R) (e : D) (b : Bool) (l : List Bool) :
    stripCross rot glue x e (b :: l) = x e * stripCross rot glue x (stripNext rot glue e b) l := by
  simp [stripCross, stripDarts]

end Sums

namespace Chart

variable {D L : Type*} [Field L] (C : Chart D L)

/-- The product of the crossed variables does not vanish. -/
theorem stripCross_ne_zero (e : D) (l : List Bool) : stripCross C.rot C.glue C.x e l ≠ 0 := by
  induction l generalizing e with
  | nil => simpa [stripCross, stripDarts] using C.x_ne_zero e
  | cons b l ih => rw [stripCross_cons]; exact mul_ne_zero (C.x_ne_zero e) (ih _)

/-- The linear form of a state on the cusp at the end of a strip is the sum of the strip over the
product of the crossed variables, with one sign for each turn. -/
theorem det₂_strip (e : D) (l : List Bool) (s : L × L) :
    (s.1 * (C.act e (turns l ++ [.rot]) (0, 1)).2 - s.2 * (C.act e (turns l ++ [.rot]) (0, 1)).1)
        * stripCross C.rot C.glue C.x e l =
      (-1) ^ l.length * stripSum C.rot C.glue C.x C.y e l s := by
  induction l generalizing e s with
  | nil =>
    have := C.x_ne_zero e
    simp only [turns, List.nil_append, act, cornerA, cornerB, stripCross, stripDarts, stripSum,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.length_nil]
    field_simp
    ring
  | cons b l ih =>
    have h1 := C.x_ne_zero e
    have h2 := C.x_ne_zero (C.rot e)
    have h3 := C.x_ne_zero (C.rot (C.rot e))
    cases b with
    | false =>
      have h := ih (stripNext C.rot C.glue e false)
        (C.x e * s.1, C.y (stripNext C.rot C.glue e false) *
          (C.x (C.rot (C.rot e)) * s.1 + C.x (C.rot e) * s.2))
      simp only at h
      have hd : C.dest e (turn false) = stripNext C.rot C.glue e false := rfl
      have hy : C.y (C.rot e) = C.y (stripNext C.rot C.glue e false) :=
        (C.y_glue (C.rot e)).symm
      rw [turns, List.append_assoc, act_append, act_turn_false, stripCross_cons, stripSum,
        List.length_cons, pow_succ, hd, hy, cornerA, cornerB]
      generalize stripCross C.rot C.glue C.x (stripNext C.rot C.glue e false) l = K at h ⊢
      generalize stripSum C.rot C.glue C.x C.y (stripNext C.rot C.glue e false) l
        (C.x e * s.1, C.y (stripNext C.rot C.glue e false) *
          (C.x (C.rot (C.rot e)) * s.1 + C.x (C.rot e) * s.2)) = S at h ⊢
      field_simp
      linear_combination (-1 : L) * h
    | true =>
      have h := ih (stripNext C.rot C.glue e true)
        (C.x (C.rot (C.rot e)) * s.1 + C.x (C.rot e) * s.2,
          C.y (stripNext C.rot C.glue e true) * (C.x e * s.2))
      simp only at h
      have hd : C.dest e (turn true) = stripNext C.rot C.glue e true := rfl
      have hy : C.y (C.rot (C.rot e)) = C.y (stripNext C.rot C.glue e true) :=
        (C.y_glue (C.rot (C.rot e))).symm
      rw [turns, List.append_assoc, act_append, act_turn_true, stripCross_cons, stripSum,
        List.length_cons, pow_succ, hd, hy, cornerA, cornerB]
      generalize stripCross C.rot C.glue C.x (stripNext C.rot C.glue e true) l = K at h ⊢
      generalize stripSum C.rot C.glue C.x C.y (stripNext C.rot C.glue e true) l
        (C.x (C.rot (C.rot e)) * s.1 + C.x (C.rot e) * s.2,
          C.y (stripNext C.rot C.glue e true) * (C.x e * s.2)) = S at h ⊢
      field_simp
      linear_combination (-1 : L) * h

/-- The signed length between the apex of the first triangle of a strip and that of the last is
the sum of the strip over the product of the crossed variables, with one sign for each turn. -/
theorem signedLength_strip (d : D) (l : List Bool) :
    C.x d * det₂ (C.act d [.rot] (0, 1)) (C.act d ([.glue] ++ turns l ++ [.rot]) (0, 1)) *
        stripCross C.rot C.glue C.x (C.glue d) l =
      (-1) ^ l.length * stripSum C.rot C.glue C.x C.y (C.glue d) l
        (stripStart C.rot C.glue C.x C.y d) := by
  rw [← C.det₂_strip, List.append_assoc, act_append]
  have := C.x_ne_zero d
  simp only [det₂, act, dest, stripStart, cornerA, cornerB, C.y_glue]
  generalize C.act (C.glue d) (turns l ++ [.rot]) (0, 1) = u
  generalize stripCross C.rot C.glue C.x (C.glue d) l = K
  field_simp
  ring

/-- At one for all variables and coefficients a strip has positive sum. -/
theorem stripSum_one_pos (rot glue : D → D) (e : D) (l : List Bool) {s : ℤ × ℤ} (h1 : 0 < s.1)
    (h2 : 0 < s.2) : 0 < stripSum rot glue (fun _ => (1 : ℤ)) (fun _ => 1) e l s := by
  induction l generalizing e s with
  | nil => simp only [stripSum, one_mul]; omega
  | cons b l ih =>
    cases b <;> simp only [stripSum, one_mul] <;> apply ih <;> simp only <;> omega

/-- The integer determinant of a state with the cusp at the end of a strip. -/
theorem det₂_strip_int (e : D) (l : List Bool) (s : ℤ × ℤ) :
    s.1 * (actInt (turns l ++ [.rot]) (0, 1)).2 - s.2 * (actInt (turns l ++ [.rot]) (0, 1)).1 =
      (-1) ^ l.length * stripSum C.rot C.glue (fun _ => (1 : ℤ)) (fun _ => 1) e l s := by
  induction l generalizing e s with
  | nil => simp [turns, actInt, stripSum]
  | cons b l ih =>
    cases b <;>
      simp only [turns, List.append_assoc, actInt_append, actInt_turn_false, actInt_turn_true,
        stripSum, List.length_cons, pow_succ, one_mul] <;>
      generalize hu : actInt (turns l) (actInt [Move.rot] (0, 1)) = u
    · have h := ih (stripNext C.rot C.glue e false) (s.1, s.1 + s.2)
      rw [actInt_append, hu] at h
      linear_combination (-1 : ℤ) * h
    · have h := ih (stripNext C.rot C.glue e true) (s.1 + s.2, s.2)
      rw [actInt_append, hu] at h
      linear_combination (-1 : ℤ) * h

/-- The length between the two ends of a strip is the sum of the strip over the product of the
crossed variables. -/
theorem length_strip (d : D) (l : List Bool) :
    C.length d ⟨[.rot], false⟩ ⟨[.glue] ++ turns l ++ [.rot], false⟩ =
      stripSum C.rot C.glue C.x C.y (C.glue d) l (stripStart C.rot C.glue C.x C.y d) /
        stripCross C.rot C.glue C.x (C.glue d) l := by
  have hs : C.intLength d ⟨[.rot], false⟩ ⟨[.glue] ++ turns l ++ [.rot], false⟩ =
      (-1) ^ l.length *
        stripSum C.rot C.glue (fun _ => (1 : ℤ)) (fun _ => 1) (C.glue d) l (1, 1) := by
    rw [← C.det₂_strip_int]
    simp only [intLength, det₂, intVec, mult, actInt_append, Bool.false_eq_true,
      if_false, List.cons_append, List.nil_append]
    simp only [actInt, actInt_append]
    ring
  have hsign : (C.intLength d ⟨[.rot], false⟩ ⟨[.glue] ++ turns l ++ [.rot], false⟩).sign =
      (-1) ^ l.length := by
    rw [hs, Int.sign_mul, Int.sign_eq_one_of_pos
      (stripSum_one_pos _ _ _ _ one_pos one_pos), mul_one]
    rcases neg_one_pow_eq_or ℤ l.length with h | h <;> rw [h] <;> rfl
  have hpow : ((-1 : L) ^ l.length) * (-1) ^ l.length = 1 := by rw [← mul_pow]; simp
  rw [eq_div_iff (C.stripCross_ne_zero _ _), length, hsign, signedLength, mul_assoc]
  have h := C.signedLength_strip d l
  simp only [vec, Bool.false_eq_true, if_false] at h ⊢
  push_cast
  rw [h, ← mul_assoc, hpow, one_mul]

end Chart

end Cluster.Farey
