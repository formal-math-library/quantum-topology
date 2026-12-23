/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SnakeGraph.Expansion

/-!
# The sum of a band of triangles

A band is a strip whose last triangle is its first.  The states of a strip are transformed
linearly by the turns, and the sum of a band is the trace of the transformation once round it.

## Main definitions

* `Cluster.Farey.stripState`, `bandSum`: the state after some turns, and the trace.

## Main results

* `Cluster.Farey.stripState_eq_sum_paths`: linear functions of the state as sums over vectors.
* `Cluster.Farey.Chart.trace_band`: the trace of the action of a word of turns is its band sum over
  the product of the crossed variables, up to sign.
-/

namespace Cluster.Farey

variable {D R : Type*} [CommSemiring R]

/-- The state after one turn. -/
def stripStep (rot glue : D → D) (x y : D → R) (e : D) (b : Bool) (s : R × R) : R × R :=
  bif b then (x (rot (rot e)) * s.1 + x (rot e) * s.2, y (stripNext rot glue e b) * (x e * s.2))
  else (x e * s.1, y (stripNext rot glue e b) * (x (rot (rot e)) * s.1 + x (rot e) * s.2))

/-- The state after the turns of a list. -/
def stripState (rot glue : D → D) (x y : D → R) : D → List Bool → R × R → R × R
  | _, [], s => s
  | e, b :: l, s =>
    stripState rot glue x y (stripNext rot glue e b) l (stripStep rot glue x y e b s)

/-- The dart at which the turns of a list end. -/
def stripEnd (rot glue : D → D) : D → List Bool → D
  | e, [] => e
  | e, b :: l => stripEnd rot glue (stripNext rot glue e b) l

/-- The sum of a band: the trace of the turns once round it. -/
def bandSum (rot glue : D → D) (x y : D → R) (e : D) (l : List Bool) : R :=
  (stripState rot glue x y e l (1, 0)).1 + (stripState rot glue x y e l (0, 1)).2

/-- One more turn. -/
theorem stripState_concat (rot glue : D → D) (x y : D → R) (e : D) (l : List Bool) (b : Bool)
    (s : R × R) :
    stripState rot glue x y e (l ++ [b]) s =
      stripStep rot glue x y (stripEnd rot glue e l) b (stripState rot glue x y e l s) := by
  induction l generalizing e s with
  | nil => rfl
  | cons b' l ih => exact ih _ _

/-- The weight of the steps of an allowed vector. -/
def innerWeight (rot glue : D → D) (x y : D → R) : D → List Bool → Bool → List Bool → R
  | e, b :: l, g, g' :: h =>
    (if g' = g ∧ g = b then x e else stripOuter rot x e g) *
      (bif g' then y (stripNext rot glue e b) else 1) *
      innerWeight rot glue x y (stripNext rot glue e b) l g' h
  | _, _, _, _ => 1

/-- The weight of a vector is that of its steps and of the last outer edge. -/
theorem stripWeight_eq (rot glue : D → D) (x y : D → R) (e : D) (l : List Bool) (g : Bool)
    (h : List Bool) (hh : h.length = l.length) :
    stripWeight rot glue x y e l g h = innerWeight rot glue x y e l g h *
      stripOuter rot x (stripEnd rot glue e l) (h.getLastD g) := by
  induction l generalizing e g h with
  | nil =>
    obtain rfl : h = [] := List.length_eq_zero_iff.1 hh
    simp [stripWeight, innerWeight, stripEnd]
  | cons b l ih =>
    cases h with
    | nil => simp at hh
    | cons g' h =>
      rw [stripWeight, ih _ _ _ (by simpa using hh), innerWeight, stripEnd, List.getLastD_cons]
      ring

/-- A linear function of the state is a sum over the allowed vectors. -/
theorem stripState_eq_sum_paths (rot glue : D → D) (x y : D → R) (φ : Bool → R) (e : D)
    (l : List Bool) (s : R × R) :
    φ false * (stripState rot glue x y e l s).1 + φ true * (stripState rot glue x y e l s).2 =
      s.1 * ((stripPaths l false).map fun h =>
          innerWeight rot glue x y e l false h * φ (h.getLastD false)).sum +
        s.2 * ((stripPaths l true).map fun h =>
          innerWeight rot glue x y e l true h * φ (h.getLastD true)).sum := by
  induction l generalizing e s with
  | nil => simp [stripState, stripPaths, innerWeight, mul_comm]
  | cons b l ih =>
    rw [stripState, ih]
    cases b <;>
      simp [stripStep, stripPaths, innerWeight, stripOuter, Function.comp_def, List.getLast?_cons,
        mul_assoc, List.sum_map_mul_left] <;> ring

namespace Chart

variable {L : Type*} [Field L] (C : Chart D L)

/-- The pairing of a state with the action of a word of turns. -/
theorem det₂_stripState (e : D) (l : List Bool) (s v : L × L) :
    (s.1 * (C.act e (turns l) v).2 - s.2 * (C.act e (turns l) v).1) *
        (((stripDarts C.rot C.glue e l).take l.length).map C.x).prod =
      (-1) ^ l.length * ((stripState C.rot C.glue C.x C.y e l s).1 * v.2 -
        (stripState C.rot C.glue C.x C.y e l s).2 * v.1) := by
  induction l generalizing e s with
  | nil => simp [turns, act, stripState, stripDarts]
  | cons b l ih =>
    have h1 := C.x_ne_zero e
    have h := ih (stripNext C.rot C.glue e b) (stripStep C.rot C.glue C.x C.y e b s)
    cases b with
    | false =>
      have hd : C.dest e (turn false) = stripNext C.rot C.glue e false := rfl
      have hy : C.y (C.rot e) = C.y (stripNext C.rot C.glue e false) := (C.y_glue (C.rot e)).symm
      rw [turns, act_append, act_turn_false, hd, hy, cornerA, cornerB, stripState, stripDarts,
        List.length_cons, List.take_succ_cons, List.map_cons, List.prod_cons, pow_succ]
      simp only [stripStep, cond_false] at h ⊢
      generalize (((stripDarts C.rot C.glue (stripNext C.rot C.glue e false) l).take l.length).map
        C.x).prod = K at h ⊢
      generalize stripState C.rot C.glue C.x C.y _ l (_, _) = S at h ⊢
      field_simp
      linear_combination (-1 : L) * h
    | true =>
      have hd : C.dest e (turn true) = stripNext C.rot C.glue e true := rfl
      have hy : C.y (C.rot (C.rot e)) = C.y (stripNext C.rot C.glue e true) :=
        (C.y_glue (C.rot (C.rot e))).symm
      rw [turns, act_append, act_turn_true, hd, hy, cornerA, cornerB, stripState, stripDarts,
        List.length_cons, List.take_succ_cons, List.map_cons, List.prod_cons, pow_succ]
      simp only [stripStep, cond_true] at h ⊢
      generalize (((stripDarts C.rot C.glue (stripNext C.rot C.glue e true) l).take l.length).map
        C.x).prod = K at h ⊢
      generalize stripState C.rot C.glue C.x C.y _ l (_, _) = S at h ⊢
      field_simp
      linear_combination (-1 : L) * h

/-- **The trace of a word of turns is its band sum over the product of the crossed variables.** -/
theorem trace_band (e : D) (l : List Bool) :
    ((C.act e (turns l) (1, 0)).1 + (C.act e (turns l) (0, 1)).2) *
        (((stripDarts C.rot C.glue e l).take l.length).map C.x).prod =
      (-1) ^ l.length * bandSum C.rot C.glue C.x C.y e l := by
  have h1 := C.det₂_stripState e l (1, 0) (0, 1)
  have h2 := C.det₂_stripState e l (0, 1) (1, 0)
  rw [bandSum]
  linear_combination h1 - h2

end Chart

end Cluster.Farey
