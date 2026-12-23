import Canon.Complexity.Encoding
import Canon.Lemmas.Complexity.NumberField.IntVec
import Canon.Lemmas.Complexity.PolyTime.NatDiv

/-!
# The coordinates of a vector with integer numerators over a fixed denominator

A vector of a rational vector space is written by the numerators and the denominators, in
lowest terms, of its coordinates in a basis (`Complexity.coordinateList`). When the coordinates
are integers over one fixed positive number `d`, the integers being computed in polynomial time
as differences of two natural numbers, this list is computed in polynomial time, each integer
of the list as its absolute value and its sign
(`Complexity.PolyTime.map_coordinateList_of_repr`).

The fraction `(A - B) / d` has, in lowest terms, the numerator `(A - B) / g` and the denominator
`d / g` with `g` the greatest common divisor of `|A - B|` and `d`
(`Complexity.natAbs_num_sub_div`, `Complexity.num_sub_div_neg_iff`, `Complexity.den_sub_div`).
The number `g` depends on `|A - B|` modulo `d` only, so it is read off a table with `d` entries.
-/

namespace Complexity

open PCode

/-- The absolute value of the numerator of `(A - B) / d` in lowest terms, for natural numbers
`A`, `B` and `d ≠ 0`: the quotient of `|A - B|` by its greatest common divisor with `d`. -/
theorem natAbs_num_sub_div (A B : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (((A : ℚ) - B) / d).num.natAbs = (A - B + (B - A)) / Nat.gcd (A - B + (B - A)) d := by
  have e : ((A : ℚ) - B) / d = Rat.divInt ((A : ℤ) - B) d := by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  have h : ((A : ℤ) - B).natAbs = A - B + (B - A) := by
    omega
  rw [e, Rat.num_divInt, Int.sign_natCast_of_ne_zero hd, one_mul,
    Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right _ _), Int.natAbs_natCast,
    Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, h, Nat.gcd_comm]

/-- The numerator of `(A - B) / d` in lowest terms is negative exactly when `A < B`. -/
theorem num_sub_div_neg_iff (A B : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (((A : ℚ) - B) / d).num < 0 ↔ A < B := by
  have hd' : (0 : ℚ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  rw [Rat.num_neg, div_lt_iff₀ hd', zero_mul, sub_neg, Nat.cast_lt]

/-- The denominator of `(A - B) / d` in lowest terms, for natural numbers `A`, `B` and `d ≠ 0`:
the quotient of `d` by its greatest common divisor with `|A - B|`. -/
theorem den_sub_div (A B : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (((A : ℚ) - B) / d).den = d / Nat.gcd (A - B + (B - A)) d := by
  have e : ((A : ℚ) - B) / d = Rat.divInt ((A : ℤ) - B) d := by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  have h : ((A : ℤ) - B).natAbs = A - B + (B - A) := by
    omega
  rw [e, Rat.den_divInt, if_neg (Nat.cast_ne_zero.2 hd), Int.natAbs_natCast,
    Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, h, Nat.gcd_comm]

variable {α : Type} [PCode α]

/-- Let the coordinates of the vectors `x c` in the basis `b` be the integers
`(a c i).1 - (a c i).2` over one fixed positive number `d`, the integers being computed in
polynomial time. Then the list of the absolute values and the signs of the numerators and the
denominators, in lowest terms, of the coordinates of `x c` is computed in polynomial time. -/
theorem PolyTime.map_coordinateList_of_repr {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis (Fin n) ℚ V) {d : ℕ} (hd : d ≠ 0) {a : α → IntVec n} (ha : PolyTime a)
    {x : α → V} (hx : ∀ c i, b.repr (x c) i = (((a c i).1 : ℚ) - ((a c i).2 : ℚ)) / d) :
    PolyTime fun c => (coordinateList b (x c)).map fun z : ℤ => (z.natAbs, decide (z < 0)) := by
  -- the greatest common divisor with `d` is read off a table with `d` entries
  have hgcd : ∀ {m : α → ℕ}, PolyTime m → PolyTime fun c => Nat.gcd (m c) d := by
    intro m hm
    have h : PolyTime fun c => ∑ k ∈ Finset.range d, if m c % d = k then Nat.gcd k d else 0 :=
      PolyTime.finsetSum_of_add polyTime_add (Finset.range d) fun k _ =>
        PolyTime.ite (p := fun c => m c % d = k)
          (PolyTime.natEq (hm.natMod (polyTime_const d)) (polyTime_const k))
          (polyTime_const _) (polyTime_const 0)
    refine h.congr fun c => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero hd))),
      Nat.gcd_comm (m c) d, Nat.gcd_rec d (m c)]
  -- a list over the coordinates is a fixed finite concatenation
  have hlist : ∀ {F : Fin n → α → List (ℕ × Bool)}, (∀ i, PolyTime (F i)) →
      ∀ L : List (Fin n), PolyTime fun c => L.flatMap fun i => F i c := by
    intro F hF L
    induction L with
    | nil => exact polyTime_const []
    | cons i L ih => exact ((hF i).append ih).congr fun c => by rw [List.flatMap_cons]
  -- the two numbers of a coordinate, and the absolute value of their difference
  have hA : ∀ i, PolyTime fun c => (a c i).1 := fun i => PolyTime.fst (ha.apply i)
  have hB : ∀ i, PolyTime fun c => (a c i).2 := fun i => PolyTime.snd (ha.apply i)
  have hm : ∀ i, PolyTime fun c => (a c i).1 - (a c i).2 + ((a c i).2 - (a c i).1) := fun i =>
    ((hA i).natSub (hB i)).add ((hB i).natSub (hA i))
  refine (hlist (fun i => (((hm i).natDiv (hgcd (hm i))).prodMk ((hA i).natLT (hB i))).cons
    ((((polyTime_const d).natDiv (hgcd (hm i))).prodMk (polyTime_const false)).cons
      (polyTime_const []))) (List.finRange n)).congr fun c => ?_
  unfold coordinateList
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  have hsign : decide (((((a c i).1 : ℚ) - ((a c i).2 : ℚ)) / d).num < 0) =
      decide ((a c i).1 < (a c i).2) :=
    decide_eq_decide.2 (num_sub_div_neg_iff _ _ hd)
  rw [hx c i, List.map_cons, List.map_cons, List.map_nil, natAbs_num_sub_div _ _ hd,
    den_sub_div _ _ hd, Int.natAbs_natCast, hsign,
    decide_eq_false (not_lt.2 (Int.natCast_nonneg _))]

end Complexity
