import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Reflection
import Mathlib.Algebra.Group.Int.Even

/-!
# Commutation of stable maps

Stable maps of degrees `a + b σ` and `a' + b' σ` commute up to homotopy and up to `a a'` reflections
of a coordinate with trivial action and `b b'` reflections of a coordinate with sign.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {g : Bool} {d e f : ℤ × ℤ} {F F' G G' : BasedMap Coordinates Coordinates}

/-- The component of a degree in one of the two directions. -/
def part (b : Bool) (d : ℤ × ℤ) : ℤ := match b with
  | false => d.1
  | true => d.2

/-- The `n`-th power of the reflection of a coordinate, which only depends on the parity. -/
def sgn (b : Bool) (n : ℤ) : BasedMap Coordinates Coordinates := if Even n then 1 else reflect b

lemma sgn_of_even {b : Bool} {n : ℤ} (h : Even n) : sgn b n = 1 := if_pos h

lemma sgn_add (b : Bool) (m n : ℤ) : sgn b (m + n) = sgn b m * sgn b n := by
  by_cases hm : Even m <;> by_cases hn : Even n <;>
    simp [sgn, Int.even_add, hm, hn, reflect_mul_reflect]

lemma sgn_congr {b : Bool} {m n : ℤ} (h : Even (m + n)) : sgn b m = sgn b n := by
  simp only [sgn, Int.even_add.1 h]

lemma reflect_pow (b : Bool) (p : ℕ) : reflect b ^ p = sgn b p := by
  induction p with
  | zero => simp [sgn]
  | succ p ih => rw [pow_succ, ih, Nat.cast_succ, sgn_add]; simp [sgn]

lemma isStable_sgn (b : Bool) (n : ℤ) : IsStableMap g 0 (sgn b n) := by
  unfold sgn
  split_ifs
  exacts [isStable_one, isStable_reflect b]

lemma htp_sgn_comm (b : Bool) (n : ℤ) (h : IsStableMap g d F) :
    Htp g d (F * sgn b n) (sgn b n * F) := by
  unfold sgn
  split_ifs
  · rw [mul_one, one_mul]; exact h.refl
  · exact htp_reflect_comm b h

/-- The suspension of a stable map in one direction is the map itself, up to as many reflections as
its degree in that direction says. -/
theorem htp_suspension (b : Bool) (h : IsStableMap g d F) :
    Htp g d (tail (unit b) F) (F * sgn b (part b d)) := by
  obtain ⟨P, N, hd, hP⟩ := h.level
  have hb : (comp b P : ℤ) = comp b N + part b d := by
    cases b
    exacts [hd.1, hd.2]
  have e := (hP ()).mul_insert b
  have h1 : Htp g d (F * sgn b (comp b P)) (F * insert b (comp b P)) := by
    rw [← reflect_pow]
    exact h.refl.mul (add_zero d) (htp_insert b _).symm
  have hs : IsStableMap g d (tail (unit b) F) := h.tail (unit b)
  have h2 : Htp g d (insert b (comp b N) * shift (dir b) F)
      (sgn b (comp b N) * tail (unit b) F) := by
    rw [← tail_unit, ← reflect_pow]
    exact (htp_insert b _).mul (zero_add d) hs.refl
  have h3 := (isStable_sgn (g := g) b (comp b N)).refl.mul (zero_add d) ((e ▸ h1).trans h2)
  rw [← mul_assoc (sgn b _) (sgn b _), ← sgn_add, sgn_of_even ⟨_, rfl⟩, one_mul, ← mul_assoc] at h3
  have h4 := (htp_sgn_comm b (comp b N) h).mul (add_zero d) (isStable_sgn b (comp b P)).refl
  rw [mul_assoc, ← sgn_add] at h4
  refine h3.symm.trans (h4.symm.trans ?_)
  rw [sgn_congr (n := part b d) ⟨comp b N + part b d, by rw [hb]; ring⟩]
  exact (h.mul (add_zero d) (isStable_sgn b _)).refl

lemma reflect_comm : reflect false * reflect true = reflect true * reflect false := by
  have h : reflect false = shift signDir (reflect false) := by
    refine Eq.symm ((shift_not_along false _ 1).trans ?_)
    rw [map_one]
    rfl
  rw [h]
  exact (first_comm_shift signDir _ _).symm

lemma sgn_comm (m n : ℤ) : sgn false m * sgn true n = sgn true n * sgn false m := by
  unfold sgn
  split_ifs <;> simp [reflect_comm]

/-- The product of `m` reflections of a coordinate with trivial action and `n` reflections of a
coordinate with sign. -/
def signs (d : ℤ × ℤ) : BasedMap Coordinates Coordinates := sgn false d.1 * sgn true d.2

lemma signs_add (d e : ℤ × ℤ) : signs (d + e) = signs d * signs e := by
  simp only [signs, Prod.fst_add, Prod.snd_add, sgn_add]
  rw [mul_assoc, mul_assoc, ← mul_assoc (sgn false e.1), sgn_comm, mul_assoc]

lemma signs_congr (h : Even (d.1 + e.1)) (h' : Even (d.2 + e.2)) : signs d = signs e := by
  rw [signs, signs, sgn_congr h, sgn_congr h']

lemma signs_mul_self (d : ℤ × ℤ) : signs d * signs d = 1 := by
  rw [← signs_add, signs, Prod.fst_add, Prod.snd_add, sgn_of_even ⟨d.1, rfl⟩,
    sgn_of_even ⟨d.2, rfl⟩, one_mul]

lemma isStable_signs (e : ℤ × ℤ) : IsStableMap g 0 (signs e) :=
  (isStable_sgn false e.1).mul (zero_add 0) (isStable_sgn true e.2)

lemma htp_signs_comm (e : ℤ × ℤ) (h : IsStableMap g d F) : Htp g d (F * signs e) (signs e * F) := by
  have h1 := (htp_sgn_comm false e.1 h).mul (add_zero d) (isStable_sgn true e.2).refl
  have h2 := (isStable_sgn (g := g) false e.1).refl.mul (zero_add d) (htp_sgn_comm true e.2 h)
  simp only [mul_assoc] at h1 h2
  simpa only [signs, mul_assoc] using h1.trans h2

/-- Suspension of a stable map by `P.1 + P.2 σ`. -/
theorem htp_tail (h : IsStableMap g d F) (P : ℕ × ℕ) :
    Htp g d (tail P F) (F * signs (P.1 * d.1, P.2 * d.2)) := by
  have step (b : Bool) (Q : ℕ × ℕ) (hQ : Htp g d (tail Q F) (F * signs (Q.1 * d.1, Q.2 * d.2))) :
      Htp g d (tail (unit b + Q) F) (F * signs ((unit b + Q).1 * d.1, (unit b + Q).2 * d.2)) := by
    rw [tail_add]
    have h1 := htp_suspension (g := g) b (h.tail Q)
    refine (h1.trans (hQ.mul (add_zero d) (isStable_sgn b _).refl)).trans ?_
    have e : signs (Q.1 * d.1, Q.2 * d.2) * sgn b (part b d) =
        signs ((unit b + Q).1 * d.1, (unit b + Q).2 * d.2) := by
      have e1 : sgn b (part b d) = signs ((unit b).1 * d.1, (unit b).2 * d.2) := by
        cases b <;> simp [signs, unit, part, sgn_of_even]
      rw [e1, ← signs_add]
      congr 1
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add] <;> ring
    rw [mul_assoc, e]
    exact (h.mul (add_zero d) (isStable_signs _)).refl
  obtain ⟨p, q⟩ := P
  induction p with
  | zero =>
    induction q with
    | zero =>
      have e : signs (((0, 0) : ℕ × ℕ).1 * d.1, ((0, 0) : ℕ × ℕ).2 * d.2) = 1 := by
        simp [signs, sgn_of_even]
      rw [e, mul_one]
      exact (tail_zero F).symm ▸ h.refl
    | succ q ih =>
      have e : ((0, q + 1) : ℕ × ℕ) = unit true + (0, q) := by ext <;> simp [add_comm, unit]
      rw [e]
      exact step true _ ih
  | succ p ih =>
    have e : ((p + 1, q) : ℕ × ℕ) = unit false + (p, q) := by ext <;> simp [add_comm, unit]
    rw [e]
    exact step false _ ih

/-- Graded commutativity: stable maps commute up to homotopy and up to reflections. -/
theorem htp_comm (hF : IsStableMap g d F) (hG : IsStableMap g e G) :
    Htp g (d + e) (F * G) (G * F * signs (d.1 * e.1, d.2 * e.2)) := by
  obtain ⟨P, N, ⟨h1, h2⟩, hP⟩ := hF.level
  have k1 := hF.refl.mul rfl (htp_tail hG P)
  have k2 := (htp_tail hG N).mul (add_comm e d) hF.refl
  rw [hP ()] at k1
  have k3 := (k1.symm.trans k2).mul (add_zero _)
    (isStable_signs (g := g) (P.1 * e.1, P.2 * e.2)).refl
  have k4 := (hG.refl.mul (add_comm e d) (htp_signs_comm (N.1 * e.1, N.2 * e.2) hF).symm).mul
    (add_zero _) (isStable_signs (g := g) (P.1 * e.1, P.2 * e.2)).refl
  rw [← mul_assoc F, mul_assoc (F * G), signs_mul_self, mul_one, mul_assoc G] at k3
  refine k3.trans (k4.trans ?_)
  rw [← mul_assoc, mul_assoc (G * F), ← signs_add]
  have e : signs ((N.1 * e.1, N.2 * e.2) + (P.1 * e.1, P.2 * e.2)) =
      signs (d.1 * e.1, d.2 * e.2) :=
    signs_congr ⟨(N.1 + d.1) * e.1, by simp only [Prod.fst_add]; rw [h1]; ring⟩
      ⟨(N.2 + d.2) * e.2, by simp only [Prod.snd_add]; rw [h2]; ring⟩
  rw [e]
  exact ((hG.mul (add_comm _ _) hF).mul (add_zero _) (isStable_signs _)).refl

end ComplementaryLemmas.EquivariantStems
