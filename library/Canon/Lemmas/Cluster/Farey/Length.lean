/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.Cusp

/-!
# Lengths of pairs of tagged cusps

The length of a pair of tagged cusps is the absolute value, read off the integer model, of the
determinant of their vectors times the variable of the base dart; it is positive when the cusps
are at different places.  Changing the representatives of the cusps, or moving both by a deck
transformation, multiplies it by a monomial in the coefficients.  Lengths satisfy the Plücker
relation of every crossing quadruple, and the product of the lengths from a cusp to a puncture,
plain and notched, is a monomial times the length of the loop around it.

## Main definitions

* `Cluster.Farey.Chart.length`, `intLength`: the length and its value at `x = y = 1`.
* `Cluster.Farey.Chart.SameTagged`: two words name the same tagged cusp.
* `Cluster.Farey.Chart.Crosses`: the pair `p r` crosses the pair `q s`.

## Main results

* `Cluster.Farey.Chart.SameTagged.exists_vec_eq`: representatives do not matter.
* `Cluster.Farey.Chart.length_plucker`, `exists_length_mul_length_notched`.
-/

namespace Cluster.Farey

/-- The sign of an integer, as an element of a ring, is one, minus one or zero, multiplicatively. -/
theorem sign_cast_mul (L : Type*) [Field L] (a b : ℤ) :
    ((a * b).sign : L) = (a.sign : L) * (b.sign : L) := by
  rw [Int.sign_mul, Int.cast_mul]

namespace Chart

variable {D L : Type*} [Field L] (C : Chart D L)

/-- The determinant of two tagged cusps times the variable of the base dart. -/
noncomputable def signedLength (d : D) (p q : Tagged) : L :=
  C.x d * det₂ (C.vec d p) (C.vec d q)

/-- The determinant of the integer vectors of two tagged cusps. -/
noncomputable def intLength (d : D) (p q : Tagged) : ℤ :=
  det₂ (C.intVec d p) (C.intVec d q)

/-- The length of a pair of tagged cusps: their determinant times the variable of the base dart,
with the sign of the integer determinant. -/
noncomputable def length (d : D) (p q : Tagged) : L :=
  ((C.intLength d p q).sign : L) * C.signedLength d p q

/-- The length is symmetric. -/
theorem length_comm (d : D) (p q : Tagged) : C.length d q p = C.length d p q := by
  simp only [length, intLength, signedLength]
  rw [det₂_swap (C.intVec d p), det₂_swap (C.vec d p), Int.sign_neg]
  push_cast
  ring

/-- The absolute integer determinant is symmetric. -/
theorem natAbs_intLength_comm (d : D) (p q : Tagged) :
    (C.intLength d q p).natAbs = (C.intLength d p q).natAbs := by
  rw [intLength, intLength, det₂_swap, Int.natAbs_neg]

/-- Cusps at different places have nonzero integer determinant. -/
theorem intLength_ne_zero [Finite D] {d : D} {p q : Tagged} (h : Apart p q) :
    C.intLength d p q ≠ 0 := by
  rw [intLength, C.intVec_eq, C.intVec_eq]
  intro h0
  apply h
  have : C.mult d p * C.mult d q * det₂ (actInt p.word (0, 1)) (actInt q.word (0, 1)) = 0 := by
    simp only [det₂] at h0 ⊢
    linear_combination h0
  simpa [(C.mult_pos d p).ne', (C.mult_pos d q).ne'] using this

/-- The signed length agrees with the integer length. -/
theorem agree_signedLength [Finite D] {d : D} {p q : Tagged} (h : Apart p q) :
    Agree C.pos (C.signedLength d p q) (C.intLength d p q) :=
  (C.agree_det₂_vec d p q h).mul_mem_left (C.x_mem d) (C.value_x d)

/-- The length of two cusps at different places is positive. -/
theorem length_mem [Finite D] {d : D} {p q : Tagged} (h : Apart p q) : C.length d p q ∈ C.pos :=
  ((C.agree_signedLength h).sign_mul_mem (C.intLength_ne_zero h)).1

/-- The value of a length at `x = y = 1` is the absolute integer determinant. -/
theorem value_length [Finite D] {d : D} {p q : Tagged} (h : Apart p q) :
    C.pos.value (C.length d p q) = (C.intLength d p q).natAbs :=
  ((C.agree_signedLength h).sign_mul_mem (C.intLength_ne_zero h)).2

section Step

/-- Powers of a word commute with it. -/
theorem wordPow_comm (w : List Move) (n : ℕ) : wordPow w n ++ w = w ++ wordPow w n := by
  induction n with
  | zero => simp [wordPow]
  | succ n ih => simp [wordPow, List.append_assoc, ih]

/-- The number of corners around a cusp does not depend on the corner. -/
theorem period_dest_turn [Finite D] (e : D) : C.period (C.dest e (turn false)) = C.period e := by
  refine Function.minimalPeriod_apply ?_
  exact Function.minimalPeriod_pos_iff_mem_periodicPts.1 (C.period_pos e)

/-- The vector of a tagged end of the frame, in that frame. -/
noncomputable def endVec (e : D) (b : Bool) : L × L :=
  if b then C.notchVec e else (0, 1)

/-- The vector of a tagged cusp through its end vector. -/
theorem vec_eq (d : D) (p : Tagged) :
    C.vec d p = C.act d p.word (C.endVec (C.dest d p.word) p.notched) :=
  rfl

/-- One turn around a cusp multiplies its tagged vectors by minus a monomial. -/
theorem exists_act_turn_endVec [Finite D] (e : D) (b : Bool) :
    ∃ m ∈ C.mono, C.act e (turn false) (C.endVec (C.dest e (turn false)) b) =
      (-m * (C.endVec e b).1, -m * (C.endVec e b).2) := by
  cases b with
  | false => exact ⟨1, C.mono.one_mem, by simp [endVec, act_turn_false]⟩
  | true =>
    refine ⟨C.y (C.rot e), C.y_mem _, ?_⟩
    set e' := C.dest e (turn false) with he'
    have key : C.act e (wordPow (turn false) (C.period e)) (C.act e (turn false) (1, 0)) =
        C.act e (turn false) (C.act e' (wordPow (turn false) (C.period e')) (1, 0)) := by
      have h1 := C.act_append e (wordPow (turn false) (C.period e)) (turn false) (1, 0)
      rw [C.dest_wordPow_period] at h1
      rw [he', C.period_dest_turn, ← h1, wordPow_comm, act_append]
    rw [act_circuit, act_circuit, act_turn_false, act_turn_false, he', C.period_dest_turn] at key
    have k1 := congrArg Prod.fst key
    have k2 := congrArg Prod.snd key
    simp only [mul_one, add_zero, neg_zero, zero_add] at k1 k2
    have hs : ((-1 : L) ^ C.period e) ≠ 0 := pow_ne_zero _ (by simp)
    have ha0 : C.cornerA e * C.y (C.rot e) ≠ 0 :=
      mul_ne_zero (C.pos.ne_zero (C.cornerA_mem e).1) (C.mono_ne_zero (C.y_mem _))
    have hA : (C.circuit e').1 = (C.circuit e).1 := by
      refine mul_left_cancel₀ (mul_ne_zero hs ha0) ?_
      rw [he']
      linear_combination k1
    have hB : (C.circuit e).2 * (C.cornerA e * C.y (C.rot e)) =
        (C.circuit e').2 + C.cornerB e * C.y (C.rot e) * (1 - (C.circuit e).1) := by
      rw [← hA]
      refine mul_left_cancel₀ hs ?_
      rw [he']
      linear_combination -k2
    have hx : C.x e' = C.x (C.rot e) := by
      rw [he']
      exact C.x_glue _
    have h1 := C.x_ne_zero e
    have h2 := C.x_ne_zero (C.rot e)
    rw [endVec, endVec, if_pos rfl, if_pos rfl, notchVec, notchVec, act_turn_false, hx]
    simp only [hA, cornerA, cornerB] at hB ⊢
    ext
    · field_simp
    · field_simp at hB ⊢
      linear_combination -hB

end Step

/-- Two words name the same tagged cusp. -/
def SameTagged (p q : Tagged) : Prop :=
  det₂ (actInt p.word (0, 1)) (actInt q.word (0, 1)) = 0 ∧ p.notched = q.notched

/-- Turns around a cusp and back multiply its tagged vectors by monomials up to sign. -/
theorem exists_act_wordPow_endVec [Finite D] (e : D) (b : Bool) (n : ℕ) :
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ C.mono,
        C.act e (wordPow (turn false) n) (C.endVec (C.dest e (wordPow (turn false) n)) b) =
          ((ε : L) * m * (C.endVec e b).1, (ε : L) * m * (C.endVec e b).2) ∧
        C.period (C.dest e (wordPow (turn false) n)) = C.period e ∧
        actInt (wordPow (turn false) n) (0, 1) = (0, ε)) ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ C.mono,
        C.act e (wordPow [.glue, .rot, .rot] n)
            (C.endVec (C.dest e (wordPow [.glue, .rot, .rot] n)) b) =
          ((ε : L) * m * (C.endVec e b).1, (ε : L) * m * (C.endVec e b).2) ∧
        C.period (C.dest e (wordPow [.glue, .rot, .rot] n)) = C.period e ∧
        actInt (wordPow [.glue, .rot, .rot] n) (0, 1) = (0, ε) := by
  induction n generalizing e with
  | zero =>
    refine ⟨⟨1, Or.inl rfl, 1, C.mono.one_mem, ?_⟩, ⟨1, Or.inl rfl, 1, C.mono.one_mem, ?_⟩⟩ <;>
      simp [wordPow, act, dest, actInt]
  | succ n ih =>
    constructor
    · obtain ⟨ε, hε, m, hm, h, hp, hi⟩ := (ih (C.dest e (turn false))).1
      obtain ⟨m', hm', h'⟩ := C.exists_act_turn_endVec e b
      refine ⟨-ε, by rcases hε with rfl | rfl <;> simp, m * m', C.mono.mul_mem hm hm', ?_, ?_, ?_⟩
      · rw [wordPow, act_append, dest_append, h, act_smul, h']
        ext <;> push_cast <;> ring
      · rw [wordPow, dest_append, hp, C.period_dest_turn]
      · rw [wordPow, actInt_append, hi, actInt_turn_false]
        simp
    · set f := C.dest e [.glue, .rot, .rot] with hf
      obtain ⟨ε, hε, m, hm, h, hp, hi⟩ := (ih f).2
      have hback : C.dest f (turn false) = e := by
        simp [hf, turn, dest, C.rot_rot_rot, C.glue_glue]
      obtain ⟨m', hm', h'⟩ := C.exists_act_turn_endVec f b
      rw [hback] at h'
      have hs : C.Sim e ([.glue, .rot, .rot] ++ turn false) [] :=
        ((Sim.append_left [.glue] ((C.sim_rot_rot_rot (C.glue e)).append_right [.glue]) :
          C.Sim e _ ([.glue] ++ ([] ++ [.glue]))).trans (C.sim_glue_glue e))
      obtain ⟨-, η, hη, k, hk, ha, hai⟩ := hs
      have hη1 : η = 1 := by
        have := congrArg Prod.snd (hai (0, 1))
        simp [turn, actInt] at this
        omega
      subst hη1
      have ha' := ha (C.endVec e b)
      rw [act_append, ← hf, h'] at ha'
      simp only [act] at ha'
      have hm'0 := C.mono_ne_zero hm'
      have hval : C.act e [.glue, .rot, .rot] (C.endVec f b) =
          (-(k / m') * (C.endVec e b).1, -(k / m') * (C.endVec e b).2) := by
        obtain ⟨a1, a2⟩ := Prod.ext_iff.1 ha'
        simp only at a1 a2
        ext
        · simp only [act]
          field_simp
          push_cast at a1
          linear_combination -a1
        · simp only [act]
          field_simp
          push_cast at a2
          linear_combination -a2
      refine ⟨-ε, by rcases hε with rfl | rfl <;> simp, m * (k / m'),
        C.mono.mul_mem hm (by rw [div_eq_mul_inv]; exact C.mono.mul_mem hk (C.mono_inv hm')),
        ?_, ?_, ?_⟩
      · rw [wordPow, act_append, dest_append, ← hf, h, act_smul, hval]
        ext <;> push_cast <;> ring
      · rw [wordPow, dest_append, ← hf, hp, ← C.period_dest_turn f, hback]
      · rw [wordPow, actInt_append, hi]
        simp [actInt]

/-- Two words for the same tagged cusp: their vectors differ by a monomial and a sign, the same
sign as for the integer vectors, and the multiplicities agree. -/
theorem SameTagged.exists_vec_eq {C : Chart D L} [Finite D] (d : D) {p q : Tagged}
    (h : SameTagged p q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ C.mono,
      C.vec d q = ((ε : L) * m * (C.vec d p).1, (ε : L) * m * (C.vec d p).2) ∧
      C.intVec d q = (ε * (C.intVec d p).1, ε * (C.intVec d p).2) := by
  obtain ⟨h, hb⟩ := h
  set z := wordInv p.word ++ q.word with hz
  obtain ⟨hd, η, hη, k, hk, ha, hi⟩ : C.Sim d q.word (p.word ++ z) := by
    simpa [hz] using ((C.sim_append_wordInv d p.word).append_right q.word).symm
  have h0 : (actInt z (0, 1)).1 = 0 := by
    rw [hi, actInt_append] at h
    have h' := det₂_actInt p.word (0, 1) (actInt z (0, 1))
    simp only [det₂] at h h'
    rcases hη with rfl | rfl <;> linarith
  set e := C.dest d p.word with he
  obtain ⟨z', hz', hsim⟩ : ∃ z', C.Sim e z z' ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ C.mono,
        C.act e z' (C.endVec (C.dest e z') p.notched) =
          ((ε : L) * m * (C.endVec e p.notched).1, (ε : L) * m * (C.endVec e p.notched).2) ∧
        C.period (C.dest e z') = C.period e ∧ actInt z' (0, 1) = (0, ε) := by
    obtain ⟨n, hn | hn⟩ := C.exists_sim_of_actInt_fst_eq_zero e z h0
    · exact ⟨_, by rwa [flatten_replicate] at hn, (C.exists_act_wordPow_endVec e p.notched n).1⟩
    · exact ⟨_, by rwa [flatten_replicate] at hn, (C.exists_act_wordPow_endVec e p.notched n).2⟩
  obtain ⟨hzd, ν, hν, l, hl, hza, hzi⟩ := hz'
  obtain ⟨ε, hε, m, hm, hv, hp, hi'⟩ := hsim
  have hend : C.dest d q.word = C.dest e z' := by rw [hd, dest_append, ← he, hzd]
  refine ⟨η * ν * ε, ?_, k * l * m, C.mono.mul_mem (C.mono.mul_mem hk hl) hm, ?_, ?_⟩
  · rcases hη with rfl | rfl <;> rcases hν with rfl | rfl <;> rcases hε with rfl | rfl <;> simp
  · rw [vec_eq, vec_eq, ha, act_append, ← he, ← hb, hend, hza, hv]
    simp only [← mul_assoc, act_smul]
    ext <;> push_cast <;> ring
  · have hm' : C.mult d q = C.mult d p := by
      rw [mult, mult, hend, hp, hb, ← he]
    rw [C.intVec_eq, C.intVec_eq, hm', hi, actInt_append, hzi, hi']
    have hl := actInt_linear p.word (ν * ε) 0 (0, 1) (0, 1)
    simp only [zero_mul, add_zero, mul_zero, mul_one] at hl
    simp only [mul_zero]
    rw [hl]
    ext <;> ring

/-- Renaming one cusp of a pair multiplies the length by a monomial and keeps the absolute
integer determinant. -/
theorem SameTagged.exists_length_eq {C : Chart D L} [Finite D] (d : D) {p p' : Tagged}
    (hp : SameTagged p p') :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ C.mono, ∀ q, C.length d p' q = m * C.length d p q ∧
      C.intLength d p' q = ε * C.intLength d p q := by
  obtain ⟨ε, hε, m, hm, hv, hi⟩ := hp.exists_vec_eq (C := C) d
  refine ⟨ε, hε, m, hm, fun q => ?_⟩
  have h1 : C.intLength d p' q = ε * C.intLength d p q := by
    simp only [intLength, hi, det₂]
    ring
  refine ⟨?_, h1⟩
  simp only [length, signedLength, h1, sign_cast_mul]
  simp only [hv, det₂]
  rcases hε with rfl | rfl <;> simp <;> ring

/-- A deck transformation, a word that returns to the base dart, applied to a cusp. -/
def translate (γ : List Move) (p : Tagged) : Tagged where
  word := γ ++ p.word
  notched := p.notched

/-- A deck transformation multiplies lengths by its weight, a monomial, and keeps integer
determinants. -/
theorem length_translate [Finite D] (d : D) {γ : List Move} (hγ : C.dest d γ = d) (p q : Tagged) :
    C.length d (translate γ p) (translate γ q) = C.weight d γ * C.length d p q ∧
      C.intLength d (translate γ p) (translate γ q) = C.intLength d p q := by
  have hv : ∀ r, C.vec d (translate γ r) = C.act d γ (C.vec d r) := fun r => by
    rw [vec_eq, vec_eq, translate, dest_append, hγ, act_append, hγ]
  have hm : ∀ r, C.mult d (translate γ r) = C.mult d r := fun r => by
    rw [mult, mult, translate, dest_append, hγ]
  have hi : C.intLength d (translate γ p) (translate γ q) = C.intLength d p q := by
    simp only [intLength, intVec, hm]
    simp only [translate, actInt_append, det₂_actInt]
  refine ⟨?_, hi⟩
  simp only [length, hi, signedLength, hv, C.det₂_act, hγ, div_self (C.x_ne_zero d)]
  ring

/-- The length of the two ends of a lifted edge is the variable of the edge times a monomial, and
its integer determinant is a unit. -/
theorem exists_length_side (d : D) (w : List Move) :
    (∃ m ∈ C.mono, C.length d ⟨w ++ [.glue], false⟩ ⟨w, false⟩ = m * C.x (C.dest d w)) ∧
      (C.intLength d ⟨w ++ [.glue], false⟩ ⟨w, false⟩).natAbs = 1 := by
  have hi : C.intLength d ⟨w ++ [.glue], false⟩ ⟨w, false⟩ = -1 := by
    rw [intLength, intVec, intVec, mult, mult]
    simp only [Bool.false_eq_true, if_false]
    rw [actInt_append, det₂_actInt]
    simp [actInt, det₂]
  refine ⟨⟨C.weight d w, C.weight_mem d w, ?_⟩, by simp [hi]⟩
  have hx := C.x_ne_zero d
  rw [length, hi, signedLength, vec_eq, vec_eq]
  simp only [endVec, Bool.false_eq_true, if_false]
  rw [act_append, C.det₂_act]
  simp [act, det₂]
  field_simp

/-- The pair `p r` crosses the pair `q s`: the four cusps are at different places and the
integer determinants of opposite sides multiply with the sign of the diagonals. -/
def Crosses (d : D) (p q r s : Tagged) : Prop :=
  0 < C.intLength d p q * C.intLength d r s * (C.intLength d p r * C.intLength d q s) ∧
    0 < C.intLength d p s * C.intLength d q r * (C.intLength d p r * C.intLength d q s)

/-- The Plücker relation for crossing pairs. -/
theorem length_plucker {d : D} {p q r s : Tagged} (h : C.Crosses d p q r s) :
    C.length d p r * C.length d q s =
      C.length d p q * C.length d r s + C.length d p s * C.length d q r := by
  obtain ⟨h1, h2⟩ := h
  have key := det₂_plucker (C.vec d p) (C.vec d q) (C.vec d r) (C.vec d s)
  have hsgn : ∀ a b : ℤ, 0 < a * b → ((a.sign : L)) = (b.sign : L) := fun a b hab => by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Int.sign_eq_one_of_pos ha, Int.sign_eq_one_of_pos hb]
    · rw [Int.sign_eq_neg_one_of_neg ha, Int.sign_eq_neg_one_of_neg hb]
  have e1 := hsgn _ _ h1
  have e2 := hsgn _ _ h2
  rw [sign_cast_mul, sign_cast_mul] at e1 e2
  simp only [length, signedLength]
  linear_combination ((C.intLength d p r).sign : L) * (C.intLength d q s).sign * C.x d ^ 2 * key -
    C.x d ^ 2 * det₂ (C.vec d p) (C.vec d q) * det₂ (C.vec d r) (C.vec d s) * e1 -
    C.x d ^ 2 * det₂ (C.vec d p) (C.vec d s) * det₂ (C.vec d q) (C.vec d r) * e2

/-- The Plücker relation of the absolute integer determinants of crossing pairs. -/
theorem natAbs_plucker {d : D} {p q r s : Tagged} (h : C.Crosses d p q r s) :
    (C.intLength d p r).natAbs * (C.intLength d q s).natAbs =
      (C.intLength d p q).natAbs * (C.intLength d r s).natAbs +
        (C.intLength d p s).natAbs * (C.intLength d q r).natAbs := by
  obtain ⟨h1, h2⟩ := h
  have key : C.intLength d p r * C.intLength d q s =
      C.intLength d p q * C.intLength d r s + C.intLength d p s * C.intLength d q r :=
    det₂_plucker _ _ _ _
  rw [← Int.natAbs_mul, ← Int.natAbs_mul, ← Int.natAbs_mul, key]
  rw [key] at h1 h2
  generalize C.intLength d p q * C.intLength d r s = a at *
  generalize C.intLength d p s * C.intLength d q r = b at *
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> omega

/-- One circuit around the puncture at the end of `w`. -/
noncomputable def around (d : D) (w : List Move) : List Move :=
  w ++ wordPow (turn false) (C.period (C.dest d w)) ++ wordInv w

/-- The plain length to a puncture times the notched one is a monomial times the length of the
loop around the puncture. -/
theorem exists_length_mul_length_notched [Finite D] (d : D) (w : List Move) (p : Tagged)
    (h : Apart p ⟨w, false⟩) :
    (∃ m ∈ C.mono, C.length d p ⟨w, false⟩ * C.length d p ⟨w, true⟩ =
        m * C.length d p (translate (C.around d w) p)) ∧
      (C.intLength d p ⟨w, false⟩).natAbs * (C.intLength d p ⟨w, true⟩).natAbs =
        (C.intLength d p (translate (C.around d w) p)).natAbs := by
  set e := C.dest d w with he
  set n := C.period e with hn
  set z := wordInv w ++ p.word with hz
  obtain ⟨had, η, hη, k, hk, hav, hai⟩ : C.Sim d p.word (w ++ z) := by
    simpa [hz] using ((C.sim_append_wordInv d w).append_right p.word).symm
  set E := C.endVec (C.dest d p.word) p.notched with hE
  set μ := C.mult d p with hμ
  -- the loop translate of `p` in the frame of the puncture
  have htr : C.vec d (translate (C.around d w) p) =
      C.act d w (C.act e (wordPow (turn false) n) (C.act e z E)) := by
    have hd' : C.dest d ((translate (C.around d w) p).word) = C.dest d p.word := by
      simp only [translate, around, ← he, ← hn, List.append_assoc, ← hz, dest_append]
      rw [hn, C.dest_wordPow_period, had, hz]
      simp only [dest_append, ← he]
    rw [vec_eq, hd', show (translate (C.around d w) p).notched = p.notched from rfl, ← hE]
    simp only [translate, around, ← he, ← hn, List.append_assoc, ← hz]
    rw [act_append, ← he, act_append, hn, C.dest_wordPow_period]
  have htri : C.intVec d (translate (C.around d w) p) =
      actInt w (actInt (wordPow (turn false) n) (actInt z (0, μ))) := by
    have hd' : C.dest d ((translate (C.around d w) p).word) = C.dest d p.word := by
      simp only [translate, around, ← he, ← hn, List.append_assoc, ← hz, dest_append]
      rw [hn, C.dest_wordPow_period, had, hz]
      simp only [dest_append, ← he]
    rw [intVec, show C.mult d (translate (C.around d w) p) = μ by rw [hμ, mult, mult, hd']; rfl]
    simp [translate, around, actInt_append, hz, hn, he]
  have hA : C.vec d p =
      ((η : L) * k * (C.act d w (C.act e z E)).1,
        (η : L) * k * (C.act d w (C.act e z E)).2) := by
    rw [vec_eq, ← hE, hav, act_append]
  have hAi : C.intVec d p =
      (η * (actInt w (actInt z (0, μ))).1, η * (actInt w (actInt z (0, μ))).2) := by
    simp [intVec, hai, actInt_append, ← hμ]
  have hW : ∀ u v, det₂ (C.act d w u) (C.act d w v) = C.x e / C.x d * C.weight d w * det₂ u v :=
    C.det₂_act d w
  have hsmul : ∀ (u v : L × L), det₂ ((η : L) * k * u.1, (η : L) * k * u.2) v =
      (η : L) * k * det₂ u v := fun u v => by simp only [det₂]; ring
  have hsmuli : ∀ (u v : ℤ × ℤ), det₂ (η * u.1, η * u.2) v = η * det₂ u v := fun u v => by
    simp only [det₂]; ring
  set A := C.act e z E with hAdef
  set i := (actInt z (0, μ)).1 with hidef
  have hi1 : C.intLength d p ⟨w, false⟩ = η * i := by
    rw [intLength, hAi, hsmuli, intVec, mult, if_neg (by simp), det₂_actInt]
    simp [det₂, hidef]
  have hi2 : C.intLength d p ⟨w, true⟩ = η * i * n := by
    rw [intLength, hAi, hsmuli, intVec, mult, if_pos rfl, det₂_actInt, ← he, ← hn]
    simp [det₂, hidef]
    ring
  have hi3 : C.intLength d p (translate (C.around d w) p) =
      -(η * (-1) ^ n * (i * i * n)) := by
    rw [intLength, hAi, htri, hsmuli, det₂_actInt, actInt_wordPow_turn]
    simp [det₂, hidef]
    ring
  have hi0 : i ≠ 0 := by
    intro h0
    exact C.intLength_ne_zero h (hi1.trans (by rw [h0, mul_zero]))
  have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast C.period_pos e
  have key : C.signedLength d p ⟨w, false⟩ * C.signedLength d p ⟨w, true⟩ =
      -((-1 : L) ^ n * (η : L) * k * C.weight d w) *
        C.signedLength d p (translate (C.around d w) p) := by
    simp only [signedLength, htr, hA, hsmul]
    simp only [vec_eq, endVec, if_true, Bool.false_eq_true, if_false, ← he, hW]
    rw [hn, act_circuit, notchVec]
    have hx := C.x_ne_zero d
    have hxe := C.x_ne_zero e
    have hs2 : ((-1 : L) ^ C.period e) * (-1) ^ C.period e = 1 := by rw [← mul_pow]; simp
    simp only [det₂]
    field_simp
    linear_combination ((η : L) ^ 2 * k ^ 2 * C.weight d w ^ 2 * A.1 *
      (A.1 * (C.circuit e).2 + A.2 - A.2 * (C.circuit e).1)) * hs2
  refine ⟨⟨C.weight d w * k, C.mono.mul_mem (C.weight_mem d w) hk, ?_⟩, ?_⟩
  · simp only [length, hi1, hi2, hi3]
    rw [mul_mul_mul_comm, key]
    have s1 : ((η * i).sign : L) * ((η * i * (n : ℤ)).sign : L) = 1 := by
      rw [← sign_cast_mul, Int.sign_eq_one_of_pos, Int.cast_one]
      have hii : 0 < η * i * (η * i) := by
        rcases hη with rfl | rfl <;> nlinarith [mul_self_pos.2 hi0]
      nlinarith [mul_pos hii hn0]
    have hu : ∀ u : ℤ, u = 1 ∨ u = -1 → u.sign = u := by rintro u (rfl | rfl) <;> rfl
    have hpow : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := neg_one_pow_eq_or ℤ n
    have s3 : ((-(η * (-1) ^ n * (i * i * (n : ℤ)))).sign : L) = -((η : L) * (-1) ^ n) := by
      rw [Int.sign_neg, Int.sign_mul, Int.sign_mul,
        Int.sign_eq_one_of_pos (mul_pos (mul_self_pos.2 hi0) hn0), hu η hη, hu _ hpow]
      push_cast
      ring
    rw [s1, s3]
    ring
  · rw [hi1, hi2, hi3]
    simp [Int.natAbs_mul, Int.natAbs_pow]
    rcases hη with rfl | rfl <;> simp [mul_assoc]

/-- A circuit around a puncture returns to the base dart. -/
theorem dest_around (d : D) (w : List Move) : C.dest d (C.around d w) = d := by
  rw [around, dest_append, dest_append, C.dest_wordPow_period, ← dest_append]
  exact (C.sim_append_wordInv d w).1

/-- The circuit around a puncture moves a cusp along the rays from the puncture: it multiplies
the plain and the notched length to it by monomials whose product is the multiplier of the deck
transformation. -/
theorem exists_length_translate_around [Finite D] (d : D) (w : List Move) :
    ∃ m₀ ∈ C.mono, ∃ m₁ ∈ C.mono, m₀ * m₁ = C.weight d (C.around d w) ∧
      ∀ x, C.length d ⟨w, false⟩ (translate (C.around d w) x) = m₀ * C.length d ⟨w, false⟩ x ∧
        C.length d ⟨w, true⟩ (translate (C.around d w) x) = m₁ * C.length d ⟨w, true⟩ x := by
  set e := C.dest d w with he
  set n := C.period e with hn
  set γ := C.around d w with hγdef
  have hγ : C.dest d γ = d := C.dest_around d w
  obtain ⟨-, η, hη, k, hk, ha, hai⟩ := C.sim_append_wordInv d w
  have hk0 := C.mono_ne_zero hk
  have hη0 : (η : L) ≠ 0 := by rcases hη with rfl | rfl <;> simp
  have hηi : η ≠ 0 := by rcases hη with rfl | rfl <;> simp
  have hs2 : ((-1 : L) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hs0 : ((-1 : L) ^ n) ≠ 0 := pow_ne_zero _ (by simp)
  have hx := C.x_ne_zero d
  have hW0 : C.x e / C.x d * C.weight d w ≠ 0 :=
    mul_ne_zero (div_ne_zero (C.x_ne_zero e) hx) (C.mono_ne_zero (C.weight_mem d w))
  have hinj : ∀ u v, C.act d w u = C.act d w v → u = v := by
    intro u v huv
    have key : ∀ t, det₂ u t = det₂ v t := fun t => by
      have := C.det₂_act d w u t
      rw [huv, C.det₂_act] at this
      exact (mul_left_cancel₀ hW0 this).symm
    have h1 := key (0, 1)
    have h2 := key (1, 0)
    simp only [det₂] at h1 h2
    exact Prod.ext (by linear_combination h1) (by linear_combination -h2)
  have hinji : ∀ u v, actInt w u = actInt w v → u = v := by
    intro u v huv
    have h1 := det₂_actInt w u (0, 1)
    have h2 := det₂_actInt w u (1, 0)
    rw [huv, det₂_actInt] at h1 h2
    simp only [det₂] at h1 h2
    exact Prod.ext (by linear_combination -h1) (by linear_combination h2)
  -- the circuit on the frame of the puncture
  have hback : ∀ u, C.act d γ (C.act d w u) =
      ((η : L) * k * (C.act d w (C.act e (wordPow (turn false) n) u)).1,
        (η : L) * k * (C.act d w (C.act e (wordPow (turn false) n) u)).2) := by
    intro u
    have h1 : C.act e (wordInv w) (C.act d w u) = ((η : L) * k * u.1, (η : L) * k * u.2) := by
      refine hinj _ _ ?_
      have := ha (C.act d w u)
      rw [act_append, ← he] at this
      rw [this, act_smul]
      rfl
    rw [hγdef, around, ← he, ← hn, act_append, act_append, dest_append, ← he, hn,
      C.dest_wordPow_period, h1, act_smul, act_smul]
  have hbacki : ∀ u, actInt γ (actInt w u) =
      (η * (actInt w (actInt (wordPow (turn false) n) u)).1,
        η * (actInt w (actInt (wordPow (turn false) n) u)).2) := by
    intro u
    have h1 : actInt (wordInv w) (actInt w u) = (η * u.1, η * u.2) := by
      refine hinji _ _ ?_
      have hl := actInt_linear w η 0 u u
      simp only [zero_mul, add_zero] at hl
      have := hai (actInt w u)
      rw [actInt_append] at this
      rw [this, hl]
      rfl
    have hl2 := actInt_linear (w ++ wordPow (turn false) n) η 0 u u
    simp only [zero_mul, add_zero, actInt_append] at hl2
    rw [hγdef, around, ← he, ← hn, actInt_append, actInt_append, h1, hl2]
  -- the two eigenvectors
  have hA0 : (C.circuit e).1 ≠ 0 := C.mono_ne_zero (C.circuit_fst_mem e)
  have hend : ∀ b, C.act e (wordPow (turn false) n) (C.endVec e b) =
      ((-1 : L) ^ n * (if b then (C.circuit e).1 else 1) * (C.endVec e b).1,
        (-1 : L) ^ n * (if b then (C.circuit e).1 else 1) * (C.endVec e b).2) := by
    intro b
    rw [hn, act_circuit]
    cases b
    · simp [endVec]
    · simp only [endVec, notchVec, if_true]
      have := C.x_ne_zero e
      ext <;> field_simp
      ring
  have hW : C.weight d γ ∈ C.mono := C.weight_mem d γ
  have hmem : ∀ b : Bool, C.weight d γ / (k * if b then (C.circuit e).1 else 1) ∈ C.mono := by
    intro b
    rw [div_eq_mul_inv]
    refine C.mono.mul_mem hW (C.mono_inv (C.mono.mul_mem hk ?_))
    cases b
    · exact C.mono.one_mem
    · exact C.circuit_fst_mem e
  have hlen : ∀ b x, C.length d ⟨w, b⟩ (translate γ x) =
      C.weight d γ / (k * if b then (C.circuit e).1 else 1) * C.length d ⟨w, b⟩ x := by
    intro b x
    have hvec : ∀ r, C.vec d (translate γ r) = C.act d γ (C.vec d r) := fun r => by
      rw [vec_eq, vec_eq, translate, dest_append, hγ, act_append, hγ]
    have hveci : C.intVec d (translate γ x) = actInt γ (C.intVec d x) := by
      simp only [intVec, mult, translate, dest_append, hγ, actInt_append]
    have hp : C.act d γ (C.vec d ⟨w, b⟩) =
        ((η : L) * k * ((-1 : L) ^ n * if b then (C.circuit e).1 else 1) * (C.vec d ⟨w, b⟩).1,
          (η : L) * k * ((-1 : L) ^ n * if b then (C.circuit e).1 else 1) *
            (C.vec d ⟨w, b⟩).2) := by
      rw [vec_eq]
      simp only [← he]
      rw [hback, hend, act_smul]
      ext <;> simp only <;> ring
    have hpi : actInt γ (C.intVec d ⟨w, b⟩) =
        (η * (-1) ^ n * (C.intVec d ⟨w, b⟩).1, η * (-1) ^ n * (C.intVec d ⟨w, b⟩).2) := by
      simp only [intVec]
      rw [hbacki, actInt_wordPow_turn]
      have hl := actInt_linear w ((-1) ^ n) 0 (0, C.mult d ⟨w, b⟩) (0, 1)
      simp only [zero_mul, add_zero, mul_zero] at hl ⊢
      simp only [zero_add]
      rw [hl]
      ext <;> simp only <;> ring
    have hli : C.intLength d ⟨w, b⟩ (translate γ x) =
        η * (-1) ^ n * C.intLength d ⟨w, b⟩ x := by
      have h := det₂_actInt γ (C.intVec d ⟨w, b⟩) (C.intVec d x)
      rw [hpi] at h
      simp only [intLength, hveci]
      simp only [det₂] at h ⊢
      have hp1 : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      have hη2 : η * η = 1 := by rcases hη with rfl | rfl <;> simp
      linear_combination η * (-1) ^ n * h +
        (-(C.intVec d ⟨w, b⟩).1 * (actInt γ (C.intVec d x)).2 +
          (C.intVec d ⟨w, b⟩).2 * (actInt γ (C.intVec d x)).1) * (η * η * hp1 + hη2)
    have h := C.det₂_act d γ (C.vec d ⟨w, b⟩) (C.vec d x)
    rw [hγ, div_self hx, one_mul, hp] at h
    have hsgn : (((η * (-1) ^ n * C.intLength d ⟨w, b⟩ x).sign : ℤ) : L) =
        (η : L) * (-1) ^ n * ((C.intLength d ⟨w, b⟩ x).sign : L) := by
      rcases hη with rfl | rfl <;> rcases Nat.even_or_odd n with hp | hp <;>
        simp [hp.neg_one_pow, Int.sign_neg]
    simp only [length, signedLength, hli, hvec, hsgn]
    simp only [det₂] at h ⊢
    cases b
    · simp only [Bool.false_eq_true, if_false, mul_one] at h ⊢
      field_simp
      linear_combination ((C.intLength d ⟨w, false⟩ x).sign : L) * h
    · simp only [if_true] at h ⊢
      field_simp
      linear_combination ((C.intLength d ⟨w, true⟩ x).sign : L) * h
  refine ⟨_, hmem false, _, hmem true, ?_, fun x => ⟨hlen false x, hlen true x⟩⟩
  have hWA : C.weight d γ = k ^ 2 * (C.circuit e).1 := by
    have h := C.det₂_act d γ (C.act d w (1, 0)) (C.act d w (0, 1))
    rw [hγ, div_self hx, one_mul, hback, hback, hn, act_circuit, act_circuit] at h
    simp only [mul_one, mul_zero, add_zero, zero_add] at h
    have h1 : C.act d w ((-1) ^ C.period e * (C.circuit e).1,
        (-1) ^ C.period e * (C.circuit e).2) = _ :=
      C.act_smul d w ((-1) ^ C.period e) (C.circuit e)
    have h2 : C.act d w (0, (-1) ^ C.period e) =
        ((-1) ^ C.period e * (C.act d w (0, 1)).1, (-1) ^ C.period e * (C.act d w (0, 1)).2) := by
      simpa using C.act_smul d w ((-1) ^ C.period e) (0, 1)
    rw [h1, h2] at h
    have hd := C.det₂_act d w ((C.circuit e).1, (C.circuit e).2) (0, 1)
    have hd' := C.det₂_act d w (1, 0) (0, 1)
    simp only [det₂, Prod.mk.eta] at h hd hd'
    rw [hd'] at h
    simp only [mul_one, mul_zero, sub_zero] at h hd
    have hη2 : (η : L) * η = 1 := by rcases hη with rfl | rfl <;> simp
    have hs2' : ((-1 : L) ^ C.period e) * (-1) ^ C.period e = 1 := hn ▸ hs2
    refine mul_right_cancel₀ hW0 ?_
    linear_combination -h + k ^ 2 * ((-1 : L) ^ C.period e * (-1) ^ C.period e) * (η * η) * hd +
      (k ^ 2 * (C.circuit e).1 * (C.x e / C.x d * C.weight d w)) *
        ((η : L) * η * hs2' + hη2)
  simp only [Bool.false_eq_true, if_false, if_true, mul_one]
  rw [hWA]
  field_simp

end Chart

end Cluster.Farey
