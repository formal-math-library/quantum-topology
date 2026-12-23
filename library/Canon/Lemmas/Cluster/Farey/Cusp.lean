/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.NormalForm
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Fintype.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Tagged cusps and the positivity of their determinants

A cusp of the universal cover is given by a word from the base dart: the cusp at the end of the
lifted dart.  A cusp may be tagged notched; its vector is then the other eigenvector of the
parabolic that turns once around the cusp.  The determinant of the vectors of two tagged cusps
at different places agrees in sign with the determinant of integer vectors, the vector of a
notched cusp being the number of corners around it times that of the plain one.

## Main definitions

* `Cluster.Farey.Tagged`: a word with a tag.
* `Cluster.Farey.Chart.period`: the number of corners around the cusp of a dart.
* `Cluster.Farey.Chart.vec`, `intVec`: the vectors of a tagged cusp, generic and integer.

## Main results

* `Cluster.Farey.Chart.agree_det₂_vec`: positivity for two tagged cusps at different places.
-/

namespace Cluster.Farey

/-- A cusp of the universal cover, given by a word, with a tag plain or notched. -/
structure Tagged where
  /-- A word from the base dart to a dart that ends at the cusp. -/
  word : List Move
  /-- Whether the tag is notched. -/
  notched : Bool

/-- The inverse of a move, up to similarity. -/
def Move.inverse : Move → List Move
  | .rot => [.rot, .rot]
  | .glue => [.glue]

/-- The inverse of a word, up to similarity. -/
def wordInv : List Move → List Move
  | [] => []
  | m :: w => wordInv w ++ m.inverse

/-- A power of a word. -/
def wordPow (w : List Move) : ℕ → List Move
  | 0 => []
  | n + 1 => w ++ wordPow w n

/-- A repeated word is a power of it. -/
theorem flatten_replicate (w : List Move) (n : ℕ) :
    (List.replicate n w).flatten = wordPow w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, wordPow]

/-- The determinant is antisymmetric. -/
theorem det₂_swap {R : Type*} [CommRing R] (v w : R × R) : det₂ w v = -det₂ v w := by
  simp only [det₂]
  ring

/-- The Plücker relation of four vectors of the plane. -/
theorem det₂_plucker {R : Type*} [CommRing R] (a b c e : R × R) :
    det₂ a c * det₂ b e = det₂ a b * det₂ c e + det₂ a e * det₂ b c := by
  simp only [det₂]
  ring

namespace Chart

variable {D L : Type*} [Field L] (C : Chart D L)

/-- A word followed by its inverse is similar to the empty word. -/
theorem sim_append_wordInv (d : D) (w : List Move) : C.Sim d (w ++ wordInv w) [] := by
  induction w generalizing d with
  | nil => exact Sim.refl d _
  | cons m w ih =>
    have h1 : C.Sim d ([m] ++ (w ++ wordInv w) ++ m.inverse) ([m] ++ [] ++ m.inverse) :=
      (Sim.append_left [m] (ih _)).append_right _
    have h2 : C.Sim d ([m] ++ [] ++ m.inverse) [] := by
      cases m
      · exact C.sim_rot_rot_rot d
      · exact C.sim_glue_glue d
    simpa [wordInv] using h1.trans h2

/-- Similar words give determinants that differ by a monomial and a common sign. -/
theorem Sim.agree_det₂ {C : Chart D L} {d : D} {w w' : List Move} (h : C.Sim d w w') {u : L × L} {n : ℤ × ℤ}
    {v : L × L} {k : ℤ × ℤ} (hu : Agree C.pos (det₂ u (C.act d w' v)) (det₂ n (actInt w' k))) :
    Agree C.pos (det₂ u (C.act d w v)) (det₂ n (actInt w k)) := by
  obtain ⟨-, ε, hε, m, hm, ha, hi⟩ := h
  rw [ha, hi]
  rcases hε with rfl | rfl
  · convert hu.mul_mem_left (C.mono_le hm) (C.value_mono hm) using 1 <;> simp [det₂]
    ring
  · convert (hu.mul_mem_left (C.mono_le hm) (C.value_mono hm)).neg using 1 <;> simp [det₂] <;> ring

/-- Moving two vectors by a common word keeps agreement of the determinants. -/
theorem agree_det₂_act (d : D) (w : List Move) {u v : L × L} {n k : ℤ × ℤ}
    (h : Agree C.pos (det₂ u v) (det₂ n k)) :
    Agree C.pos (det₂ (C.act d w u) (C.act d w v)) (det₂ (actInt w n) (actInt w k)) := by
  rw [C.det₂_act, det₂_actInt]
  have hc := C.mul_mem_one (C.x_div_x_mem (C.dest d w) d) (C.mono_mem_pos (C.weight_mem d w))
  exact h.mul_mem_left hc.1 hc.2

/-- The determinant of two plain cusps agrees in sign with that of their integer vectors. -/
theorem agree_det₂_plain (d : D) (w w' : List Move) :
    Agree C.pos (det₂ (C.act d w (0, 1)) (C.act d w' (0, 1)))
      (det₂ (actInt w (0, 1)) (actInt w' (0, 1))) := by
  have hs : C.Sim d w' (w ++ (wordInv w ++ w')) := by
    simpa using ((C.sim_append_wordInv d w).append_right w').symm
  refine hs.agree_det₂ ?_
  rw [act_append, actInt_append]
  refine C.agree_det₂_act d w ?_
  convert (C.agree_act_fst (C.dest d w) (wordInv w ++ w')).neg using 1 <;> simp [det₂]

section Period

/-- The number of corners around the cusp of a dart: the period of the turn around it. -/
noncomputable def period (e : D) : ℕ :=
  Function.minimalPeriod (fun c => C.glue (C.rot c)) e

variable [Finite D]

/-- Some positive number of turns around a cusp returns to the dart. -/
theorem period_pos (e : D) : 0 < C.period e := by
  have hinj : Function.Injective (fun c => C.glue (C.rot c)) := by
    intro a b h
    have := congrArg (fun c => C.rot (C.rot (C.glue c))) h
    simpa [C.glue_glue, C.rot_rot_rot] using this
  exact Function.minimalPeriod_pos_of_mem_periodicPts
    (hinj.mem_periodicPts e)

end Period

/-- The dart after turns around a cusp. -/
theorem dest_wordPow_turn (e : D) (n : ℕ) :
    C.dest e (wordPow (turn false) n) = (fun c => C.glue (C.rot c))^[n] e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => rw [wordPow, dest_append, Function.iterate_succ_apply]; exact ih _

/-- A full circuit of turns around a cusp returns to the dart. -/
theorem dest_wordPow_period (e : D) : C.dest e (wordPow (turn false) (C.period e)) = e := by
  rw [dest_wordPow_turn]
  exact Function.isPeriodicPt_minimalPeriod _ e

/-- The turns around a cusp act by lower triangular matrices: on the plain vector by a sign, on
the other vector by a positive first coordinate and, if there is a turn, a negative second
one. -/
theorem act_wordPow_turn (e : D) (n : ℕ) :
    C.act e (wordPow (turn false) n) (0, 1) = (0, (-1) ^ n) ∧
      ((-1) ^ n * (C.act e (wordPow (turn false) n) (1, 0)).1 ∈ C.pos ∧
        C.pos.value ((-1) ^ n * (C.act e (wordPow (turn false) n) (1, 0)).1) = 1) ∧
      Agree C.pos (-((-1) ^ n * (C.act e (wordPow (turn false) n) (1, 0)).2)) n := by
  induction n generalizing e with
  | zero =>
    exact ⟨by simp [wordPow, act],
      by simpa [wordPow, act] using And.intro C.pos.one_mem C.pos.value_one,
      by simpa [wordPow, act] using (Agree.zero (S := C.pos))⟩
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih (C.dest e (turn false))
    have hy := C.mono_mem_pos (C.y_mem (C.rot e))
    refine ⟨?_, ?_, ?_⟩
    · rw [wordPow, act_append, h0, act_turn_false]
      simp [pow_succ]
    · rw [wordPow, act_append, act_turn_false]
      have hp := C.mul_mem_one (C.mul_mem_one (C.cornerA_mem e) hy) h1
      convert hp using 1 <;>
        rw [pow_succ] <;> ring_nf
    · rw [wordPow, act_append, act_turn_false]
      convert h2.add ((Agree.of_mem h1.1 h1.2).mul_mem_left (C.mul_mem_one (C.cornerB_mem e) hy).1
        (C.mul_mem_one (C.cornerB_mem e) hy).2)
        (by positivity) using 1
      · rw [pow_succ]
        ring
      · push_cast
        ring

/-- The image of the vector `(1, 0)` by one circuit around the cusp of the dart `e`, with the
sign of the circuit removed. -/
noncomputable def circuit (e : D) : L × L :=
  ((-1) ^ C.period e * (C.act e (wordPow (turn false) (C.period e)) (1, 0)).1,
    (-1) ^ C.period e * (C.act e (wordPow (turn false) (C.period e)) (1, 0)).2)

/-- One circuit around a cusp in coordinates. -/
theorem act_circuit (e : D) (v : L × L) :
    C.act e (wordPow (turn false) (C.period e)) v =
      ((-1) ^ C.period e * ((C.circuit e).1 * v.1),
        (-1) ^ C.period e * ((C.circuit e).2 * v.1 + v.2)) := by
  have h := C.act_linear e (wordPow (turn false) (C.period e)) v.1 v.2 (1, 0) (0, 1)
  rw [(C.act_wordPow_turn e _).1] at h
  have hs : ((-1 : L) ^ C.period e) * (-1) ^ C.period e = 1 := by
    rw [← mul_pow]; simp
  simp only [mul_one, mul_zero, add_zero, zero_add, Prod.mk.eta] at h
  rw [h, circuit]
  ext
  · linear_combination (-(v.1 * (C.act e (wordPow (turn false) (C.period e)) (1, 0)).1)) * hs
  · linear_combination (-(v.1 * (C.act e (wordPow (turn false) (C.period e)) (1, 0)).2)) * hs

/-- One circuit around a cusp on integer vectors. -/
theorem actInt_wordPow_turn (n : ℕ) (v : ℤ × ℤ) :
    actInt (wordPow (turn false) n) v = ((-1) ^ n * v.1, (-1) ^ n * (-(n : ℤ) * v.1 + v.2)) := by
  induction n with
  | zero => simp [wordPow, actInt]
  | succ n ih =>
    rw [wordPow, actInt_append, ih, actInt_turn_false]
    ext <;> simp [pow_succ]; ring

/-- The first coordinate of the circuit is a monomial. -/
theorem circuit_fst_mem (e : D) : (C.circuit e).1 ∈ C.mono := by
  have h := C.det₂_act e (wordPow (turn false) (C.period e)) (1, 0) (0, 1)
  rw [C.dest_wordPow_period, div_self (C.x_ne_zero e), one_mul, (C.act_wordPow_turn e _).1] at h
  simp only [det₂, mul_zero, sub_zero, mul_one] at h
  rw [circuit]
  simp only
  rw [mul_comm, h]
  exact C.weight_mem _ _

/-- The vector of a notched cusp in the frame of a dart that ends at it: the eigenvector of the
circuit other than the cusp itself, scaled by the variable of the dart. -/
noncomputable def notchVec (e : D) : L × L :=
  ((1 - (C.circuit e).1) / C.x e, -(C.circuit e).2 / C.x e)

/-- The vector of a tagged cusp in the frame of the base dart. -/
noncomputable def vec (d : D) (p : Tagged) : L × L :=
  C.act d p.word (if p.notched then C.notchVec (C.dest d p.word) else (0, 1))

/-- The multiplicity of a tagged cusp: one, or the number of its corners if it is notched. -/
noncomputable def mult (d : D) (p : Tagged) : ℤ :=
  if p.notched then (C.period (C.dest d p.word) : ℤ) else 1

/-- The integer vector of a tagged cusp: the cusp times its multiplicity. -/
noncomputable def intVec (d : D) (p : Tagged) : ℤ × ℤ :=
  actInt p.word (0, C.mult d p)

/-- The integer vector as a multiple of the cusp. -/
theorem intVec_eq (d : D) (p : Tagged) :
    C.intVec d p = (C.mult d p * (actInt p.word (0, 1)).1, C.mult d p * (actInt p.word (0, 1)).2) := by
  simpa [intVec] using actInt_linear p.word (C.mult d p) 0 (0, 1) (0, 1)

/-- The multiplicity is positive. -/
theorem mult_pos [Finite D] (d : D) (p : Tagged) : 0 < C.mult d p := by
  rw [mult]
  split
  · exact_mod_cast C.period_pos _
  · exact one_pos

/-- Two tagged cusps are at different places. -/
def Apart (p q : Tagged) : Prop :=
  det₂ (actInt p.word (0, 1)) (actInt q.word (0, 1)) ≠ 0

/-- Being at different places is symmetric. -/
theorem Apart.symm {p q : Tagged} (h : Apart p q) : Apart q p := by
  rw [Apart, det₂_swap, neg_ne_zero]
  exact h

/-- The determinant of a plain vector of the frame of `e` with the notched cusp of `e`. -/
theorem agree_det₂_notchVec (e : D) (z : List Move) (hz : (actInt z (0, 1)).1 ≠ 0) :
    Agree C.pos (det₂ (C.act e z (0, 1)) (C.notchVec e))
      (det₂ (actInt z (0, 1)) (0, (C.period e : ℤ))) := by
  have h := C.agree_det₂_plain e z (wordPow (turn false) (C.period e) ++ z)
  rw [act_append, C.dest_wordPow_period, act_circuit, actInt_append, actInt_wordPow_turn] at h
  set a := C.act e z (0, 1) with ha
  set n := actInt z (0, 1) with hn
  have hp : Agree C.pos a.1 n.1 := C.agree_act_fst e z
  have key : Agree C.pos (det₂ a (1 - (C.circuit e).1, -(C.circuit e).2))
      (det₂ n (0, (C.period e : ℤ))) := by
    refine Agree.of_mul_eq (w := a.1) (m := n.1) ?_ hp hz rfl rfl
    rcases Nat.even_or_odd (C.period e) with he | he <;>
      rw [he.neg_one_pow, he.neg_one_pow] at h
    · convert h.neg using 1 <;> simp only [det₂] <;> ring
    · convert h using 1 <;> simp only [det₂] <;> ring
  rw [notchVec]
  have hxe := C.pos.value_div_eq_one C.pos.one_mem (C.x_mem e) C.pos.value_one (C.value_x e)
  convert key.mul_mem_left (C.pos.div_mem C.pos.one_mem (C.x_mem e)) hxe using 1
  simp only [det₂]
  ring

/-- A plain cusp and a tagged one at different places. -/
theorem agree_det₂_vec_plain_left (d : D) (p q : Tagged) (hp : p.notched = false)
    (h : Apart p q) : Agree C.pos (det₂ (C.vec d p) (C.vec d q)) (det₂ (C.intVec d p) (C.intVec d q)) := by
  cases hq : q.notched with
  | false => simpa [vec, intVec, mult, hp, hq] using C.agree_det₂_plain d p.word q.word
  | true =>
    simp only [vec, intVec, mult, hp, hq, if_true, Bool.false_eq_true, if_false]
    have hs : C.Sim d p.word (q.word ++ (wordInv q.word ++ p.word)) := by
      simpa using ((C.sim_append_wordInv d q.word).append_right p.word).symm
    rw [det₂_swap, det₂_swap (actInt q.word _)]
    refine Agree.neg (hs.agree_det₂ ?_)
    rw [act_append, actInt_append]
    refine C.agree_det₂_act d q.word ?_
    rw [det₂_swap, det₂_swap (actInt _ _)]
    refine Agree.neg (C.agree_det₂_notchVec _ _ ?_)
    intro h0
    apply h
    obtain ⟨-, ε, -, -, -, -, hi⟩ := hs
    rw [hi, actInt_append, det₂_swap]
    have := det₂_actInt q.word (0, 1) (actInt (wordInv q.word ++ p.word) (0, 1))
    simp only [det₂, h0] at this ⊢
    linear_combination -ε * this

/-- A cusp next to a given one: from the cusp of the word `w`, `n` turns around it and across. -/
def neighbour (w : List Move) (n : ℕ) (b : Bool) : Tagged where
  word := w ++ ((if b then wordPow (turn false) n else wordPow [.glue, .rot, .rot] n) ++ [.glue])
  notched := false

/-- The inverse turns on integer vectors. -/
theorem actInt_wordPow_inverse (n : ℕ) (v : ℤ × ℤ) :
    actInt (wordPow [.glue, .rot, .rot] n) v = (v.1, (n : ℤ) * v.1 + v.2) ∨
      actInt (wordPow [.glue, .rot, .rot] n) v = (-v.1, -((n : ℤ) * v.1 + v.2)) := by
  induction n with
  | zero => simp [wordPow, actInt]
  | succ n ih =>
    rw [wordPow, actInt_append]
    rcases ih with h | h <;> rw [h] <;> simp only [actInt] <;> [right; left] <;> ext <;> simp <;> ring

/-- Two tagged cusps at different places: the determinant of their vectors agrees in sign with
that of their integer vectors. -/
theorem agree_det₂_vec [Finite D] (d : D) (p q : Tagged) (h : Apart p q) :
    Agree C.pos (det₂ (C.vec d p) (C.vec d q)) (det₂ (C.intVec d p) (C.intVec d q)) := by
  cases hp : p.notched with
  | false => exact C.agree_det₂_vec_plain_left d p q hp h
  | true =>
    -- the cusp of `p` in the frame of `q`
    set P := actInt (wordInv q.word ++ p.word) (0, 1) with hP
    obtain ⟨σ, hσ, hPeq⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ actInt p.word (0, 1) =
        (σ * (actInt q.word P).1, σ * (actInt q.word P).2) := by
      obtain ⟨-, ε, hε, -, -, -, hi⟩ :
          C.Sim d p.word (q.word ++ (wordInv q.word ++ p.word)) := by
        simpa using ((C.sim_append_wordInv d q.word).append_right p.word).symm
      exact ⟨ε, hε, by rw [hi, actInt_append]⟩
    have hm : P.1 ≠ 0 := fun h0 => h (by
      rw [hPeq, det₂_swap]
      have := det₂_actInt q.word (0, 1) P
      simp only [det₂, h0] at this ⊢
      linear_combination -σ * this)
    set N : ℕ := P.2.natAbs + 1 with hN
    set b := neighbour q.word N true with hb
    set c := neighbour q.word N false with hc
    -- the integer vectors of the two neighbours
    obtain ⟨β, hβ, hbv⟩ : ∃ β : ℤ, (β = 1 ∨ β = -1) ∧
        actInt b.word (0, 1) = (β * (actInt q.word (1, -(N : ℤ))).1,
          β * (actInt q.word (1, -(N : ℤ))).2) := by
      refine ⟨-(-1) ^ N, ?_, ?_⟩
      · rcases neg_one_pow_eq_or ℤ N with h | h <;> simp [h]
      · rw [hb, neighbour, if_pos rfl]
        simp only
        rw [actInt_append, actInt_append, actInt_wordPow_turn]
        have := actInt_linear q.word (-(-1) ^ N) 0 (1, -(N : ℤ)) (0, 1)
        simp only [zero_mul, add_zero] at this
        rw [← this]
        simp [actInt]
    obtain ⟨γ, hγ, hcv⟩ : ∃ γ : ℤ, (γ = 1 ∨ γ = -1) ∧
        actInt c.word (0, 1) = (γ * (actInt q.word (1, (N : ℤ))).1,
          γ * (actInt q.word (1, (N : ℤ))).2) := by
      rw [hc, neighbour, if_neg (by simp)]
      simp only
      rw [actInt_append, actInt_append]
      rcases actInt_wordPow_inverse N (actInt [Move.glue] (0, 1)) with h | h <;> rw [h]
      · refine ⟨-1, Or.inr rfl, ?_⟩
        have := actInt_linear q.word (-1) 0 (1, (N : ℤ)) (0, 1)
        simp only [zero_mul, add_zero] at this
        rw [← this]
        simp [actInt]
      · refine ⟨1, Or.inl rfl, ?_⟩
        simp [actInt]
    -- all the determinants are moved to the frame of `q`
    have hlin : ∀ (a b : ℤ) (u v : ℤ × ℤ),
        det₂ (a * (actInt q.word u).1, a * (actInt q.word u).2)
          (b * (actInt q.word v).1, b * (actInt q.word v).2) = a * b * det₂ u v := by
      intro a b u v
      rw [← det₂_actInt q.word u v]
      simp only [det₂]
      ring
    have hQ : C.intVec d q = (C.mult d q * (actInt q.word (0, 1)).1,
        C.mult d q * (actInt q.word (0, 1)).2) := C.intVec_eq d q
    have hP' : C.intVec d p = (C.mult d p * σ * (actInt q.word P).1,
        C.mult d p * σ * (actInt q.word P).2) := by
      rw [C.intVec_eq, hPeq]
      ext <;> ring
    have hB : C.intVec d b = (β * (actInt q.word (1, -(N : ℤ))).1,
        β * (actInt q.word (1, -(N : ℤ))).2) := by
      rw [C.intVec_eq, hbv]
      simp [mult, hb, neighbour]
    have hC : C.intVec d c = (γ * (actInt q.word (1, (N : ℤ))).1,
        γ * (actInt q.word (1, (N : ℤ))).2) := by
      rw [C.intVec_eq, hcv]
      simp [mult, hc, neighbour]
    have hne : ∀ {r s : Tagged}, det₂ (C.intVec d r) (C.intVec d s) ≠ 0 → Apart r s := by
      intro r s hrs h0
      apply hrs
      rw [C.intVec_eq, C.intVec_eq]
      simp only [det₂] at h0 ⊢
      linear_combination C.mult d r * C.mult d s * h0
    have hmp : C.mult d p * σ ≠ 0 :=
      mul_ne_zero (C.mult_pos d p).ne' (by rcases hσ with rfl | rfl <;> simp)
    have hmq := C.mult_pos d q
    have hβ0 : β ≠ 0 := by rcases hβ with rfl | rfl <;> simp
    have hγ0 : γ ≠ 0 := by rcases hγ with rfl | rfl <;> simp
    have hN' : |P.2| < (N : ℤ) := by simp [hN]
    have hmN : |P.2| < |P.1 * (N : ℤ)| := by
      rw [abs_mul, Nat.abs_cast]
      nlinarith [Int.one_le_abs hm, abs_nonneg P.2]
    have e1 : det₂ (C.intVec d p) (C.intVec d b) =
        C.mult d p * σ * β * (-(P.1 * N) - P.2) := by
      rw [hP', hB, hlin]; simp only [det₂]; ring
    have e2 : det₂ (C.intVec d p) (C.intVec d c) = C.mult d p * σ * γ * (P.1 * N - P.2) := by
      rw [hP', hC, hlin]; simp only [det₂]; ring
    have e3 : det₂ (C.intVec d q) (C.intVec d c) = -(C.mult d q * γ) := by
      rw [hQ, hC, hlin]; simp only [det₂]; ring
    have e4 : det₂ (C.intVec d b) (C.intVec d q) = C.mult d q * β := by
      rw [hQ, hB, hlin]; simp only [det₂]; ring
    have e5 : det₂ (C.intVec d b) (C.intVec d c) = β * γ * (2 * N) := by
      rw [hB, hC, hlin]; simp only [det₂]; ring
    have n1 : -(P.1 * N) - P.2 ≠ 0 := by
      intro h0
      rw [show P.2 = -(P.1 * N) by linarith, abs_neg] at hmN
      exact lt_irrefl _ hmN
    have n2 : P.1 * N - P.2 ≠ 0 := by
      intro h0
      rw [show P.2 = P.1 * N by linarith] at hmN
      exact lt_irrefl _ hmN
    have hbp := C.agree_det₂_vec_plain_left d b p rfl
      (hne (by rw [det₂_swap, e1]; simp [hmp, hβ0, n1]))
    have hcp := C.agree_det₂_vec_plain_left d c p rfl
      (hne (by rw [det₂_swap, e2]; simp [hmp, hγ0, n2]))
    have hcq := C.agree_det₂_vec_plain_left d c q rfl
      (hne (by rw [det₂_swap, e3]; simp [hmq.ne', hγ0]))
    have hbq := C.agree_det₂_vec_plain_left d b q rfl (hne (by rw [e4]; simp [hmq.ne', hβ0]))
    have hbc := C.agree_det₂_vec_plain_left d b c rfl (hne (by rw [e5]; simp [hβ0, hγ0]))
    have hA : Agree C.pos (det₂ (C.vec d p) (C.vec d b))
        (det₂ (C.intVec d p) (C.intVec d b)) := by
      rw [det₂_swap (C.vec d b), det₂_swap (C.intVec d b)]
      exact hbp.neg
    have hA' : Agree C.pos (det₂ (C.vec d p) (C.vec d c))
        (det₂ (C.intVec d p) (C.intVec d c)) := by
      rw [det₂_swap (C.vec d c), det₂_swap (C.intVec d c)]
      exact hcp.neg
    have hB' : Agree C.pos (det₂ (C.vec d q) (C.vec d c))
        (det₂ (C.intVec d q) (C.intVec d c)) := by
      rw [det₂_swap (C.vec d c), det₂_swap (C.intVec d c)]
      exact hcq.neg
    refine Agree.of_mul_eq ((hA.mul hB').add (hA'.mul hbq) ?_) hbc ?_
      (det₂_plucker (C.vec d p) (C.vec d b) (C.vec d q) (C.vec d c))
      (det₂_plucker (C.intVec d p) (C.intVec d b) (C.intVec d q) (C.intVec d c))
    · rw [e1, e2, e3, e4]
      have hsum : 0 ≤ (-(P.1 * N) - P.2) * (-(P.1 * N - P.2)) := by
        nlinarith [sq_abs P.2, sq_abs (P.1 * (N : ℤ)), abs_nonneg P.2, hmN]
      rcases hβ with rfl | rfl <;> rcases hγ with rfl | rfl <;>
        nlinarith [mul_nonneg hsum (sq_nonneg (C.mult d p * σ * C.mult d q))]
    · rw [e5]
      simp [hβ0, hγ0]

end Chart

end Cluster.Farey
