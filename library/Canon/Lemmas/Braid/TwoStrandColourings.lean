/-
Fox colourings of closed braids on two strands, and of the closures of the powers of the generator
with some crossings changed.
-/
import Canon.Lemmas.Braid.ClosureDiagram.FoxColouring
import Canon.Lemmas.Braid.ClosureDiagram.Letter
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Burau.NumFixed
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Diagram.CrossingChanges
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Index

/-!
# Fox colourings of closed braids on two strands

The closure diagram of a braid word with the crossings of a set `S` changed is the closure
diagram of the word with the letters at the places in `S` inverted.  On two strands the Burau
matrix at `t = -1` of a braid of exponent sum `e` adds `e (v 0 - v 1)` to both coordinates of a
vector `v`, so that it fixes `p * gcd (p, e)` vectors over `ℤ/p`; this is the number of Fox
colourings modulo `p` of the closure diagram of every word of the braid.  For the `m`-th power of
the generator with the crossings of `S` changed the exponent sum is `m - 2 |S|`.

## Main definitions and results

* `ZMod.card_mul_eq_zero`: the equation `e * u = 0` has `gcd (p, e)` solutions in `ℤ/p`.
* `Braid.invertLetters w S`: the word `w` with the letters at the places in `S` inverted.
* `Braid.crossingChanges_closureDiagram`: crossing changes of a closure diagram invert letters.
* `Burau.numFixed_two`: the number of vectors fixed by a braid on two strands.
* `Braid.numFoxColourings_closureDiagram_two`: Fox colourings of a closed braid on two strands.
* `Vassiliev.numFoxColourings_crossingChanges_closureDiagram_two`: Fox colourings of the closure
  of a power of the generator on two strands with some crossings changed.
-/

/-- The number of solutions `u` of `e * u = 0` in `ℤ/p` is the greatest common divisor of `p`
and `e`. -/
theorem ZMod.card_mul_eq_zero (p : ℕ) [NeZero p] (e : ℤ) :
    Nat.card {u : ZMod p // (e : ZMod p) * u = 0} = Int.gcd (p : ℤ) e := by
  have hp : p ≠ 0 := NeZero.ne p
  set a : ZMod p := (e : ZMod p) with ha
  set f : ZMod p →+ ZMod p := AddMonoidHom.mulLeft a with hf
  have hker : Nat.card {u : ZMod p // a * u = 0} = Nat.card f.ker := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_)
    rw [AddMonoidHom.mem_ker]
    rfl
  have hrange : f.range = AddSubgroup.zmultiples a := by
    ext x
    rw [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(u.val : ℤ), ?_⟩
      show _ = a * u
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    · rintro ⟨k, rfl⟩
      refine ⟨(k : ZMod p), ?_⟩
      show a * (k : ZMod p) = _
      rw [zsmul_eq_mul, mul_comm]
  have hcard : Nat.card f.ker * Nat.card f.range = p := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index, Nat.card_zmod]
  set e' : ℕ := (e % (p : ℤ)).toNat with he'
  have hnn : 0 ≤ e % (p : ℤ) := Int.emod_nonneg e (by exact_mod_cast hp)
  have hae : a = (e' : ZMod p) := by
    rw [ha, he', ← Int.cast_natCast, Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
  have hgcd : Nat.gcd p e' = Int.gcd (p : ℤ) e := by
    have h1 : Int.gcd (p : ℤ) e = Int.gcd (p : ℤ) (e % (p : ℤ)) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv e (p : ℤ), Int.gcd_add_mul_left_right]
    rw [h1, ← Int.toNat_of_nonneg hnn, ← he']
    rfl
  have hord : Nat.card f.range = p / Int.gcd (p : ℤ) e := by
    rw [hrange, Nat.card_zmultiples, hae, ZMod.addOrderOf_coe e' hp, hgcd]
  have hdvd : Int.gcd (p : ℤ) e ∣ p := by
    have := Int.gcd_dvd_left (p : ℤ) e
    exact_mod_cast this
  have hpos : 0 < p / Int.gcd (p : ℤ) e :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hp) hdvd)
      (Nat.pos_of_ne_zero fun h => hp (by simpa [h] using hdvd))
  rw [hker]
  rw [hord] at hcard
  exact Nat.eq_of_mul_eq_mul_right hpos (hcard.trans (Nat.mul_div_cancel' hdvd).symm)

namespace Braid

open Diagram

variable {n : ℕ}

/-! ### Crossing changes of a closure diagram -/

/-- The braid word `w` with the exponent signs of the letters at the places in `S` inverted. -/
def invertLetters (w : List (Fin (n - 1) × Bool)) (S : Finset (Fin w.length)) :
    List (Fin (n - 1) × Bool) :=
  List.ofFn fun j : Fin w.length => ((w.get j).1, if j ∈ S then !(w.get j).2 else (w.get j).2)

/-- Inverting letters does not change the length of a word. -/
theorem length_invertLetters (w : List (Fin (n - 1) × Bool)) (S : Finset (Fin w.length)) :
    (invertLetters w S).length = w.length :=
  List.length_ofFn

/-- The letters of the word with the letters at the places in `S` inverted. -/
theorem get_invertLetters (w : List (Fin (n - 1) × Bool)) (S : Finset (Fin w.length))
    (j : Fin w.length) :
    (invertLetters w S).get (finCongr (length_invertLetters w S).symm j) =
      ((w.get j).1, if j ∈ S then !(w.get j).2 else (w.get j).2) := by
  unfold invertLetters
  rw [List.get_ofFn]
  rfl

/-- **Crossing changes of a closed braid diagram.**  The closure diagram of a braid word with the
crossings of a set `S` changed is the closure diagram of the word with the letters at the places
in `S` inverted. -/
theorem crossingChanges_closureDiagram (w : List (Fin (n - 1) × Bool))
    (S : Finset (Fin w.length)) :
    (closureDiagram w).crossingChanges S = closureDiagram (invertLetters w S) := by
  have hlen : w.length = (invertLetters w S).length := (length_invertLetters w S).symm
  have hval : ∀ j : Fin w.length,
      ((invertLetters w S).get (finCongr hlen j)).1.val = (w.get j).1.val := fun j => by
    rw [get_invertLetters]
  have hover : ∀ (j : Fin w.length) (t : ZMod 4),
      (decide (t = 1 ∨ t = 3) == ((invertLetters w S).get (finCongr hlen j)).2) =
        if j ∈ S then !(decide (t = 1 ∨ t = 3) == (w.get j).2)
        else (decide (t = 1 ∨ t = 3) == (w.get j).2) := by
    intro j t
    rw [get_invertLetters]
    by_cases hj : j ∈ S
    · rw [if_pos hj, if_pos hj]
      cases (w.get j).2 <;> cases decide (t = 1 ∨ t = 3) <;> rfl
    · rw [if_neg hj, if_neg hj]
  refine PD.ext' hlen (fun d => ?_) (fun d => hover d.1 d.2) ?_
  · refine closureEdge_relabel (finCongr hlen) hval (fun p j k hj hjk => ?_) d.1 d.2
    refine hjk.map_of_strictMonoOn (finCongr hlen) (fun m => ?_) (fun a b _ _ hab => hab) hj
    unfold Touches
    rw [hval]
  · exact loops_closureDiagram_relabel (finCongr hlen) hval

/-! ### Exponent sums -/

/-- The exponent sum of the braid of a word given by its list of letters is the sum of the signs
of the letters: `1` for a generator and `-1` for the inverse of a generator. -/
theorem BraidGroup.toAdd_exponentSum_mk_eq_sum (w : List (Fin (n - 1) × Bool)) :
    Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk w))) =
      (w.map fun a => cond a.2 (1 : ℤ) (-1)).sum := by
  rw [toAdd_exponentSum_mk]
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons, ← ih, List.countP_cons, List.countP_cons]
    obtain ⟨i, b⟩ := a
    cases b <;> simp <;> ring

/-- The exponent sum of a power of a generator with the letters at the places of a set `S`
inverted is the exponent minus twice the number of elements of `S`. -/
theorem toAdd_exponentSum_mk_invertLetters_replicate (m : ℕ) (i : Fin (n - 1))
    (S : Finset (Fin (List.replicate m (i, true)).length)) :
    Multiplicative.toAdd (BraidGroup.exponentSum n
      (BraidGroup.mk n (FreeGroup.mk (invertLetters (List.replicate m (i, true)) S)))) =
      (m : ℤ) - 2 * S.card := by
  have hterm : ∀ j : Fin (List.replicate m (i, true)).length,
      cond (((List.replicate m (i, true)).get j).1,
        if j ∈ S then !((List.replicate m (i, true)).get j).2
        else ((List.replicate m (i, true)).get j).2).2 (1 : ℤ) (-1) =
        1 - 2 * if j ∈ S then 1 else 0 := by
    intro j
    rw [List.get_eq_getElem, List.getElem_replicate]
    split_ifs <;> rfl
  have hlen : ((List.replicate m (i, true)).length : ℤ) = m := by rw [List.length_replicate]
  rw [BraidGroup.toAdd_exponentSum_mk_eq_sum]
  unfold invertLetters
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, mul_one, hlen]

end Braid

namespace Burau

open Matrix

variable {R : Type*} [CommRing R]

/-! ### The Burau matrices at `t = -1` on two strands -/

/-- On two strands the block of a two-by-two matrix is the matrix itself. -/
theorem blockFun_two (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (2 - 1)) (v : Fin 2 → R)
    (k : Fin 2) : blockFun M i v k = M k 0 * v 0 + M k 1 * v 1 := by
  have hlo : lo i = (0 : Fin 2) := Fin.ext (by have := i.2; simp only [lo_val]; omega)
  have hhi : hi i = (1 : Fin 2) := Fin.ext (by have := i.2; simp only [hi_val]; omega)
  fin_cases k
  · have h := blockFun_lo M i v
    rwa [hlo, hhi] at h
  · have h := blockFun_hi M i v
    rwa [hlo, hhi] at h

/-- On two strands the Burau matrix at `t = -1` of a generator adds the difference of the two
coordinates of a vector to both of them, and the matrix of its inverse subtracts it. -/
theorem letter_mulVec_two (a : Fin (2 - 1) × Bool) (v : Fin 2 → R) (k : Fin 2) :
    ((cond a.2 (gen (-1 : Rˣ) 1 a.1) (gen (-1 : Rˣ) 1 a.1)⁻¹ :
        (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R).mulVec v k =
      v k + ((cond a.2 (1 : ℤ) (-1) : ℤ) : R) * (v 0 - v 1) := by
  obtain ⟨i, b⟩ := a
  cases b
  · rw [cond_false, cond_false, gen_inv_val, blockMat_mulVec, blockFun_two]
    fin_cases k
    · simp [blockInv]
    · simp only [blockInv]
      simp
      ring
  · rw [cond_true, cond_true, gen_val, blockMat_mulVec, blockFun_two]
    fin_cases k
    · simp only [block]
      simp
      ring
    · simp [block]

/-- On two strands the Burau matrix at `t = -1` of a braid adds to both coordinates of a vector
the exponent sum of the braid times the difference of the two coordinates. -/
theorem rep_mulVec_two (β : Braid.BraidGroup 2) (v : Fin 2 → R) (k : Fin 2) :
    ((rep (-1 : Rˣ) 1 2 β : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R).mulVec v k =
      v k + ((Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2 β) : ℤ) : R) *
        (v 0 - v 1) := by
  obtain ⟨x, rfl⟩ := Braid.BraidGroup.mk_surjective 2 β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  rw [Braid.BraidGroup.toAdd_exponentSum_mk_eq_sum, rep_mk]
  induction w generalizing k with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Units.val_mul, ← Matrix.mulVec_mulVec, letter_mulVec_two,
      ih, ih, ih, List.map_cons, List.sum_cons]
    push_cast
    ring

/-- On two strands the Burau matrix at `t = -1` of a braid of exponent sum `e` fixes
`p * gcd (p, e)` vectors over `ℤ/p`. -/
theorem numFixed_two (p : ℕ) [NeZero p] (β : Braid.BraidGroup 2) :
    numFixed p β =
      p * Int.gcd (p : ℤ) (Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2 β)) := by
  have hfix : ∀ v : Fin 2 → ZMod p, (rep (-1 : (ZMod p)ˣ) 1 2 β).val *ᵥ v = v ↔
      ((Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2 β) : ℤ) : ZMod p) *
        (v 0 - v 1) = 0 := by
    intro v
    constructor
    · intro h
      have h0 := congrFun h 0
      rw [rep_mulVec_two] at h0
      exact add_eq_left.mp h0
    · intro h
      funext k
      rw [rep_mulVec_two, h, add_zero]
  let φ : {v : Fin 2 → ZMod p // (rep (-1 : (ZMod p)ˣ) 1 2 β).val *ᵥ v = v} ≃
      ZMod p × {u : ZMod p //
        ((Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2 β) : ℤ) : ZMod p) * u = 0} :=
    { toFun := fun v => (v.1 1, ⟨v.1 0 - v.1 1, (hfix v.1).1 v.2⟩)
      invFun := fun x => ⟨![x.1 + x.2.1, x.1], (hfix _).2 (by simpa using x.2.2)⟩
      left_inv := fun v => Subtype.ext (funext fun k => by fin_cases k <;> simp)
      right_inv := fun x => by ext <;> simp }
  unfold numFixed
  rw [Nat.card_congr φ, Nat.card_prod, Nat.card_zmod, ZMod.card_mul_eq_zero]

end Burau

namespace Braid

open Diagram

/-- **Fox colourings of a closed braid on two strands.**  The closure diagram of a word on two
strands of exponent sum `e` has `p * gcd (p, e)` Fox colourings modulo `p`. -/
theorem numFoxColourings_closureDiagram_two (p : ℕ) [NeZero p] (w : List (Fin (2 - 1) × Bool)) :
    (closureDiagram w).numFoxColourings p = p * Int.gcd (p : ℤ)
      (Multiplicative.toAdd (BraidGroup.exponentSum 2 (BraidGroup.mk 2 (FreeGroup.mk w)))) := by
  rw [numFoxColourings_closureDiagram, Burau.numFixed_two]

end Braid

namespace Vassiliev

open Diagram

/-- Fox colourings of the closure diagram of the `m`-th power of the generator on two strands
with the crossings of a set `S` changed, a diagram of the closure of the power `m - 2 |S|`: there
are `p * gcd (p, m - 2 |S|)` colourings modulo `p`. -/
theorem numFoxColourings_crossingChanges_closureDiagram_two (p : ℕ) [NeZero p] (m : ℕ)
    (S : Finset (Braid.closureDiagram
      (List.replicate m ((0 : Fin (2 - 1)), true))).Crossing) :
    ((Braid.closureDiagram (List.replicate m ((0 : Fin (2 - 1)), true))).crossingChanges
        S).numFoxColourings p =
      p * Int.gcd (p : ℤ) ((m : ℤ) - 2 * S.card) := by
  have h := Braid.crossingChanges_closureDiagram (List.replicate m ((0 : Fin (2 - 1)), true)) S
  have he := Braid.toAdd_exponentSum_mk_invertLetters_replicate m (0 : Fin (2 - 1)) S
  rw [h, Braid.numFoxColourings_closureDiagram_two, he]
  rfl

end Vassiliev
