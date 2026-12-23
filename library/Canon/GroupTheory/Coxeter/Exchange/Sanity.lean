import Canon.GroupTheory.Coxeter.Exchange

namespace CoxeterSystem.ExchangeSanity

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The odd-path lemma at `i = j`: the empty path. -/
theorem oddPath_self (cs : CoxeterSystem M W) (i : B) :
    Relation.ReflTransGen (fun k l ↦ Odd (M k l)) i i :=
  cs.reflTransGen_odd_of_isConj (IsConj.refl _)

/-- Exchange at `ω = [i]`: `s_i s_i` deletes the only letter. -/
theorem exchange_singleton (i : B) :
    ∃ j < [i].length, cs.wordProd [i] * cs.simple i = cs.wordProd ([i].eraseIdx j) :=
  cs.exists_eraseIdx_of_isRightDescent (by
    rw [IsRightDescent, wordProd_singleton, simple_mul_simple_self, length_one, length_simple]
    exact Nat.one_pos)

/-- Strong exchange at `ω = [i]`, `t = s_i`: `s_i` lies in the right inversion sequence. -/
theorem strongExchange_singleton (i : B) : cs.simple i ∈ cs.rightInvSeq [i] :=
  cs.mem_rightInvSeq_of_isRightInversion ⟨cs.isReflection_simple i, by
    rw [wordProd_singleton, simple_mul_simple_self, length_one, length_simple]
    exact Nat.one_pos⟩

/-- Humphreys §7.2, up–up half at `w = 1`, `i = j`: the hypotheses hold and `s_i = s_i`. -/
theorem humphreys72_up_one (i : B) : cs.simple i * 1 = 1 * cs.simple i :=
  cs.simple_mul_eq_mul_simple_of_length (by rw [mul_one, length_simple, length_one])
    (by rw [one_mul, length_simple, length_one])
    (by rw [mul_one, simple_mul_simple_self, length_one])

/-- Humphreys §7.2, down–down half at `w = s_i`, `i = j`: `s_i s_i = s_i s_i`. -/
theorem humphreys72_down_simple (i : B) :
    cs.simple i * cs.simple i = cs.simple i * cs.simple i :=
  cs.simple_mul_eq_mul_simple_of_length_sub
    (by rw [simple_mul_simple_self, length_one, length_simple])
    (by rw [simple_mul_simple_self, length_one, length_simple])
    (by rw [simple_mul_simple_self, one_mul])

/-- Humphreys §7.2 to the letter, at `w = 1`: `ℓ(s_i s_j) = 0` forces `s_i = s_j`. -/
theorem humphreys72_one {i j : B} (h : cs.length (cs.simple i * 1 * cs.simple j) = 0) :
    cs.simple i = cs.simple j := by
  have e := cs.simple_mul_eq_mul_simple (w := 1) (by rw [h, length_one])
    (by rw [mul_one, one_mul, length_simple, length_simple])
  rwa [mul_one, one_mul] at e

end CoxeterSystem.ExchangeSanity
