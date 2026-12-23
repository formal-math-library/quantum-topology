import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.TwoElements
import Canon.Lemmas.Links3.Coxeter.DihedralOrder

/-!
# The Bruhat order and words

What lies below the product of a word in the Bruhat order is the product of a part of the word, and
the letters of a reduced word lie below its product. Two different generators without a finite bond
have a product `sts` with only one reduced word.

## Main results

* `ComplementaryLemmas.BruhatWords.exists_sublist_of_bruhatLE`
* `ComplementaryLemmas.BruhatWords.finite_setOf_bruhatLE`
* `ComplementaryLemmas.BruhatWords.simple_bruhatLE_of_mem`
* `ComplementaryLemmas.BruhatWords.eq_triple_of_isReduced`
-/

open CoxeterSystem ComplementaryLemmas.SoergelCalculus

namespace ComplementaryLemmas.BruhatWords

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- What lies below the product of a word is the product of a part of the word. -/
theorem exists_sublist_of_bruhatLE {y : W} {ω : List B} (h : cs.BruhatLE y (cs.wordProd ω)) :
    ∃ ω', ω'.Sublist ω ∧ cs.wordProd ω' = y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨ω, List.Sublist.refl _, rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨t, ht, rfl, hlt⟩ := hab
    obtain ⟨ω', h1, h2⟩ := ih
    have h3 : cs.wordProd ω' * t = a := by rw [h2, mul_assoc, ht.mul_self, mul_one]
    obtain ⟨m, hm, hme⟩ := List.mem_iff_getElem.mp
      (cs.mem_rightInvSeq_of_isRightInversion ⟨ht, by rwa [h3, h2]⟩)
    refine ⟨ω'.eraseIdx m, (List.eraseIdx_sublist _ _).trans h1, ?_⟩
    rw [← wordProd_mul_getD_rightInvSeq, List.getD_eq_getElem _ 1 hm, hme, h3]

/-- Only finitely many elements lie below a given one. -/
theorem finite_setOf_bruhatLE (w : W) : {y | cs.BruhatLE y w}.Finite := by
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced w
  refine ((List.finite_toSet ω.sublists).image cs.wordProd).subset fun y hy => ?_
  obtain ⟨ω', h1, h2⟩ := exists_sublist_of_bruhatLE cs hy
  exact ⟨ω', List.mem_sublists.2 h1, h2⟩

/-- Leaving out the last letter of a reduced word leads to a lower element. -/
theorem wordProd_bruhatLE_append {ω ω' : List B} (h : cs.IsReduced (ω ++ ω')) :
    cs.BruhatLE (cs.wordProd ω) (cs.wordProd (ω ++ ω')) := by
  induction ω' using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact Relation.ReflTransGen.refl
  | append_singleton ω' i ih =>
    rw [← List.append_assoc] at h ⊢
    have h1 : cs.IsReduced (ω ++ ω') := by
      have := h.take (ω ++ ω').length
      rwa [List.take_left] at this
    refine (ih h1).tail ⟨cs.simple i, cs.isReflection_simple i, by
      rw [wordProd_append cs (ω ++ ω'), wordProd_singleton], ?_⟩
    rw [h.eq, h1.eq]
    simp

/-- The letters of a reduced word lie below its product. -/
theorem simple_bruhatLE_of_mem {ω : List B} (h : cs.IsReduced ω) {i : B} (hi : i ∈ ω) :
    cs.BruhatLE (cs.simple i) (cs.wordProd ω) := by
  induction ω with
  | nil => simp at hi
  | cons j ω ih =>
    have h1 : cs.IsReduced ω := by simpa using h.drop 1
    rcases List.mem_cons.1 hi with rfl | hi
    · simpa using wordProd_bruhatLE_append cs (ω := [i]) (ω' := ω) h
    · refine (ih h1 hi).tail ⟨(cs.wordProd ω)⁻¹ * cs.simple j * cs.wordProd ω, ?_, ?_, ?_⟩
      · exact ⟨(cs.wordProd ω)⁻¹, j, by rw [inv_inv]⟩
      · simp [wordProd_cons, mul_assoc]
      · rw [h.eq, h1.eq]
        simp

/-- The reduced word of a generator. -/
theorem eq_singleton_of_wordProd_eq {ω : List B} (h : cs.IsReduced ω) {i : B}
    (hi : cs.wordProd ω = cs.simple i) : ω = [i] := by
  have hl : ω.length = 1 := h.symm.trans (by rw [hi, cs.length_simple])
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 hl
  rw [wordProd_singleton] at hi
  rw [Published3.Coxeter.simple_injective cs hi]

/-- Without a finite bond, an alternating word is the only reduced word of its product. -/
theorem eq_alternatingWord_of_isReduced {i j : B} (hij : M i j = 0) {k : ℕ} {ω : List B}
    (h : cs.IsReduced ω) (hw : cs.wordProd ω = cs.wordProd (alternatingWord i j k)) :
    ω = alternatingWord i j k := by
  induction k generalizing i j ω with
  | zero => exact eq_nil_of_isReduced cs h (by rw [hw]; simp [alternatingWord])
  | succ k ih =>
    have hl (m : ℕ) : cs.length (cs.wordProd (alternatingWord i j m)) = m := by
      rw [(Published3.Coxeter.isReduced_alternatingWord cs (Or.inl hij)).eq,
        length_alternatingWord]
    obtain rfl | ⟨ω, c, rfl⟩ := List.eq_nil_or_concat' ω
    · have := hl (k + 1)
      rw [← hw, wordProd_nil, cs.length_one] at this
      exact absurd this k.succ_ne_zero.symm
    · have h1 : cs.IsReduced ω := by
        have := h.take ω.length
        rwa [List.take_left] at this
      have h2 : cs.IsRightInversion (cs.wordProd (alternatingWord i j (k + 1))) (cs.simple c) := by
        refine ⟨cs.isReflection_simple c, ?_⟩
        rw [← hw, h.eq, wordProd_append, wordProd_singleton, simple_mul_simple_cancel_right, h1.eq]
        simp
      have h3 := cs.mem_rightInvSeq_of_isRightInversion h2
      rw [Published3.Coxeter.rightInvSeq_alternatingWord, List.mem_reverse, List.mem_map] at h3
      obtain ⟨a, -, ha⟩ := h3
      have h4 : cs.wordProd (alternatingWord i j (2 * a + 1)) = cs.simple c := by
        rw [← ha, prod_alternatingWord_eq_mul_pow, if_neg (by simp), mul_pow_mul]
        congr 2
        omega
      obtain rfl : a = 0 := by
        have := hl (2 * a + 1)
        rw [h4, cs.length_simple] at this
        omega
      obtain rfl : j = c := Published3.Coxeter.simple_injective cs (by simpa using ha)
      rw [alternatingWord_succ, List.concat_eq_append] at hw ⊢
      rw [wordProd_append, wordProd_append] at hw
      rw [ih (by rw [M.symmetric, hij]) h1 (mul_right_cancel hw)]

/-- Without a finite bond, the word `sts` is reduced. -/
theorem isReduced_triple {s t : B} (hst : M s t = 0) : cs.IsReduced [s, t, s] :=
  Published3.Coxeter.isReduced_alternatingWord cs (i := t) (j := s) (k := 3)
    (Or.inl (by rw [M.symmetric, hst]))

/-- Without a finite bond, the word `sts` is the only reduced word of its product. -/
theorem eq_triple_of_isReduced {s t : B} (hst : M s t = 0) {ω : List B} (h : cs.IsReduced ω)
    (hw : cs.wordProd ω = cs.wordProd [s, t, s]) : ω = [s, t, s] :=
  eq_alternatingWord_of_isReduced cs (i := t) (j := s) (k := 3) (by rw [M.symmetric, hst]) h hw

end ComplementaryLemmas.BruhatWords
