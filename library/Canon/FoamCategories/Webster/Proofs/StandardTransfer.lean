/-
Bases of the layers along the last red strand, moved between the two presentations of `T^λ`.
-/
import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.Lemmas.FloerLinks.Webster.StandardStrata

/-!
# Layer bases from the presentation by positions

The isomorphism of the two presentations of `T^λ` matches the triples with the words of their
strands, and the number of black strands on the right of the last red strand is the length of the
black tail of the word. So bases of the layers along that tail give the standard stratification.

## Main results

* `FloerLinks.Webster.hasLastRedBases_of_other`
-/

noncomputable section

universe u v

open KLR

namespace FloerLinks.Webster

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  {lam : Fin (l + 1) → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

/-- The number of black letters at the end of a word. -/
def tailLength {J : Type u} (w : List (Option J)) : ℕ :=
  (w.reverse.takeWhile Option.isSome).length

/-- The black tail of the word of a triple holds the strands right of the last red strand. -/
theorem tailLength_word (s : StendhalTriple lam ν) :
    tailLength s.word = lastBlockCount lam s := by
  set p := StendhalTriple.redPos s.kappa (Fin.last l) with hp
  have hlt : p < s.word.length := by
    rw [StendhalTriple.length_word]
    exact StendhalTriple.redPos_lt _ _
  have hget : s.word[p] = none :=
    (List.getElem?_eq_some_iff.1 (StendhalTriple.getElem?_redPos s (Fin.last l))).2
  have htail : ∀ x ∈ (s.word.drop (p + 1)).reverse, Option.isSome x = true := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_reverse.1 hx)
    rw [List.getElem_drop]
    by_contra h
    rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    have hlt' : p + 1 + i < s.word.length := by
      rw [List.length_drop] at hi
      omega
    obtain ⟨m, hm⟩ := StendhalTriple.exists_of_getElem?_eq_none
      (s := s) (p := p + 1 + i) (List.getElem?_eq_some_iff.2 ⟨hlt', h⟩)
    have := (StendhalTriple.redPos_strictMono s.kappa).monotone (Fin.le_last m)
    omega
  have hsplit : s.word = s.word.take p ++ none :: s.word.drop (p + 1) := by
    conv_lhs => rw [← List.take_append_drop p s.word, List.drop_eq_getElem_cons hlt, hget]
  rw [tailLength, hsplit, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.takeWhile_append_of_pos htail]
  simp only [List.singleton_append, Option.isSome_none, Bool.false_eq_true, not_false_eq_true,
    List.takeWhile_cons_of_neg, List.append_nil, List.length_reverse, List.length_drop,
    StendhalTriple.length_word, lastBlockCount]
  have hp' : p = (s.kappa (Fin.last l) : ℕ) + l := by
    rw [hp, StendhalTriple.redPos, Fin.val_last]
  omega

include hν in
/-- Bases of the layers of the presentation by positions give those of `T^λ`. -/
theorem hasLastRedBases_of_other
    (h : Ranked.HasLayerBases
      (fun w : Canon.Stendhal.Triple μ (l + 1) =>
        Canon.TensorProductAlgebra.e hQ.toOther lam w)
      (fun w => tailLength w.1) (Multiset.card ν + 1)) :
    HasLastRedBases Q lam ν :=
  Ranked.HasLayerBases.of_equiv (TensorProductAlgebra.otherEquiv hQ lam hν).toRingEquiv
    (StendhalTriple.tripleEquiv hν) (fun s => TensorProductAlgebra.otherEquiv_idem hQ hν s)
    (fun s => tailLength_word s) h

end FloerLinks.Webster

end
