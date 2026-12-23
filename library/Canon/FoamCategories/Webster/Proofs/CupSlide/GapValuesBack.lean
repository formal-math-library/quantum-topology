import Canon.FoamCategories.Webster.Proofs.CupSlide.GapValues

/-!
# The crossings that take a gap back, in the block

A black strand that crosses its neighbours on the left one after another never exchanges two red
strands. So the crossings by which the gap of a cup moves back past a black strand have, below the
middle arrangements at the gap, the value of the word of the strand in the coloured algebra.

## Main statements

* `FloerLinks.Webster.RedStrip.val_crossList_range_mul_gapIdem`: the value.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.RedStrip

open Canon.Stendhal (Triple redContent extParams)
open Canon.KLR (crossingWord wordSeq)
open KLR KLR.StendhalTriple RedKLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {l : ℕ} {μ : I →₀ ℕ} (π : Equiv.Perm (Fin l))

/-- **The colours through a pass of a black strand to the left** are those of triples in the
same order. -/
theorem orderSeq_range' {z : Triple μ l} {i : I} :
    ∀ {n q : ℕ}, z.1[q + n]? = some (some i) → ∃ z' : Triple μ l,
      orderSeq μ π z' = wordSeq (List.range' q n) (orderSeq μ π z) ∧
        z'.1[q]? = some (some i) ∧ z'.1.length = z.1.length
  | 0, q, h => ⟨z, rfl, h, rfl⟩
  | n + 1, q, h => by
    obtain ⟨z', hz', hi, hlen⟩ := orderSeq_range' (n := n) (q := q + 1)
      (by rwa [show q + 1 + n = q + (n + 1) by omega])
    have hlt := (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨l₁, l₂, x, y, hs, ha⟩ := z'.exists_split₂ (a := q) (by rw [← z'.length_eq]; omega)
    have hy : y = some i := by
      rw [hs, ha, List.getElem?_append_right (by omega)] at hi
      simpa using hi
    refine ⟨z'.swap q, ?_, ?_, (Canon.KLR.swapAt_perm _ _).length_eq.trans hlen⟩
    · rw [List.range'_succ, orderSeq_swap π hs ha (.inr (by simp [hy])), hz']
      rfl
    · rw [show (z'.swap q).1 = l₁ ++ y :: x :: l₂ from
          (congrArg (Canon.KLR.swapAt · q) hs).trans (by rw [ha, Canon.KLR.swapAt_append]),
        ha, List.getElem?_append_right le_rfl]
      simp [hy]

variable {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsParameterPolynomials C Q) (lam : Fin l → I → ℕ) {lam' : Fin l → I → ℕ}
  {ν : Multiset I} (hν : Finsupp.toMultiset μ = ν) (h : lam' = lam ∘ ⇑π⁻¹)

/-- **The crossings of a pass of a black strand to the left** are its word. -/
theorem val_algebraValue_crossList_range'_mul {z : Triple μ l} {i : I} :
    ∀ {n q : ℕ}, z.1[q + n]? = some (some i) →
      (algebraValue hQ lam hν π h (crossList Q lam' (List.range' q n))).val *
          colourValue hQ.toOther lam μ (Canon.KLR.e _ (orderSeq μ π z)) =
        colourValue hQ.toOther lam μ (crossingWord (extParams hQ.toOther lam) _ (List.range' q n) *
          Canon.KLR.e _ (orderSeq μ π z))
  | 0, _, _ => by
    simp only [List.range'_zero, crossList, crossingWord, List.map_nil, List.prod_nil, map_one,
      IsIdempotentElem.Corner.val_one, one_mul, blockUnit_mul_colourValue_e]
  | n + 1, q, hi => by
    have hi' : z.1[q + 1 + n]? = some (some i) := by rwa [show q + 1 + n = q + (n + 1) by omega]
    obtain ⟨z', hz', hi'', hlen⟩ := orderSeq_range' π hi'
    have hlt := (List.getElem?_eq_some_iff.1 hi'').1
    obtain ⟨l₁, l₂, x, y, hs, ha⟩ := z'.exists_split₂ (a := q) (by rw [← z'.length_eq]; omega)
    have hy : y = some i := by
      rw [hs, ha, List.getElem?_append_right (by omega)] at hi''
      simpa using hi''
    rw [List.range'_succ, crossList, List.map_cons, List.prod_cons, ← crossList, map_mul,
      IsIdempotentElem.Corner.val_mul, mul_assoc, val_algebraValue_crossList_range'_mul hi',
      Canon.KLR.crossingWord_mul_e, ← hz', map_mul (colourValue _ _ _), ← mul_assoc,
      val_algebraValue_crossPos_mul π hQ lam hν h hs ha (.inr (by simp [hy])), ← map_mul,
      mul_assoc, hz', ← Canon.KLR.crossingWord_mul_e, ← mul_assoc, Canon.KLR.crossingWord_cons]

/-- **The crossings that take the gap back below the middle arrangements**, past a black
strand. -/
theorem val_crossList_range_mul_gapIdem {g : Multiset I} {W : List (Option I)} {P : ℕ} {i : I}
    (hi : W[P]? = some (some i)) :
    (algebraValue hQ lam hν π h (crossList Q lam'
        ((List.range (Multiset.card g + 2)).map (P + ·)))).val *
        (algebraValue hQ lam hν π h (gapIdem Q lam' g W P)).val =
      colourValue hQ.toOther lam μ (crossingWord (extParams hQ.toOther lam) _
          (List.range' P (Multiset.card g + 2))) *
        (algebraValue hQ lam hν π h (gapIdem Q lam' g W P)).val := by
  refine val_mul_gapIdem hQ lam hν π h fun L z hz => ?_
  rw [← List.range'_eq_map_range]
  refine val_algebraValue_crossList_range'_mul π hQ lam hν h (i := i) ?_
  rw [hz, ← hi, ← getElem?_insertWord (P := P) (N := Multiset.card g) (p := P)
    (List.getElem?_eq_some_iff.1 hi).1.le
    (show (boxWord (List.ofFn L.1)).length = Multiset.card g + 2 by simp)]
  simp [boxShiftPos]

end FloerLinks.Webster.RedStrip

end
