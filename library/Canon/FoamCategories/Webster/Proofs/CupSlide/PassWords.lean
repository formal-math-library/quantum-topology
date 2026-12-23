import Canon.FoamCategories.Webster.Proofs.CupSlide.BlockValues
import Canon.FoamCategories.Webster.Proofs.RedKLR.PairPass
import Canon.FoamCategories.Webster.Proofs.CupStack.GapClass

/-!
# A black strand passed through other strands, in the block of an order

A black strand that crosses its neighbours one after another never exchanges two red strands. So
below the colours of a triple the crossings of the positions it passes are, read in the corner of
an order, the word of the pass in the coloured algebra. This applies to the crossings by which
the gap of a cup moves past a black strand.

## Main statements

* `FloerLinks.Webster.RedStrip.orderSeq_passLetters`: the colours through a pass.
* `FloerLinks.Webster.RedStrip.val_algebraValue_crossList_mul`: the value of a pass.
* `FloerLinks.Webster.RedStrip.val_algebraValue_boxMove_mul`: the value of the moved gap.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (Triple redContent extParams)
open Canon.KLR (passLetters crossingWord wordSeq)
open KLR KLR.StendhalTriple RedKLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {l : ℕ} {μ : I →₀ ℕ} (π : Equiv.Perm (Fin l))

/-- **The colours through a pass of a black strand** are those of triples in the same order. -/
theorem orderSeq_passLetters {z : Triple μ l} {q : ℕ} {i : I} (h : z.1[q]? = some (some i)) :
    ∀ {n : ℕ}, q + n < z.1.length → ∃ z' : Triple μ l,
      orderSeq μ π z' = wordSeq (passLetters q n) (orderSeq μ π z) ∧
        z'.1[q + n]? = some (some i) ∧ z'.1.length = z.1.length
  | 0, _ => ⟨z, rfl, h, rfl⟩
  | n + 1, hn => by
    obtain ⟨z', hz', hi, hlen⟩ := orderSeq_passLetters h (n := n) (by omega)
    obtain ⟨l₁, l₂, x, y, hs, ha⟩ := z'.exists_split₂ (a := q + n)
      (by rw [← z'.length_eq, hlen]; omega)
    have hx : x = some i := by
      rw [hs, ha, List.getElem?_append_right le_rfl] at hi
      simpa using hi
    refine ⟨z'.swap (q + n), ?_, ?_, (Canon.KLR.swapAt_perm _ _).length_eq.trans hlen⟩
    · rw [RedKLR.passLetters_succ, orderSeq_swap π hs ha (.inl (by simp [hx])), hz']
      rfl
    · rw [show (z'.swap (q + n)).1 = l₁ ++ y :: x :: l₂ from
          (congrArg (Canon.KLR.swapAt · (q + n)) hs).trans (by rw [ha, Canon.KLR.swapAt_append]),
        ← Nat.add_assoc, ha, List.getElem?_append_right (by omega)]
      simp [hx]

variable {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsParameterPolynomials C Q) (lam : Fin l → I → ℕ) {lam' : Fin l → I → ℕ}
  {ν : Multiset I} (hν : Finsupp.toMultiset μ = ν) (h : lam' = lam ∘ ⇑π⁻¹)

/-- A crossing at a triple whose two strands are not both red. -/
theorem val_algebraValue_crossPos_mul {z : Triple μ l} {l₁ l₂ : List (Option I)}
    {x y : Option I} {a : ℕ} (hz : z.1 = l₁ ++ x :: y :: l₂) (ha : a = l₁.length)
    (hxy : x ≠ none ∨ y ≠ none) :
    (algebraValue hQ lam hν π h (crossPos Q lam' a)).val *
        colourValue hQ.toOther lam μ (Canon.KLR.e _ (orderSeq μ π z)) =
      colourValue hQ.toOther lam μ
        (Canon.KLR.tau _ _ a * Canon.KLR.e _ (orderSeq μ π z)) := by
  rw [val_algebraValue_crossPos, mul_assoc, mul_assoc, blockUnit_mul_colourValue_e, ← map_mul,
    Canon.KLR.tau_mul_e, ← orderSeq_swap π hz ha hxy, map_mul, ← mul_assoc,
    blockUnit_mul_colourValue_e]

/-- **The crossings of a pass of a black strand** are its word. -/
theorem val_algebraValue_crossList_mul {z : Triple μ l} {q : ℕ} {i : I}
    (hi : z.1[q]? = some (some i)) :
    ∀ {n : ℕ}, q + n < z.1.length →
      (algebraValue hQ lam hν π h (crossList Q lam' (passLetters q n))).val *
          colourValue hQ.toOther lam μ (Canon.KLR.e _ (orderSeq μ π z)) =
        colourValue hQ.toOther lam μ (crossingWord (extParams hQ.toOther lam) _ (passLetters q n) *
          Canon.KLR.e _ (orderSeq μ π z))
  | 0, _ => by
    simp only [passLetters, crossList, crossingWord, List.map_nil, List.prod_nil, map_one,
      IsIdempotentElem.Corner.val_one, one_mul, blockUnit_mul_colourValue_e]
  | n + 1, hn => by
    obtain ⟨z', hz', hi', hlen⟩ := orderSeq_passLetters π hi (n := n) (by omega)
    obtain ⟨l₁, l₂, x, y, hs, ha⟩ := z'.exists_split₂ (a := q + n)
      (by rw [← z'.length_eq, hlen]; omega)
    have hx : x = some i := by
      rw [hs, ha, List.getElem?_append_right le_rfl] at hi'
      simpa using hi'
    rw [RedKLR.passLetters_succ, crossList, List.map_cons, List.prod_cons, ← crossList, map_mul,
      IsIdempotentElem.Corner.val_mul, mul_assoc, val_algebraValue_crossList_mul hi (by omega),
      Canon.KLR.crossingWord_mul_e, ← hz', map_mul (colourValue _ _ _), ← mul_assoc,
      val_algebraValue_crossPos_mul π hQ lam hν h hs ha (.inl (by simp [hx])), ← map_mul,
      mul_assoc, hz', ← Canon.KLR.crossingWord_mul_e, ← mul_assoc, Canon.KLR.crossingWord_cons]

omit [Field k] in
/-- The positions of the crossings that move a gap. -/
theorem reverse_map_range_eq_passLetters (P : ℕ) :
    ∀ n : ℕ, (List.range n).reverse.map (P + ·) = passLetters P n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, reverse_map_range_eq_passLetters P n, RedKLR.passLetters_succ]

/-- **The crossings that move a gap past a black strand** are the word of its pass. -/
theorem val_algebraValue_boxMove_mul {z : Triple μ l} {P N : ℕ} {i : I}
    (hi : z.1[P]? = some (some i)) (hN : P + (N + 2) < z.1.length) :
    (algebraValue hQ lam hν π h (boxMove Q lam' P N)).val *
        colourValue hQ.toOther lam μ (Canon.KLR.e _ (orderSeq μ π z)) =
      colourValue hQ.toOther lam μ (crossingWord (extParams hQ.toOther lam) _
          (passLetters P (N + 2)) * Canon.KLR.e _ (orderSeq μ π z)) := by
  rw [boxMove_eq_crossList, reverse_map_range_eq_passLetters,
    val_algebraValue_crossList_mul π hQ lam hν h hi hN]

end FloerLinks.Webster.RedStrip

end
