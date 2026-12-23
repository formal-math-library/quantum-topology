import Canon.FoamCategories.Webster.Proofs.CupSlide.GapValues
import Canon.FoamCategories.Webster.Proofs.CupStack.StackedCups
import Canon.FoamCategories.Webster.Proofs.RedKLR.BlockEdge
import Canon.FoamCategories.Webster.Proofs.RedOrder.OrderedReds

/-!
# Dots and crossings above a cup and the pass of a red strand under its box

Take a class of a cup times an element of the diagrams of crossed red strands whose value is the
pass of the strand at the gap. Above it a dot, a crossing away from the gap and the two crossings
at the gap are, below the class, the same generators at the bottom, where the gap is the next one.

## Main statements

* `FloerLinks.Webster.CupMiddle.dotPos_smul_pass`,
  `FloerLinks.Webster.CupMiddle.crossPos_smul_pass_far`,
  `FloerLinks.Webster.CupMiddle.crossPos_smul_pass_right`,
  `FloerLinks.Webster.CupMiddle.crossPos_smul_pass_left`: the generators.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.RedStrip

open Canon.Stendhal (Triple RedAlgebra extParams redContent)
open Canon.KLR (passLetters crossingWord)
open KLR KLR.StendhalTriple RedKLR
open MulOpposite
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) {lam' : Fin l → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) {π π' σ : Equiv.Perm (Fin l)} (h : lam' = lam ∘ ⇑π⁻¹)
  (hπ : π' = σ * π) (h' : lam' ∘ ⇑σ⁻¹ = lam ∘ ⇑π'⁻¹)

/-- An element above, moved through idempotents, has the value of a word on the left. -/
theorem braidingValue_smul_word {a E E' : TensorProductAlgebra Q lam' ν}
    {b : BraidingBimodule Q lam' σ ν} {u : RedAlgebra hQ.toOther lam μ}
    (hb : E • b = b) (hE : E' * a = a * E)
    (ha : (algebraValue hQ lam hν π h a).val * (algebraValue hQ lam hν π h E).val =
      colourValue hQ.toOther lam μ u * (algebraValue hQ lam hν π h E).val)
    {u' : RedAlgebra hQ.toOther lam μ} {e : CutBlock hQ.toOther lam μ}
    (hv : braidingValue hQ lam hν π σ h b = colourValue hQ.toOther lam μ u' * e) :
    E' • a • b = a • b ∧
      braidingValue hQ lam hν π σ h (a • b) = colourValue hQ.toOther lam μ (u * u') * e := by
  refine ⟨by rw [smul_smul, hE, ← smul_smul, hb], ?_⟩
  rw [map_mul, mul_assoc, ← hv]
  conv_lhs => rw [← hb, smul_smul, braidingValue_smul, map_mul, IsIdempotentElem.Corner.val_mul,
    ha, mul_assoc, ← braidingValue_smul, hb]

include hπ in
/-- An element below, moved through idempotents, has the value of a word on the right. -/
theorem braidingValue_op_smul_word {z E E' : TensorProductAlgebra Q (lam' ∘ ⇑σ⁻¹) ν}
    {b : BraidingBimodule Q lam' σ ν} {u : RedAlgebra hQ.toOther lam μ}
    (hE : E * z = z * E')
    (hz : (algebraValue hQ lam hν π' h' z).val * (algebraValue hQ lam hν π' h' E').val =
      colourValue hQ.toOther lam μ u * (algebraValue hQ lam hν π' h' E').val)
    {u' : RedAlgebra hQ.toOther lam μ}
    (hv : braidingValue hQ lam hν π σ h b =
      colourValue hQ.toOther lam μ u' * (algebraValue hQ lam hν π' h' E).val) :
    braidingValue hQ lam hν π σ h (op z • b) =
      colourValue hQ.toOther lam μ (u' * u) * (algebraValue hQ lam hν π' h' E').val := by
  rw [braidingValue_op_smul hQ lam hν π σ h hπ h', hv, mul_assoc,
    ← IsIdempotentElem.Corner.val_mul, ← map_mul, hE, map_mul, IsIdempotentElem.Corner.val_mul,
    hz, map_mul, mul_assoc]

end FloerLinks.Webster.RedStrip

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (extParams RedAlgebra redContent redCount)
open Canon.KLR (passLetters crossingWord)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I} {l : ℕ} {lam lam' : Fin (l + 2) → I → ℕ} {π π' σ : Equiv.Perm (Fin (l + 2))}
  {j : Fin (l + 1)} {ν : Multiset I} {g N : I →₀ ℕ}
  (hg : Finsupp.toMultiset g = capContent C w lam' j)
  (hN : Finsupp.toMultiset N = ν + capContent C w lam' j) (hQ : IsParameterPolynomials C Q)
  (h : lam' = lam ∘ ⇑π⁻¹) (hcap : HasCapModules C Q D w lam' j ν) (hπ : π' = σ * π)
  (h' : lam' ∘ ⇑σ⁻¹ = lam ∘ ⇑π'⁻¹) (hord : π' (π⁻¹ j.castSucc) < π' (π⁻¹ j.succ))
  {g' : Multiset I} {n₀ : ℕ} (hn : Multiset.card (capContent C w lam' j) = n₀)
  (hg' : Multiset.card g' = n₀)


omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
include hN hn in
/-- The strands of the block are those of the arrangement and of the box. -/
theorem size_redContent_eq (t : StendhalTriple (lam' ∘ gapSkip j) ν) :
    Canon.KLR.size (redContent N (l + 2)) = t.word.length + (n₀ + 2) := by
  rw [← hn, Canon.Stendhal.size_redContent, Canon.KLR.size, hN, Multiset.card_add,
    StendhalTriple.length_word]
  omega

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- The value at the bottom below the class, in the form used for agreement. -/
theorem mul_val_eq_mul_colourValue {x v e : CutBlock hQ.toOther lam N}
    {u : RedAlgebra hQ.toOther lam N} (hv : v = colourValue hQ.toOther lam N u * e) :
    x * v = x * colourValue hQ.toOther lam N u * e := by rw [hv, mul_assoc]

variable {t : StendhalTriple (lam' ∘ gapSkip j) ν} {q : ℕ}
  {θ θ' : BraidingBimodule Q lam' σ (ν + capContent C w lam' j)}
  (hθ : gapIdem (ν := ν + capContent C w lam' j) Q lam' (capContent C w lam' j) t.word q • θ = θ)
  (hθv : braidingValue hQ lam hN π σ h θ = colourValue hQ.toOther lam N
      (crossingWord (extParams hQ.toOther lam) _ (passLetters q (n₀ + 2))) *
    (algebraValue hQ lam hN π' h' (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' t.word (q + 1))).val)

include hg hcap hπ hord hn hg' hθ hθv

omit hg' in
/-- **A dot** above a class and a pass is the dot at the bottom. -/
theorem dotPos_smul_pass (hq : q < t.word.length) (hr : redCount (t.word.take q) = j) (p : ℕ) :
    dotPos (ν := ν) Q (lam' ∘ gapSkip j) p •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j t q) θ =
      op (dotPos (ν := ν + capContent C w lam' j) Q (lam' ∘ ⇑σ⁻¹)
          (boxShiftPos (q + 1) n₀ p)) •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j t q) θ := by
  subst hn
  refine (smul_prodTmul _ _ _ _ _).trans ?_
  rw [dotPos_smul_gapClass hq.le hr]
  refine (prodTmul_op_smul _ _ _ _ _).trans (Eq.trans ?_ (op_smul_prodTmul _ _ _ _ _).symm)
  refine prodTmul_gapClass_congr_words hg hN hQ h hcap hπ hord hq.le hr h' hN
    (u := Canon.KLR.x _ _ (boxShiftPos q (Multiset.card (capContent C w lam' j)) p) *
      crossingWord _ _ (passLetters q (Multiset.card (capContent C w lam' j) + 2)))
    (u' := crossingWord _ _ (passLetters q (Multiset.card (capContent C w lam' j) + 2)) *
      Canon.KLR.x _ _ (boxShiftPos (q + 1) (Multiset.card (capContent C w lam' j)) p))
    (g' := g') (W := t.word) (P' := q + 1) (fun s => ?_)
    (mul_val_eq_mul_colourValue hQ (braidingValue_smul_word hQ lam hN h hθ
      (gapIdem_mul_dotPos _ _ _ _) (val_dotPos_mul_gapIdem hQ lam hN π h _) hθv).2)
    (mul_val_eq_mul_colourValue hQ (braidingValue_op_smul_word hQ lam hN h hπ h'
      (gapIdem_mul_dotPos _ _ _ _) (val_dotPos_mul_gapIdem hQ lam hN π' h' _) hθv))
  rcases lt_trichotomy p q with hp | rfl | hp
  · simp only [boxShiftPos, if_pos hp, if_pos (Nat.lt_succ_of_lt hp)]
    rw [(commute_x_crossingWord fun b hb => by
      have := Canon.KLR.mem_passLetters hb; omega).eq, sub_self, zero_mul]
    exact zero_mem _
  · simp only [boxShiftPos, if_neg (lt_irrefl p), if_pos (Nat.lt_succ_self p)]
    exact x_mul_pass_sub_mem' (fun c hc => RedOrder.redContent_inr_le_one hc)
      (by rw [size_redContent_eq hN rfl t]; omega) s
  · simp only [boxShiftPos, if_neg (show ¬p < q by omega), if_neg (show ¬p < q + 1 by omega)]
    rw [(commute_x_crossingWord fun b hb => by
      have := Canon.KLR.mem_passLetters hb; omega).eq, sub_self, zero_mul]
    exact zero_mem _

omit hθ hθv in
/-- **A crossing away from the gap** above a class and a pass is the crossing at the bottom below
the class and the pass of the exchanged arrangement. -/
theorem crossPos_smul_pass_far (hq : q < t.word.length) (hr : redCount (t.word.take q) = j)
    {p : ℕ} (hpq : p ≠ q) (hpq' : p + 1 ≠ q) {x y : Option I} (hx : t.word[p]? = some x)
    (hy : t.word[p + 1]? = some y) (hxy : x ≠ none ∨ y ≠ none)
    (hθ : gapIdem (ν := ν + capContent C w lam' j) Q lam' (capContent C w lam' j) t.word q • θ = θ)
    (hθv : braidingValue hQ lam hN π σ h θ = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (passLetters q (n₀ + 2))) *
      (algebraValue hQ lam hN π' h' (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' t.word (q + 1))).val)
    (hθ'v : braidingValue hQ lam hN π σ h θ' = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (passLetters q (n₀ + 2))) *
      (algebraValue hQ lam hN π' h'
        (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' (t.swapPos p).word (q + 1))).val) :
    crossPos (ν := ν) Q (lam' ∘ gapSkip j) p •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j t q) θ =
      op (crossPos (ν := ν + capContent C w lam' j) Q (lam' ∘ ⇑σ⁻¹)
          (boxShiftPos (q + 1) n₀ p)) •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
         
          (gapClass C Q D w lam' j (t.swapPos p) q) θ' := by
  subst hn
  refine (smul_prodTmul _ _ _ _ _).trans ?_
  rw [crossPos_smul_gapClass hq.le hr hpq']
  refine (prodTmul_op_smul _ _ _ _ _).trans (Eq.trans ?_ (op_smul_prodTmul _ _ _ _ _).symm)
  have hlen : (t.swapPos p).word.length = t.word.length := by simp
  have hq' : q + 1 ≤ t.word.length := hq
  refine prodTmul_gapClass_congr_words hg hN hQ h hcap hπ hord (hlen ▸ hq.le)
    (by rw [word_swapPos, redCount_take_swapAt _ hpq', hr]) h' hN
    (u := Canon.KLR.tau _ _ (boxShiftPos q (Multiset.card (capContent C w lam' j)) p) *
      crossingWord _ _ (passLetters q (Multiset.card (capContent C w lam' j) + 2)))
    (u' := crossingWord _ _ (passLetters q (Multiset.card (capContent C w lam' j) + 2)) *
      Canon.KLR.tau _ _ (boxShiftPos (q + 1) (Multiset.card (capContent C w lam' j)) p))
    (g' := g') (W := t.word) (P' := q + 1) (fun s => ?_)
    (mul_val_eq_mul_colourValue hQ (braidingValue_smul_word hQ lam hN h hθ
      (gapIdem_swapAt_mul_crossPos hq.le hpq')
      (val_crossPos_mul_gapIdem hQ lam hN π h hq.le hpq' hx hy hxy) hθv).2)
    (mul_val_eq_mul_colourValue hQ (braidingValue_op_smul_word hQ lam hN h hπ h'
      (by rw [word_swapPos, ← hg']; exact gapIdem_swapAt_mul_crossPos hq' (by omega))
      (by rw [← hg']; exact val_crossPos_mul_gapIdem hQ lam hN π' h' hq' (by omega) hx hy hxy)
      hθ'v))
  rw [(commute_tau_crossingWord_of_far fun b hb => by
      have := Canon.KLR.mem_passLetters hb; simp only [boxShiftPos]; split_ifs <;> omega).eq,
    show boxShiftPos q (Multiset.card (capContent C w lam' j)) p = boxShiftPos (q + 1)
        (Multiset.card (capContent C w lam' j)) p by
      simp only [boxShiftPos]; split_ifs <;> omega, sub_self, zero_mul]
  exact zero_mem _

omit hθ hθv in
/-- **The crossing of the strand with a black one on its right.** -/
theorem crossPos_smul_pass_right (hr : redCount (t.word.take q) = j)
    (hq : t.word[q]? = some none) {i : I} (hi : t.word[q + 1]? = some (some i))
    (hθ : gapIdem (ν := ν + capContent C w lam' j) Q lam' (capContent C w lam' j) t.word q • θ = θ)
    (hθv : braidingValue hQ lam hN π σ h θ = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (passLetters q (n₀ + 2))) *
      (algebraValue hQ lam hN π' h' (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' t.word (q + 1))).val)
    (hθ' : gapIdem (ν := ν + capContent C w lam' j) Q lam' (capContent C w lam' j)
        (t.swapPos q).word (q + 1) • θ' = θ')
    (hθ'v : braidingValue hQ lam hN π σ h θ' = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (passLetters (q + 1) (n₀ + 2))) *
      (algebraValue hQ lam hN π' h'
        (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' (t.swapPos q).word (q + 2))).val) :
    crossPos (ν := ν) Q (lam' ∘ gapSkip j) q •
        op (boxMove (ν := ν + capContent C w lam' j) Q (lam' ∘ ⇑σ⁻¹) (q + 1) n₀) •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j t q) θ =
      op (crossPos (ν := ν + capContent C w lam' j) Q (lam' ∘ ⇑σ⁻¹) q) •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
         
        (gapClass C Q D w lam' j (t.swapPos q) (q + 1)) θ' := by
  subst hn
  have h2 : q + 1 < t.word.length := (List.getElem?_eq_some_iff.1 hi).1
  have hlen : (t.swapPos q).word.length = t.word.length := by simp
  have hi' : (t.swapPos q).word[q]? = some (some i) := by
    rw [getElem?_swapPos_left t (by simpa using h2), hi]
  have hr' : redCount ((t.swapPos q).word.take q) = j := by
    rw [word_swapPos, redCount_take_swapAt _ (by omega), hr]
  have hr'' : redCount ((t.swapPos q).word.take (q + 1)) = j := by
    rw [List.take_add_one, hi', Option.toList_some, Canon.Stendhal.redCount_append, hr']
    rfl
  refine ((congrArg _ (op_smul_prodTmul _ _ _ _ _)).trans (smul_prodTmul _ _ _ _ _)).trans
    (Eq.trans ?_ (op_smul_prodTmul _ _ _ _ _).symm)
  rw [crossPos_smul_gapClass (by omega) hr (by omega),
    gapClass_move (t := t.swapPos q) (by omega) hr' hr'']
  refine (prodTmul_op_smul _ _ _ _ _).trans (Eq.trans ?_ (prodTmul_op_smul _ _ _ _ _).symm)
  refine prodTmul_gapClass_congr_words hg hN hQ h hcap hπ hord (by omega) hr' h' hN
    (u := Canon.KLR.tau _ _ (q + (Multiset.card (capContent C w lam' j) + 2)) *
      (crossingWord _ _ (passLetters q (Multiset.card (capContent C w lam' j) + 2)) *
        crossingWord _ _ (passLetters (q + 1) (Multiset.card (capContent C w lam' j) + 2))))
    (u' := crossingWord _ _ (passLetters q (Multiset.card (capContent C w lam' j) + 2)) *
      crossingWord _ _ (passLetters (q + 1) (Multiset.card (capContent C w lam' j) + 2)) *
          Canon.KLR.tau _ _ q)
    (g' := g') (W := t.word) (P' := q + 2) (fun s => ?_) ?_ ?_
  · exact tau_mul_passPair_sub_mem (fun c hc => RedOrder.redContent_inr_le_one hc)
      (by rw [size_redContent_eq hN rfl t]; omega) s (by rw [size_redContent_eq hN rfl t]; omega)
  · refine mul_val_eq_mul_colourValue hQ (braidingValue_smul_word hQ lam hN h ?_
      (gapIdem_swapAt_mul_crossPos (W := t.word) (by omega) (by omega)) ?_
      (braidingValue_op_smul_word hQ lam hN h hπ h' ?_ ?_ hθv)).2
    · rw [smul_comm, hθ]
    · have := val_crossPos_mul_gapIdem hQ lam hN π h (P := q) (p := q)
        (g := capContent C w lam' j) (W := t.word) (by omega) (by omega) hq hi (.inr (by simp))
      simpa [boxShiftPos] using this
    · rw [← hg']
      exact gapIdem_mul_boxMove (by omega)
    · rw [← hg']
      exact val_boxMove_mul_gapIdem hQ lam hN π' h' hi
  · rw [mul_assoc (crossingWord _ _ _)]
    refine mul_val_eq_mul_colourValue hQ ((braidingValue_smul_word hQ lam hN h ?_
      (gapIdem_mul_boxMove (by omega)) (val_boxMove_mul_gapIdem hQ lam hN π h hi')
      (braidingValue_op_smul_word hQ lam hN h hπ h' ?_ ?_ hθ'v)).2)
    · rw [smul_comm, hθ']
    · have := gapIdem_swapAt_mul_crossPos (ν := ν + capContent C w lam' j) (g := g') (Q := Q)
        (lam := lam' ∘ ⇑σ⁻¹) (W := t.word) (P := q + 2) (p := q) (by omega) (by omega)
      simpa [boxShiftPos, word_swapPos] using this
    · have := val_crossPos_mul_gapIdem hQ lam hN π' h' (P := q + 2) (p := q) (g := g')
        (W := t.word) (by omega) (by omega) hq hi (.inr (by simp))
      simpa [boxShiftPos] using this

omit hθ hθv in
/-- **The crossing of the strand with a black one on its left.** -/
theorem crossPos_smul_pass_left {p : ℕ} (hr : redCount (t.word.take (p + 1)) = j) {i : I}
    (hi : t.word[p]? = some (some i)) (hq : t.word[p + 1]? = some none)
    (hθ : gapIdem (ν := ν + capContent C w lam' j) Q lam' (capContent C w lam' j)
        t.word (p + 1) • θ = θ)
    (hθv : braidingValue hQ lam hN π σ h θ = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (passLetters (p + 1) (n₀ + 2))) *
      (algebraValue hQ lam hN π' h' (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' t.word (p + 2))).val)
    (hθ'v : braidingValue hQ lam hN π σ h θ' = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (passLetters p (n₀ + 2))) *
      (algebraValue hQ lam hN π' h'
        (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' (t.swapPos p).word (p + 1))).val) :
    crossPos (ν := ν) Q (lam' ∘ gapSkip j) p •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j t (p + 1)) θ =
      op (boxMove (ν := ν + capContent C w lam' j) Q (lam' ∘ ⇑σ⁻¹) (p + 1) n₀ *
          crossPos Q (lam' ∘ ⇑σ⁻¹) p) •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
         
          (gapClass C Q D w lam' j (t.swapPos p) p) θ' := by
  subst hn
  have h2 : p + 1 < t.word.length := (List.getElem?_eq_some_iff.1 hq).1
  have hlen : (t.swapPos p).word.length = t.word.length := by simp
  have hi' : (t.swapPos p).word[p + 1]? = some (some i) := by
    rw [getElem?_swapPos_right t (by simpa using h2), hi]
  have hr₀ : redCount (t.word.take p) = j := by
    rw [List.take_add_one, hi, Option.toList_some, Canon.Stendhal.redCount_append] at hr
    simpa using hr
  have hr' : redCount ((t.swapPos p).word.take p) = j := by
    rw [word_swapPos, redCount_take_swapAt _ (by omega), hr₀]
  refine (smul_prodTmul _ _ _ _ _).trans ?_
  rw [gapClass_move (t := t) (by omega) hr₀ hr, smul_comm,
    crossPos_smul_gapClass (by omega) hr₀ (by omega), smul_smul, ← op_mul]
  refine (prodTmul_op_smul _ _ _ _ _).trans (Eq.trans ?_ (op_smul_prodTmul _ _ _ _ _).symm)
  refine prodTmul_gapClass_congr_words hg hN hQ h hcap hπ hord (by omega) hr' h' hN
    (u := Canon.KLR.tau _ _ (p + (Multiset.card (capContent C w lam' j) + 2)) *
      (crossingWord _ _ (passLetters p (Multiset.card (capContent C w lam' j) + 2)) *
        crossingWord _ _ (passLetters (p + 1) (Multiset.card (capContent C w lam' j) + 2))))
    (u' := crossingWord _ _ (passLetters p (Multiset.card (capContent C w lam' j) + 2)) *
      crossingWord _ _ (passLetters (p + 1) (Multiset.card (capContent C w lam' j) + 2)) *
          Canon.KLR.tau _ _ p)
    (g' := g') (W := t.word) (P' := p + 2) (fun s => ?_) ?_ ?_
  · exact tau_mul_passPair_sub_mem (fun c hc => RedOrder.redContent_inr_le_one hc)
      (by rw [size_redContent_eq hN rfl t]; omega) s (by rw [size_redContent_eq hN rfl t]; omega)
  · erw [← smul_smul]
    obtain ⟨hb, hbv⟩ := braidingValue_smul_word hQ lam hN h hθ
      (gapIdem_mul_boxMove (g := capContent C w lam' j) (W := t.word) (P := p) (by omega))
      (val_boxMove_mul_gapIdem hQ lam hN π h hi) hθv
    refine mul_val_eq_mul_colourValue hQ (braidingValue_smul_word hQ lam hN h hb
      (gapIdem_swapAt_mul_crossPos (by omega) (by omega)) ?_ hbv).2
    have := val_crossPos_mul_gapIdem hQ lam hN π h (P := p) (p := p)
      (g := capContent C w lam' j) (W := t.word) (by omega) (by omega) hi hq (.inl (by simp))
    simpa [boxShiftPos] using this
  · erw [op_mul, ← smul_smul]
    refine mul_val_eq_mul_colourValue hQ (braidingValue_op_smul_word hQ lam hN h hπ h' ?_ ?_
      (braidingValue_op_smul_word hQ lam hN h hπ h'
        (E' := gapIdem Q (lam' ∘ ⇑σ⁻¹) g' (t.swapPos p).word (p + 2)) ?_ ?_ hθ'v))
    · have := gapIdem_swapAt_mul_crossPos (ν := ν + capContent C w lam' j) (g := g') (Q := Q)
        (lam := lam' ∘ ⇑σ⁻¹) (W := t.word) (P := p + 2) (p := p) (by omega) (by omega)
      simpa [boxShiftPos, word_swapPos] using this
    · have := val_crossPos_mul_gapIdem hQ lam hN π' h' (P := p + 2) (p := p) (g := g')
        (W := t.word) (by omega) (by omega) hi hq (.inl (by simp))
      simpa [boxShiftPos] using this
    · rw [← hg']
      exact gapIdem_mul_boxMove (by omega)
    · rw [← hg']
      exact val_boxMove_mul_gapIdem hQ lam hN π' h' hi'

end FloerLinks.Webster.CupMiddle

end
