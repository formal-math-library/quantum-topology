import Canon.FoamCategories.Webster.Proofs.CupSlide.GapBack
import Canon.FoamCategories.Webster.Proofs.CupSlide.GapValuesBack
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepGenerators
import Canon.FoamCategories.Webster.Proofs.RedKLR.EdgeMiddleBack
import Canon.Lemmas.FloerLinks.Webster.BraidingCompose

/-!
# Dots and crossings above a cup and the pass of a red strand back under its box

Take a class of a cup times an element of the diagrams of crossed red strands whose value is the
pass of the strand on the left of the gap to the other side. Above it a dot, a crossing away from
the gap and the two crossings at the gap are, below the class, the same generators at the bottom,
where the gap is the one before, up to the scalar of the black strand that the gap passes.

## Main statements

* `FloerLinks.Webster.CupMiddle.dotPos_smul_passBack`,
  `FloerLinks.Webster.CupMiddle.crossPos_smul_passBack_far`,
  `FloerLinks.Webster.CupMiddle.crossPos_smul_passBack_right`,
  `FloerLinks.Webster.CupMiddle.crossPos_smul_passBack_left`: the generators.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.RedKLR

open Canon.KLR

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {μ μ' : I →₀ ℕ} {R : Set I} {q n : ℕ}

/-- What factors through the right edge is that for an equal content. -/
theorem weightCast_mem_edgeSpanBack (e : μ = μ') {y : KLRAlgebra P μ}
    (hy : y ∈ edgeSpanBack P μ R q n) : weightCast P e y ∈ edgeSpanBack P μ' R q n := by
  subst e
  exact hy

end FloerLinks.Webster.RedKLR

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (extParams RedAlgebra redContent redCount)
open Canon.KLR (passLetters crossingWord)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

/-- The word of a pass to the left is the reversed word of a pass. -/
theorem range'_eq_passLetters_reverse (q n : ℕ) :
    List.range' q n = (passLetters q n).reverse := by
  rw [← reverse_map_range_eq_passLetters, ← List.map_reverse, List.reverse_reverse,
    List.range'_eq_map_range]

/-- A scalar below an element stands apart. -/
theorem op_smul_smul_eq {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [AddCommMonoid M] [Module Aᵐᵒᵖ M] (c : k) (X : A) (m : M) :
    op (c • X) • m = op (algebraMap k A c) • op X • m := by
  rw [smul_smul, ← op_mul, Algebra.smul_def, Algebra.commutes]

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

/-- Scalars pass between the class and the diagrams. -/
theorem prodTmul_algebraMap_smul (c : k) (γ : (cupBimodule C Q D w lam' j ν).carrier)
    (b : BraidingBimodule Q lam' σ (ν + capContent C w lam' j)) :
    prodTmul (cupBimodule C Q D w lam' j ν)
        (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
        (op (algebraMap k (TensorProductAlgebra Q lam' (ν + capContent C w lam' j)) c) • γ) b =
      op (algebraMap k (TensorProductAlgebra Q (lam' ∘ ⇑σ⁻¹) (ν + capContent C w lam' j)) c) •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j)) γ b := by
  refine (prodTmul_op_smul _ _ _ _ _).trans (Eq.trans ?_ (op_smul_prodTmul _ _ _ _ _).symm)
  exact congrArg _ ((algebraMap_smul_braiding Q c b).trans (op_algebraMap_smul_braiding Q c b).symm)

include hg hcap hπ hord in
/-- Diagrams whose values are words above middle arrangements agree below a class when the words
agree modulo the black strands at the right edge of the box. -/
theorem prodTmul_gapClass_congr_wordsBack
    {t : StendhalTriple (lam' ∘ gapSkip j) ν} {P : ℕ} (hP : P ≤ t.word.length)
    (hr : redCount (t.word.take P) = j) {W : List (Option I)} {P' : ℕ}
    {u u' : RedAlgebra hQ.toOther lam N}
    (hu : ∀ s : Canon.KLR.Seq (redContent N (l + 2)),
      (u - u') * Canon.KLR.e _ s ∈ edgeSpanBack _ _ (Set.range Sum.inr) P
        (Multiset.card (capContent C w lam' j) + 2))
    {b b' : BraidingBimodule Q lam' σ (ν + capContent C w lam' j)}
    (hb : (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        braidingValue hQ lam hN π σ h b =
      (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        colourValue hQ.toOther lam N u *
          (algebraValue hQ lam hN π' h' (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' W P')).val)
    (hb' : (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        braidingValue hQ lam hN π σ h b' =
      (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        colourValue hQ.toOther lam N u' *
          (algebraValue hQ lam hN π' h' (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' W P')).val) :
    prodTmul (cupBimodule C Q D w lam' j ν)
        (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
        (gapClass C Q D w lam' j t P) b =
      prodTmul (cupBimodule C Q D w lam' j ν)
        (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
        (gapClass C Q D w lam' j t P) b' := by
  refine prodTmul_gapClass_congr_words_of_mem hg hN hQ h hcap hπ hord hP hr h' hN
    (fun x _ hp s => inMiddle_mul_mem_of_mem_edgeSpanBack (R := Set.range Sum.inr)
      (fun t L c ht hc v => ?_) ?_ ?_) hb hb'
  · rcases c with i | m
    · exact mul_e_mem_pairKilled_of_last hg hQ h
        (pairEquiv π g hQ.toOther h (middleUnit C Q w lam' j hg hQ) * v) ht
    · exact absurd ⟨m, rfl⟩ hc
  · rw [size_pairBox]
    omega
  · rw [size_gapLeft, size_pairBox, hp, Canon.KLR.size, hg]
    have := weightCast_mem_edgeSpanBack (gapContent_eq π x hg hN).symm (hu s)
    convert this using 1
    exact (Canon.KLR.weightCast _ _).injective (by
      rw [AlgEquiv.apply_symm_apply, Canon.KLR.weightCast_weightCast])

variable {t : StendhalTriple (lam' ∘ gapSkip j) ν} {q : ℕ}
  {θ θ' : BraidingBimodule Q lam' σ (ν + capContent C w lam' j)}

include hg hcap hπ hord hn hg'

omit hg' in
/-- **A dot** above a class and a pass back is the dot at the bottom. -/
theorem dotPos_smul_passBack (hq : q < t.word.length)
    (hr : redCount (t.word.take (q + 1)) = j) (p : ℕ)
    (hθ : gapIdem (ν := ν + capContent C w lam' j) Q lam' (capContent C w lam' j)
        t.word (q + 1) • θ = θ)
    (hθv : braidingValue hQ lam hN π σ h θ = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (List.range' q (n₀ + 2))) *
      (algebraValue hQ lam hN π' h' (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' t.word q)).val) :
    dotPos (ν := ν) Q (lam' ∘ gapSkip j) p •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j t (q + 1)) θ =
      op (dotPos (ν := ν + capContent C w lam' j) Q (lam' ∘ ⇑σ⁻¹) (boxShiftPos q n₀ p)) •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j t (q + 1)) θ := by
  subst hn
  set n := Multiset.card (capContent C w lam' j) with hn
  have hsize := size_redContent_eq (w := w) hN hn.symm t
  refine (smul_prodTmul _ _ _ _ _).trans ?_
  rw [dotPos_smul_gapClass hq hr, ← hn]
  refine (prodTmul_op_smul _ _ _ _ _).trans (Eq.trans ?_ (op_smul_prodTmul _ _ _ _ _).symm)
  refine prodTmul_gapClass_congr_wordsBack hg hN hQ h hcap hπ h' hord hq hr
    (u := Canon.KLR.x _ _ (boxShiftPos (q + 1) n p) *
      crossingWord _ _ (List.range' q (n + 2)))
    (u' := crossingWord _ _ (List.range' q (n + 2)) * Canon.KLR.x _ _ (boxShiftPos q n p))
    (g' := g') (W := t.word) (P' := q) (fun s => ?_)
    (mul_val_eq_mul_colourValue hQ (braidingValue_smul_word hQ lam hN h hθ
      (gapIdem_mul_dotPos _ _ _ _) (val_dotPos_mul_gapIdem hQ lam hN π h _) hθv).2)
    (mul_val_eq_mul_colourValue hQ (braidingValue_op_smul_word hQ lam hN h hπ h'
      (gapIdem_mul_dotPos _ _ _ _) (val_dotPos_mul_gapIdem hQ lam hN π' h' _) hθv))
  rw [range'_eq_passLetters_reverse]
  rcases lt_trichotomy p q with hp | rfl | hp
  · simp only [boxShiftPos, if_pos hp, if_pos (Nat.lt_succ_of_lt hp)]
    rw [(commute_x_crossingWord fun b hb => by
      have := Canon.KLR.mem_passLetters (List.mem_reverse.1 hb); omega).eq, sub_self, zero_mul]
    exact zero_mem _
  · simp only [boxShiftPos, if_neg (lt_irrefl p), if_pos (Nat.lt_succ_self p), ← hn]
    exact x_mul_passBack_sub_mem'
      (fun c hc => RedOrder.redContent_inr_le_one hc) (by omega) s
  · simp only [boxShiftPos, if_neg (show ¬p < q by omega), if_neg (show ¬p < q + 1 by omega)]
    rw [(commute_x_crossingWord fun b hb => by
      have := Canon.KLR.mem_passLetters (List.mem_reverse.1 hb); omega).eq, sub_self, zero_mul]
    exact zero_mem _

/-- **A crossing away from the gap** above a class and a pass back is the crossing at the bottom
below the class and the pass of the exchanged arrangement. -/
theorem crossPos_smul_passBack_far (hq : q < t.word.length)
    (hr : redCount (t.word.take (q + 1)) = j) {p : ℕ} (hpq : p ≠ q) (hpq' : p + 1 ≠ q)
    {x y : Option I} (hx : t.word[p]? = some x) (hy : t.word[p + 1]? = some y)
    (hxy : x ≠ none ∨ y ≠ none)
    (hθ : gapIdem (ν := ν + capContent C w lam' j) Q lam' (capContent C w lam' j)
        t.word (q + 1) • θ = θ)
    (hθv : braidingValue hQ lam hN π σ h θ = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (List.range' q (n₀ + 2))) *
      (algebraValue hQ lam hN π' h' (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' t.word q)).val)
    (hθ'v : braidingValue hQ lam hN π σ h θ' = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (List.range' q (n₀ + 2))) *
      (algebraValue hQ lam hN π' h' (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' (t.swapPos p).word q)).val) :
    crossPos (ν := ν) Q (lam' ∘ gapSkip j) p •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j t (q + 1)) θ =
      op (crossPos (ν := ν + capContent C w lam' j) Q (lam' ∘ ⇑σ⁻¹) (boxShiftPos q n₀ p)) •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j (t.swapPos p) (q + 1)) θ' := by
  subst hn
  set n := Multiset.card (capContent C w lam' j) with hn
  have hlen : (t.swapPos p).word.length = t.word.length := by simp
  refine (smul_prodTmul _ _ _ _ _).trans ?_
  rw [crossPos_smul_gapClass hq hr (by omega), ← hn]
  refine (prodTmul_op_smul _ _ _ _ _).trans (Eq.trans ?_ (op_smul_prodTmul _ _ _ _ _).symm)
  refine prodTmul_gapClass_congr_wordsBack hg hN hQ h hcap hπ h' hord (hlen ▸ hq)
    (by rw [word_swapPos, redCount_take_swapAt _ (by omega), hr])
    (u := Canon.KLR.tau _ _ (boxShiftPos (q + 1) n p) *
      crossingWord _ _ (List.range' q (n + 2)))
    (u' := crossingWord _ _ (List.range' q (n + 2)) * Canon.KLR.tau _ _ (boxShiftPos q n p))
    (g' := g') (W := t.word) (P' := q) (fun s => ?_)
    (mul_val_eq_mul_colourValue hQ (braidingValue_smul_word hQ lam hN h hθ
      (gapIdem_swapAt_mul_crossPos hq (by omega))
      (val_crossPos_mul_gapIdem hQ lam hN π h hq (by omega) hx hy hxy) hθv).2)
    (mul_val_eq_mul_colourValue hQ (braidingValue_op_smul_word hQ lam hN h hπ h'
      (by rw [word_swapPos, ← hg']; exact gapIdem_swapAt_mul_crossPos hq.le hpq')
      (by rw [← hg']; exact val_crossPos_mul_gapIdem hQ lam hN π' h' hq.le hpq' hx hy hxy)
      hθ'v))
  rw [(commute_tau_crossingWord_of_far fun b hb => by
      have := List.mem_range'_1.1 hb; simp only [boxShiftPos]; split_ifs <;> omega).eq,
    show boxShiftPos (q + 1) n p = boxShiftPos q n p by
      simp only [boxShiftPos]; split_ifs <;> omega, sub_self, zero_mul]
  exact zero_mem _

/-- **The crossing of the strand with a black one on its right.** -/
theorem crossPos_smul_passBack_right (hr : redCount (t.word.take (q + 1)) = j)
    (hq : t.word[q]? = some none) {i : I} (hi : t.word[q + 1]? = some (some i))
    (hθ : gapIdem (ν := ν + capContent C w lam' j) Q lam' (capContent C w lam' j)
        t.word (q + 1) • θ = θ)
    (hθv : braidingValue hQ lam hN π σ h θ = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (List.range' q (n₀ + 2))) *
      (algebraValue hQ lam hN π' h' (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' t.word q)).val)
    (hθ'v : braidingValue hQ lam hN π σ h θ' = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (List.range' (q + 1) (n₀ + 2))) *
      (algebraValue hQ lam hN π' h'
        (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' (t.swapPos q).word (q + 1))).val) :
    crossPos (ν := ν) Q (lam' ∘ gapSkip j) q •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j t (q + 1)) θ =
      op ((capScalar C Q w lam' j i)⁻¹ •
          (crossList (ν := ν + capContent C w lam' j) Q (lam' ∘ ⇑σ⁻¹)
              ((List.range (n₀ + 2)).map (q + ·)) *
            crossPos Q (lam' ∘ ⇑σ⁻¹) (q + (n₀ + 2)))) •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j (t.swapPos q) (q + 2)) θ' := by
  subst hn
  set n := Multiset.card (capContent C w lam' j) with hn
  have hsize := size_redContent_eq (w := w) hN hn.symm t
  have h2 : q + 1 < t.word.length := (List.getElem?_eq_some_iff.1 hi).1
  have hlen : (t.swapPos q).word.length = t.word.length := by simp
  have hi' : (t.swapPos q).word[q]? = some (some i) := by
    rw [getElem?_swapPos_left t (by simpa using h2), hi]
  have hr₂ : redCount (t.word.take (q + 2)) = j := by
    rw [List.take_add_one, hi, Option.toList_some, Canon.Stendhal.redCount_append, hr]
    rfl
  have hr' : redCount ((t.swapPos q).word.take (q + 2)) = j := by
    rw [word_swapPos, redCount_take_swapAt _ (by omega), hr₂]
  set c := (capScalar C Q w lam' j i)⁻¹
  refine (smul_prodTmul _ _ _ _ _).trans ?_
  rw [gapClass_eq_moveBack_smul hi hr, ← hn, smul_comm,
    crossPos_smul_gapClass h2 hr₂ (by omega), smul_smul, ← op_mul, mul_smul_comm,
    op_smul_smul_eq c, op_smul_smul_eq c]
  refine (prodTmul_algebraMap_smul c _ _).trans (congrArg _ ?_)
  refine (prodTmul_op_smul _ _ _ _ _).trans (Eq.trans ?_ (op_smul_prodTmul _ _ _ _ _).symm)
  refine prodTmul_gapClass_congr_wordsBack hg hN hQ h hcap hπ h' hord (by omega) hr'
    (u := Canon.KLR.tau _ _ q * (crossingWord _ _ (List.range' (q + 1) (n + 2)) *
      crossingWord _ _ (List.range' q (n + 2))))
    (u' := crossingWord _ _ (List.range' (q + 1) (n + 2)) *
      crossingWord _ _ (List.range' q (n + 2)) * Canon.KLR.tau _ _ (q + (n + 2)))
    (g' := g') (W := t.word) (P' := q) (fun s => ?_) ?_ ?_
  · rw [range'_eq_passLetters_reverse, range'_eq_passLetters_reverse]
    exact tau_mul_passPairBack_sub_mem (fun c hc => RedOrder.redContent_inr_le_one hc) s
      (by omega)
  · erw [← smul_smul]
    obtain ⟨hb, hbv⟩ := braidingValue_smul_word hQ lam hN h hθ
      (gapIdem_succ_mul_crossList (g := capContent C w lam' j) (W := t.word) (P := q + 1)
        (by omega))
      (val_crossList_range_mul_gapIdem π hQ lam hN h hi) hθv
    refine mul_val_eq_mul_colourValue hQ (braidingValue_smul_word hQ lam hN h hb
      (gapIdem_swapAt_mul_crossPos (W := t.word) (by omega) (by omega)) ?_ hbv).2
    have := val_crossPos_mul_gapIdem hQ lam hN π h (P := q + 2) (p := q)
      (g := capContent C w lam' j) (W := t.word) (by omega) (by omega) hq hi (.inr (by simp))
    simpa [boxShiftPos] using this
  · erw [op_mul, ← smul_smul]
    refine mul_val_eq_mul_colourValue hQ (braidingValue_op_smul_word hQ lam hN h hπ h' ?_ ?_
      (braidingValue_op_smul_word hQ lam hN h hπ h'
        (E' := gapIdem Q (lam' ∘ ⇑σ⁻¹) g' (t.swapPos q).word q) ?_ ?_ hθ'v))
    · have := gapIdem_swapAt_mul_crossPos (ν := ν + capContent C w lam' j) (g := g') (Q := Q)
        (lam := lam' ∘ ⇑σ⁻¹) (W := t.word) (P := q) (p := q) (by omega) (by omega)
      simpa [boxShiftPos, word_swapPos, hg'] using this
    · have := val_crossPos_mul_gapIdem hQ lam hN π' h' (P := q) (p := q) (g := g')
        (W := t.word) (by omega) (by omega) hq hi (.inr (by simp))
      simpa [boxShiftPos, hg'] using this
    · rw [← hg']
      exact gapIdem_succ_mul_crossList (by omega)
    · rw [← hg']
      exact val_crossList_range_mul_gapIdem π' hQ lam hN h' hi'

/-- **The crossing of the strand with a black one on its left.** -/
theorem crossPos_smul_passBack_left {p : ℕ} (hr : redCount (t.word.take (p + 2)) = j) {i : I}
    (hi : t.word[p]? = some (some i)) (hq : t.word[p + 1]? = some none)
    (hθ : gapIdem (ν := ν + capContent C w lam' j) Q lam' (capContent C w lam' j)
        t.word (p + 2) • θ = θ)
    (hθv : braidingValue hQ lam hN π σ h θ = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (List.range' (p + 1) (n₀ + 2))) *
      (algebraValue hQ lam hN π' h' (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' t.word (p + 1))).val)
    (hθ' : gapIdem (ν := ν + capContent C w lam' j) Q lam' (capContent C w lam' j)
        (t.swapPos p).word (p + 1) • θ' = θ')
    (hθ'v : braidingValue hQ lam hN π σ h θ' = colourValue hQ.toOther lam N
        (crossingWord (extParams hQ.toOther lam) _ (List.range' p (n₀ + 2))) *
      (algebraValue hQ lam hN π' h'
        (gapIdem Q (lam' ∘ ⇑σ⁻¹) g' (t.swapPos p).word p)).val) :
    crossPos (ν := ν) Q (lam' ∘ gapSkip j) p •
        op (crossList (ν := ν + capContent C w lam' j) Q (lam' ∘ ⇑σ⁻¹)
          ((List.range (n₀ + 2)).map (p + ·))) •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j t (p + 2)) θ =
      op (capScalar C Q w lam' j i • crossPos (ν := ν + capContent C w lam' j) Q
          (lam' ∘ ⇑σ⁻¹) (p + (n₀ + 2))) •
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j (t.swapPos p) (p + 1)) θ' := by
  subst hn
  set n := Multiset.card (capContent C w lam' j) with hn
  have hsize := size_redContent_eq (w := w) hN hn.symm t
  have h2 : p + 1 < t.word.length := (List.getElem?_eq_some_iff.1 hq).1
  have hlen : (t.swapPos p).word.length = t.word.length := by simp
  have hi' : (t.swapPos p).word[p + 1]? = some (some i) := by
    rw [getElem?_swapPos_right t (by simpa using h2), hi]
  have hr₂ : redCount ((t.swapPos p).word.take (p + 2)) = j := by
    rw [word_swapPos, redCount_take_swapAt _ (by omega), hr]
  have hr₁ : redCount ((t.swapPos p).word.take (p + 1)) = j := by
    rw [List.take_add_one, hi', Option.toList_some, Canon.Stendhal.redCount_append] at hr₂
    simpa using hr₂
  set c := capScalar C Q w lam' j i
  refine ((congrArg _ (op_smul_prodTmul _ _ _ _ _)).trans (smul_prodTmul _ _ _ _ _)).trans ?_
  rw [crossPos_smul_gapClass h2 hr (by omega), Algebra.smul_def c, op_mul, ← smul_smul]
  refine (prodTmul_op_smul _ _ _ _ _).trans
    (Eq.trans ?_ (congrArg _ (prodTmul_algebraMap_smul c _ _)))
  rw [gapClass_moveBack hi' hr₁, ← hn]
  refine Eq.trans ?_ ((congrArg _ (prodTmul_op_smul _ _ _ _ _)).trans
    (op_smul_prodTmul _ _ _ _ _)).symm
  refine prodTmul_gapClass_congr_wordsBack hg hN hQ h hcap hπ h' hord (by omega) hr₂
    (u := Canon.KLR.tau _ _ p * (crossingWord _ _ (List.range' (p + 1) (n + 2)) *
      crossingWord _ _ (List.range' p (n + 2))))
    (u' := crossingWord _ _ (List.range' (p + 1) (n + 2)) *
      crossingWord _ _ (List.range' p (n + 2)) * Canon.KLR.tau _ _ (p + (n + 2)))
    (g' := g') (W := t.word) (P' := p) (fun s => ?_) ?_ ?_
  · rw [range'_eq_passLetters_reverse, range'_eq_passLetters_reverse]
    exact tau_mul_passPairBack_sub_mem (fun c hc => RedOrder.redContent_inr_le_one hc) s
      (by omega)
  · refine mul_val_eq_mul_colourValue hQ (braidingValue_smul_word hQ lam hN h ?_
      (gapIdem_swapAt_mul_crossPos (W := t.word) (by omega) (by omega)) ?_
      (braidingValue_op_smul_word hQ lam hN h hπ h'
        (E' := gapIdem Q (lam' ∘ ⇑σ⁻¹) g' t.word p) ?_ ?_ hθv)).2
    · rw [smul_comm, hθ]
    · have := val_crossPos_mul_gapIdem hQ lam hN π h (P := p + 2) (p := p)
        (g := capContent C w lam' j) (W := t.word) (by omega) (by omega) hi hq (.inl (by simp))
      simpa [boxShiftPos] using this
    · rw [← hg']
      exact gapIdem_succ_mul_crossList (by omega)
    · rw [← hg']
      exact val_crossList_range_mul_gapIdem π' hQ lam hN h' hi
  · refine mul_val_eq_mul_colourValue hQ (braidingValue_op_smul_word hQ lam hN h hπ h'
      (E' := gapIdem Q (lam' ∘ ⇑σ⁻¹) g' t.word p) ?_ ?_
      (braidingValue_smul_word hQ lam hN h hθ'
        (gapIdem_succ_mul_crossList (W := (t.swapPos p).word) (by omega))
        (val_crossList_range_mul_gapIdem π hQ lam hN h hi') hθ'v).2)
    · have := gapIdem_swapAt_mul_crossPos (ν := ν + capContent C w lam' j) (g := g') (Q := Q)
        (lam := lam' ∘ ⇑σ⁻¹) (W := t.word) (P := p) (p := p) (by omega) (by omega)
      simpa [boxShiftPos, word_swapPos, hg'] using this
    · have := val_crossPos_mul_gapIdem hQ lam hN π' h' (P := p) (p := p) (g := g')
        (W := t.word) (by omega) (by omega) hi hq (.inl (by simp))
      simpa [boxShiftPos, hg'] using this

end FloerLinks.Webster.CupMiddle

end
