import Canon.FoamCategories.Webster.Proofs.RedOrder.Origin
import Canon.Lemmas.FloerLinks.Webster.CrossingValue
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Graded dimensions as values of a crossing

For red colours that occur once, in any order, the graded dimension modulo red dots between two
colour sequences is a power of the root of `q` times the value of the recursion `crossingValue`:
both satisfy the same recursion at the last letter of the first sequence.

## Main definitions

* `FloerLinks.Webster.RedOrder.valueScale`: the exponent of the power.

## Main statements

* `FloerLinks.Webster.RedOrder.eval₂_seqGdim_eq_crossingValue`: the comparison.
-/

noncomputable section

namespace FloerLinks.Webster.RedOrder

universe u v w

open Canon Canon.Stendhal
open LaurentPolynomial (T eval₂)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} (C : _root_.QuantumGroup.CartanDatum I) (L' : ℕ → I → ℤ)

/-- The exponent of the root of `q` between a graded dimension and the value of the recursion,
for a word listed from its right end. -/
def valueScale (N : ℤ) : List (I ⊕ ℕ) → ℤ
  | [] => 0
  | .inl j :: s => valueScale N s + N * C.d j * (1 - lettersWeight C L' s j)
  | .inr _ :: s => valueScale N s

/-- `[m choose 1]` is the quantum integer `[m]`. -/
theorem qBinomialInt_one_eq {R : Type w} [CommRing R] {v : Rˣ} {m : ℤ} :
    _root_.QuantumGroup.qBinomialInt v m 1 = _root_.QuantumGroup.qInt v m := by
  rw [_root_.QuantumGroup.qBinomialInt]
  split_ifs with h
  · rw [_root_.QuantumGroup.qBinomial_one_right, Int.toNat_of_nonneg h]
  · rw [show (-m).toNat + 1 - 1 = (-m).toNat by omega, _root_.QuantumGroup.qBinomial_one_right,
      Int.toNat_of_nonneg (by omega), _root_.QuantumGroup.qInt_neg]
    ring

/-- The ways to erase a letter are indexed by its positions. -/
theorem sum_lowerTerms {A : Type*} [AddCommMonoid A] (j : I) :
    ∀ (x : I → ℤ) (u : List (I ⊕ ℕ)) (g : ℤ → List (I ⊕ ℕ) → A),
      ((lowerTerms C L' j x u).map fun t => g t.1 t.2).sum =
        ∑ a ∈ Finset.range u.length, if u[a]? = some (.inl j) then
          g ((x + lettersWeight C L' (u.take a)) j) (u.eraseIdx a) else 0
  | x, [], g => by simp [lowerTerms]
  | x, b :: u, g => by
    have h := sum_lowerTerms j (x + letterWeight C L' b) u fun m r => g m (b :: r)
    rw [lowerTerms, List.map_append, List.sum_append, List.map_map, List.length_cons,
      Finset.sum_range_succ', add_comm (∑ _ ∈ _, _)]
    simp only [Function.comp_def, h, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.take_zero, List.take_succ_cons, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
      lettersWeight_cons, lettersWeight_nil, add_zero, add_assoc, Option.some.injEq]
    by_cases hb : b = .inl j <;> simp [hb]

variable {D : Canon.CartanDatum I} {L : ℕ → I → ℕ} (hA : ∀ i j, C.cartan i j = D.a i j)
  (hd : ∀ i, C.d i = D.d i) (hL : ∀ m i, L' m i = L m i)

include hA hL in
/-- A black colour pairs with a word as minus its weight. -/
theorem sum_map_a_eq_neg_lettersWeight (j : I) : ∀ u : List (I ⊕ ℕ),
    (u.map ((redDatum D L).a (.inl j))).sum = -lettersWeight C L' u j
  | [] => by simp
  | b :: u => by
    rw [List.map_cons, List.sum_cons, sum_map_a_eq_neg_lettersWeight j u, lettersWeight_cons,
      Pi.add_apply, neg_add]
    rcases b with i | m <;> simp [redDatum, letterWeight, hA, hL]

include hd hL in
/-- A red colour pairs with the other colours as its exponent. -/
theorem sum_map_a_eq_redLetterExponent (N : ℤ) (c : ℕ) : ∀ u : List (I ⊕ ℕ), .inr c ∉ u →
    N * (u.map ((redDatum D L).a (.inr c))).sum = redLetterExponent C L' N c u
  | [], _ => by simp [redLetterExponent]
  | b :: u, h => by
    rw [List.map_cons, List.sum_cons, mul_add,
      sum_map_a_eq_redLetterExponent N c u fun hu => h (List.mem_cons_of_mem _ hu)]
    rcases b with i | m
    · simp [redLetterExponent, redDatum, hd, hL]
      ring
    · have hne : c ≠ m := fun e => h (by simp [e])
      simp [redLetterExponent, redDatum, hne]

variable {k : Type v} [Field k] (P : KLRParameters D k) {R : Type w} [CommRing R] (z : Rˣ) (N : ℤ)

include hA hd hL in
/-- **The graded dimension is the value of the recursion.** For red colours that occur at most
once, in any order in both sequences, and a parameter at which `q_i - q_i⁻¹` are regular. -/
theorem eval₂_seqGdim_eq_crossingValue (o : Fin 1 → I ⊕ ℕ → ℕ) (hblack : ∀ i, o 0 (.inl i) = 0)
    (hred : ∀ m, o 0 (.inr m) = 1)
    (hreg : ∀ i, IsLeftRegular
      ((((z ^ N) ^ C.d i : Rˣ) : R) - ((((z ^ N) ^ C.d i)⁻¹ : Rˣ) : R)))
    {μ : I ⊕ ℕ →₀ ℕ} (hμ : ∀ m, μ (.inr m) ≤ 1) (s t : KLR.Seq μ) :
    eval₂ (Int.castRingHom R) (z ^ (-N))
        (seqGdim (redParameters P L) o (Set.range Sum.inr) s t) =
      ((z ^ valueScale C L' N s.1.reverse : Rˣ) : R) *
        crossingValue C L' z N s.1.reverse t.1 := by
  suffices key : ∀ (l : List (I ⊕ ℕ)) (μ : I ⊕ ℕ →₀ ℕ), (∀ m, μ (.inr m) ≤ 1) →
      ∀ s t : KLR.Seq μ, s.1.reverse = l →
        eval₂ (Int.castRingHom R) (z ^ (-N))
            (seqGdim (redParameters P L) o (Set.range Sum.inr) s t) =
          ((z ^ valueScale C L' N l : Rˣ) : R) * crossingValue C L' z N l t.1 from
    key _ μ hμ s t rfl
  intro l
  induction l with
  | nil =>
    intro μ _ s t hs
    have h0 : μ = 0 := by
      have := s.2
      rw [List.reverse_eq_nil_iff.1 hs, Multiset.coe_nil, eq_comm,
        Finsupp.toMultiset_eq_iff] at this
      simpa using this
    have ht : t.1 = [] := by
      subst h0
      exact Multiset.coe_eq_zero _ |>.1 (t.2.trans (map_zero _))
    rw [seqGdim_eq_one h0, ht]
    simp [valueScale, crossingValue]
  | cons b l ih =>
    intro μ hμ s t hs
    have hsb : s.1 = l.reverse ++ [b] := by simpa using congrArg List.reverse hs
    obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + Finsupp.single b 1 := by
      refine ⟨μ - Finsupp.single b 1, (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.2 ?_)).symm⟩
      rw [Nat.one_le_iff_ne_zero, ← Finsupp.count_toMultiset, ← s.2, Multiset.coe_count, hsb]
      simp [List.count_append]
    have hν : ((l.reverse : List _) : Multiset (I ⊕ ℕ)) = Finsupp.toMultiset ν := by
      have := s.2
      rw [hsb, map_add, Finsupp.toMultiset_single, one_smul, ← Multiset.coe_add,
        Multiset.coe_singleton] at this
      exact add_right_cancel this
    let s' : KLR.Seq ν := ⟨l.reverse, hν⟩
    obtain rfl : s = seqSnoc s' b := KLR.Seq.ext hsb
    have hμ' : ∀ m, ν (.inr m) ≤ 1 := fun m => by
      have := hμ m
      rw [Finsupp.add_apply] at this
      omega
    have hs' : s'.1.reverse = l := List.reverse_reverse l
    have hS : ∀ i ∈ Set.range (Sum.inr : ℕ → I ⊕ ℕ),
        (ν + Finsupp.single b 1 : I ⊕ ℕ →₀ ℕ) i ≤ 1 := by
      rintro _ ⟨m, rfl⟩
      exact hμ m
    cases b with
    | inl j =>
      have hrec := congrArg (eval₂ (Int.castRingHom R) (z ^ (-N)))
        (one_sub_mul_seqGdim_snoc (P := redParameters P L) (lam := o) (S := Set.range Sum.inr)
          hS (by simp) s' t)
      simp only [map_mul, map_sub, map_one, map_sum, LaurentPolynomial.eval₂_T] at hrec
      have hperm : ∀ a, ∀ ha : t.1[a]? = some (Sum.inl j),
          lettersWeight C L' (t.1.eraseIdx a) = lettersWeight C L' l := fun a ha => by
        have h1 : (t.1.eraseIdx a).Perm l :=
          (Multiset.coe_eq_coe.1 ((seqErase t a ha).2.trans hν.symm)).trans
            (List.reverse_perm l)
        exact (h1.map _).sum_eq
      set v := (z ^ N) ^ C.d j with hv
      have hscale : ((z ^ (N * C.d j * (1 - lettersWeight C L' l j)) : Rˣ) : R) *
          (1 - ((z ^ (-N)) ^ (2 * ((redDatum D L).d (Sum.inl j) : ℤ)) : Rˣ).1) =
          ((z ^ (-(N * C.d j * lettersWeight C L' l j)) : Rˣ) : R) *
            ((v : R) - ((v⁻¹ : Rˣ) : R)) := by
        simp only [mul_sub, mul_one, hv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← Units.val_mul,
          ← zpow_add, show (redDatum D L).d (Sum.inl j) = C.d j from (hd j).symm]
        ring_nf
      have hreg' : IsLeftRegular (1 - ((z ^ (-N)) ^ (2 * ((redDatum D L).d (Sum.inl j) : ℤ)) :
          Rˣ).1) := by
        refine IsLeftRegular.of_mul (a := ((z ^ (N * C.d j * (1 - lettersWeight C L' l j)) : Rˣ) : R))
          ?_
        rw [hscale]
        exact (Units.isRegular _).left.mul (hreg j)
      apply hreg'
      dsimp only
      rw [hrec, valueScale, crossingValue, sum_lowerTerms C L' j 0 t.1
        (fun m r => _root_.QuantumGroup.qBinomialInt v m 1 * crossingValue C L' z N l r),
        zpow_add, Units.val_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · rw [map_mul, map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T,
          ih ν hμ' s' (seqErase t a ha) hs', qBinomialInt_one_eq, zero_add]
        have e₁ : cycleExponent (redDatum D L) t.1 (.inl j) a = (C.d j : ℤ) *
            (lettersWeight C L' l j - lettersWeight C L' (t.1.take a) j) := by
          rw [cycleExponent, sum_map_a_eq_neg_lettersWeight C L' hA hL,
            sum_map_a_eq_neg_lettersWeight C L' hA hL, hperm a ha, hd j]
          simp [redDatum]
          ring
        have e₂ : relationExponent (redDatum D L) o t.1 (.inl j) a = (C.d j : ℤ) *
            (lettersWeight C L' l j + lettersWeight C L' (t.1.take a) j) := by
          rw [relationExponent, sum_map_a_eq_neg_lettersWeight C L' hA hL,
            sum_map_a_eq_neg_lettersWeight C L' hA hL, hperm a ha, hd j, hblack]
          simp [redDatum]
          exact Or.inl (by ring)
        have hq := _root_.QuantumGroup.sub_inv_mul_qInt v (lettersWeight C L' (t.1.take a) j)
        have hdiff : (((z ^ (-N)) ^ cycleExponent (redDatum D L) t.1 (.inl j) a : Rˣ) : R) -
            (((z ^ (-N)) ^ relationExponent (redDatum D L) o t.1 (.inl j) a : Rˣ) : R) =
            ((z ^ (-(N * C.d j * lettersWeight C L' l j)) : Rˣ) : R) *
              (((v ^ lettersWeight C L' (t.1.take a) j : Rˣ) : R) -
                ((v ^ (-lettersWeight C L' (t.1.take a) j) : Rˣ) : R)) := by
          rw [e₁, e₂]
          simp only [mul_sub, hv, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
          ring_nf
        rw [hdiff, ← hq, show (seqErase t a ha).1 = t.1.eraseIdx a from rfl]
        linear_combination (-((z ^ valueScale C L' N l : Rˣ) : R) *
          _root_.QuantumGroup.qInt v (lettersWeight C L' (t.1.take a) j) *
          crossingValue C L' z N l (t.1.eraseIdx a)) * hscale
      · simp
    | inr c =>
      obtain ⟨a, ha⟩ : ∃ a, t.1[a]? = some (Sum.inr c) := by
        have hc : (Sum.inr c : I ⊕ ℕ) ∈ ((t.1 : List _) : Multiset (I ⊕ ℕ)) := by
          rw [t.2, map_add]
          simp
        exact List.mem_iff_getElem?.1 hc
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 ha
      have hsplit : t.1 = t.1.take a ++ Sum.inr c :: t.1.drop (a + 1) :=
        ((List.take_append_drop a t.1).symm.trans (by rw [List.drop_eq_getElem_cons hlt])).trans
          (congrArg (fun x => t.1.take a ++ x :: t.1.drop (a + 1)) hget)
      have hnot : (Sum.inr c : I ⊕ ℕ) ∉ t.1.eraseIdx a := fun hmem => by
        rw [← Multiset.mem_coe, show ((t.1.eraseIdx a : List _) : Multiset (I ⊕ ℕ)) =
          Finsupp.toMultiset ν from (seqErase t a ha).2, ← Multiset.count_pos,
          Finsupp.count_toMultiset] at hmem
        have := hμ c
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
        omega
      rw [List.eraseIdx_eq_take_drop_succ, List.mem_append, not_or] at hnot
      rw [seqGdim_snoc_of_mem hS (Set.mem_range_self c) (hred c) s' t ha, map_mul,
        LaurentPolynomial.eval₂_T, ih ν hμ' s' (seqErase t a ha) hs', valueScale]
      conv_rhs => rw [hsplit, crossingValue_inr_cons C L' z N l hnot.1]
      rw [show (seqErase t a ha).1 = t.1.take a ++ t.1.drop (a + 1) from
        List.eraseIdx_eq_take_drop_succ _ _]
      have hexp : cycleExponent (redDatum D L) t.1 (.inr c) a =
          -((t.1.drop (a + 1)).map ((redDatum D L).a (.inr c))).sum := by
        rw [cycleExponent, List.eraseIdx_eq_take_drop_succ, List.map_append, List.sum_append]
        simp [redDatum]
      rw [hexp, ← zpow_mul, neg_mul_neg,
        sum_map_a_eq_redLetterExponent C L' hd hL N c _ hnot.2]
      ring

end FloerLinks.Webster.RedOrder

end
