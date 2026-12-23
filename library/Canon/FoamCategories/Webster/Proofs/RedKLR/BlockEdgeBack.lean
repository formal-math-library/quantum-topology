/-
A block of strands modulo black strands at its right edge.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.BlockEdge

/-!
# A block of strands modulo black strands at its right edge

The flip of left and right takes the span of a block with a black strand at its left edge to the
one at its right edge and a pass to the right to a pass to the left. A word of crossings takes a
sign that depends only on its length and on the colours at its two ends. So the identities of a
strand that passes the block hold from the other side too.

## Main definitions

* `FloerLinks.Webster.RedKLR.edgeSpanBack`: the span at the right edge.

## Main results

* `FloerLinks.Webster.RedKLR.x_mul_passBack_sub_mem`,
  `FloerLinks.Webster.RedKLR.tau_mul_passBack_sub_mem`: the generators of the block.
* `FloerLinks.Webster.RedKLR.x_mul_passBack_sub_mem'`: the dot of the strand.
* `FloerLinks.Webster.RedKLR.tau_mul_passPairBack_sub_mem`: two strands.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k]

/-! ### The sign of a word under the flip -/

/-- The parity of the number of pairs out of order, for some order of the colours. -/
def orderParity : List I → k
  | [] => 1
  | a :: l => (-1) ^ (l.countP fun b => decide (WellOrderingRel b a)) * orderParity l

/-- The parity is a sign. -/
theorem orderParity_mul_self : ∀ l : List I, orderParity (k := k) l * orderParity l = 1
  | [] => one_mul 1
  | a :: l => by
    rw [orderParity, mul_mul_mul_comm, orderParity_mul_self l, mul_one, ← mul_pow, neg_one_mul,
      neg_neg, one_pow]

/-- An exchange of neighbours changes the parity unless they agree. -/
theorem orderParity_swapAt : ∀ (l : List I) (a : ℕ), a + 1 < l.length →
    orderParity (k := k) (swapAt l a) = -crossingSign l a * orderParity l
  | [], a, h => by simp at h
  | [_], a, h => by simp at h
  | i :: j :: l, 0, _ => by
    rcases trichotomous_of WellOrderingRel i j with hij | rfl | hij
    · have hne : i ≠ j := fun h => irrefl_of WellOrderingRel j (h ▸ hij)
      have hn : ¬WellOrderingRel j i := asymm_of WellOrderingRel hij
      simp [swapAt, orderParity, crossingSign, hij, hn, hne, pow_succ]
      ring
    · simp [swapAt, orderParity, crossingSign]
    · have hne : i ≠ j := fun h => irrefl_of WellOrderingRel i (h ▸ hij)
      have hn : ¬WellOrderingRel i j := asymm_of WellOrderingRel hij
      simp [swapAt, orderParity, crossingSign, hij, hn, hne, pow_succ]
      ring
  | i :: j :: l, a + 1, h => by
    have ih := orderParity_swapAt (j :: l) a (by simpa using h)
    show (-1) ^ (swapAt (j :: l) a).countP _ * orderParity (swapAt (j :: l) a) =
      -crossingSign (i :: j :: l) (a + 1) * ((-1) ^ (j :: l).countP _ * orderParity (j :: l))
    rw [ih, (swapAt_perm (j :: l) a).countP_eq]
    simp only [crossingSign, List.getElem?_cons_succ]
    ring

variable {D : Canon.CartanDatum I} {P : Canon.KLRParameters D k} {μ : I →₀ ℕ}

/-- The sign that the flip gives a word of crossings over a sequence. -/
def wordSign : List ℕ → Canon.KLR.Seq μ → k
  | [], _ => 1
  | a :: c, s => crossingSign (wordSeq c s).1 a * wordSign c s

/-- The sign depends only on the length and the two ends. -/
theorem wordSign_eq : ∀ (w : List ℕ) (s : Canon.KLR.Seq μ), (∀ a ∈ w, a + 1 < size μ) →
    wordSign (k := k) w s = (-1) ^ w.length * (orderParity s.1 * orderParity (wordSeq w s).1)
  | [], s, _ => by simp [wordSign, wordSeq, orderParity_mul_self]
  | a :: c, s, h => by
    rw [wordSign, wordSign_eq c s fun b hb => h b (List.mem_cons_of_mem _ hb)]
    have hl := (wordSeq c s).length_eq
    have hs : orderParity (k := k) (wordSeq (a :: c) s).1 =
        -crossingSign (wordSeq c s).1 a * orderParity (wordSeq c s).1 :=
      orderParity_swapAt _ a (by have := h a (List.mem_cons_self ..); omega)
    rw [hs, List.length_cons, pow_succ]
    ring

/-- The colours after a word of crossings. -/
theorem getElem?_wordSeq : ∀ (w : List ℕ) (s : Canon.KLR.Seq μ), (∀ a ∈ w, a + 1 < size μ) →
    ∀ p, (wordSeq w s).1[wordPerm w p]? = s.1[p]?
  | [], s, _, p => rfl
  | a :: c, s, h, p => by
    have ih := getElem?_wordSeq c s (fun b hb => h b (List.mem_cons_of_mem _ hb)) p
    have hl := (wordSeq c s).length_eq
    have ha := h a (List.mem_cons_self ..)
    rw [← ih]
    show (swapAt (wordSeq c s).1 a)[Equiv.swap a (a + 1) (wordPerm c p)]? = _
    obtain ⟨l₁, l₂, i, j, hM, hl₁⟩ :=
      Canon.KLR.exists_eq_append_of_lt (show a + 1 < (wordSeq c s).1.length by omega)
    rw [hM, ← hl₁, swapAt_append]
    rcases eq_or_ne (wordPerm c p) l₁.length with h0 | h0
    · rw [h0, Equiv.swap_apply_left]; simp
    rcases eq_or_ne (wordPerm c p) (l₁.length + 1) with h1 | h1
    · rw [h1, Equiv.swap_apply_right]; simp
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1, ← swapAt_append l₁ l₂ i j, swapAt_getElem? _ h0 h1]

/-- Words with one permutation end at the same colours. -/
theorem wordSeq_congr {w w' : List ℕ} (hw : ∀ a ∈ w, a + 1 < size μ)
    (hw' : ∀ a ∈ w', a + 1 < size μ) (h : wordPerm w = wordPerm w') (s : Canon.KLR.Seq μ) :
    wordSeq w s = wordSeq w' s :=
  Seq.ext (List.ext_getElem? fun p => by
    obtain ⟨p, rfl⟩ := (wordPerm w).surjective p
    rw [getElem?_wordSeq w s hw, h, getElem?_wordSeq w' s hw'])

/-- Words of one length and permutation take one sign. -/
theorem wordSign_congr {w w' : List ℕ} (hw : ∀ a ∈ w, a + 1 < size μ)
    (hw' : ∀ a ∈ w', a + 1 < size μ) (hlen : w.length = w'.length)
    (h : wordPerm w = wordPerm w') (s : Canon.KLR.Seq μ) :
    wordSign (k := k) w s = wordSign w' s := by
  rw [wordSign_eq w s hw, wordSign_eq w' s hw', hlen, wordSeq_congr hw hw' h]

/-- The flip of a word of crossings. -/
theorem flip_crossingWord_mul_e : ∀ (w : List ℕ) (s : Canon.KLR.Seq μ),
    (∀ a ∈ w, a + 1 < size μ) →
    Canon.KLR.flip P μ (crossingWord P μ w * e P s) =
      (wordSign (w.map fun a => size μ - 2 - a) s.rev : k) •
        (crossingWord P μ (w.map fun a => size μ - 2 - a) * e P s.rev)
  | [], s, _ => by simp [crossingWord, wordSign]
  | a :: c, s, h => by
    have ih := flip_crossingWord_mul_e c s fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [show crossingWord P μ (a :: c) = tau P μ a * crossingWord P μ c from by
      simp [crossingWord], mul_assoc, map_mul, ih, flip_tau P (h a (List.mem_cons_self ..))]
    rw [mul_smul_comm, crossingWord_mul_e, flipTau_mul_e_mul, smul_smul, List.map_cons, wordSign,
      mul_comm (wordSign _ _)]
    congr 1
    rw [← crossingWord_mul_e, ← mul_assoc]
    simp [crossingWord]

/-- The reversed word has the inverse permutation. -/
theorem wordPerm_reverse : ∀ w : List ℕ, wordPerm w.reverse = (wordPerm w)⁻¹
  | [] => inv_one.symm
  | a :: w => by
    simp [wordPerm, wordPerm_append, wordPerm_reverse w]

/-- Where a pass takes each position. -/
theorem wordPerm_passLetters : ∀ (o n p : ℕ), wordPerm (passLetters o n) p =
    if p = o then o + n else if o < p ∧ p ≤ o + n then p - 1 else p
  | o, 0, p => by
    simp only [passLetters, wordPerm]
    split_ifs <;> simp <;> omega
  | o, n + 1, p => by
    rw [passLetters, wordPerm_append]
    simp only [wordPerm, mul_one, Equiv.Perm.mul_apply, wordPerm_passLetters (o + 1) n,
      Equiv.swap_apply_def]
    split_ifs <;> omega

/-! ### The right edge -/

variable {R : Set I}

variable (P μ R) in
/-- The diagrams of the block of `n` strands from position `q` on over a sequence whose strand at
its right edge is black, times anything. -/
def edgeSpanBack (q n : ℕ) : Submodule k (KLRAlgebra P μ) :=
  Submodule.span k {y | ∃ u ∈ blockAlg P μ q n, ∃ w : Canon.KLR.Seq μ,
    (∃ b ∉ R, w.1[q + n - 1]? = some b) ∧ ∃ r, y = u * e P w * r}

/-- The flip takes the left edge to the right edge. -/
theorem flip_mem_edgeSpanBack {q q' n : ℕ} (hq : q' + q + n + 1 = size μ)
    {y : KLRAlgebra P μ} (hy : y ∈ edgeSpan P μ R q' n) :
    Canon.KLR.flip P μ y ∈ edgeSpanBack P μ R (q + 1) n := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy
  | mem y hy =>
    obtain ⟨u, hu, w, ⟨b, hb, hw⟩, r, rfl⟩ := hy
    refine Submodule.subset_span ⟨Canon.KLR.flip P μ u, ?_, w.rev, ⟨b, hb, ?_⟩,
      Canon.KLR.flip P μ r, by rw [map_mul, map_mul, flip_e]⟩
    · induction hu using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with (⟨t, rfl⟩ | ⟨a, ⟨ha, ha'⟩, rfl⟩) | ⟨a, ⟨ha, ha'⟩, rfl⟩
        · rw [flip_e]; exact e_mem_blockAlg _
        · rw [flip_x P (by omega)]; exact x_mem_blockAlg (by omega) (by omega)
        · rw [flip_tau P (by omega), flipTau]
          exact sum_mem fun t _ => Subalgebra.smul_mem _
            (mul_mem (tau_mem_blockAlg (by omega) (by omega)) (e_mem_blockAlg t)) _
      | algebraMap c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
      | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
      | mul u v _ _ hu hv => rw [map_mul]; exact mul_mem hu hv
    · show w.1.reverse[q + 1 + n - 1]? = some b
      rw [List.getElem?_reverse (by rw [w.length_eq]; omega), w.length_eq,
        show size μ - 1 - (q + 1 + n - 1) = q' by omega, hw]

/-- A pass to the right, read from the other side. -/
theorem map_sub_passLetters : ∀ (o o' n : ℕ), o + o' + n + 1 = size μ →
    (passLetters o n).map (fun a => size μ - 2 - a) = (passLetters o' n).reverse
  | o, o', 0, _ => rfl
  | o, o', n + 1, h => by
    conv_lhs => rw [passLetters]
    rw [List.map_append, map_sub_passLetters (o + 1) o' n (by omega), passLetters_succ,
      List.reverse_cons]
    congr 2
    simp
    omega

/-- An identity between two words read from the other side. -/
theorem flip_sub_mem {q q' n : ℕ} (hq : q' + q + n + 1 = size μ) {w₁ w₂ : List ℕ}
    (h₁ : ∀ a ∈ w₁, a + 1 < size μ) (h₂ : ∀ a ∈ w₂, a + 1 < size μ)
    (hlen : w₁.length = w₂.length) (hperm : wordPerm (w₁.map fun a => size μ - 2 - a) =
      wordPerm (w₂.map fun a => size μ - 2 - a)) (s : Canon.KLR.Seq μ)
    (h : (crossingWord P μ w₁ - crossingWord P μ w₂) * e P s.rev ∈ edgeSpan P μ R q' n) :
    (crossingWord P μ (w₁.map fun a => size μ - 2 - a) -
      crossingWord P μ (w₂.map fun a => size μ - 2 - a)) * e P s ∈
        edgeSpanBack P μ R (q + 1) n := by
  have hv : ∀ w : List ℕ, (∀ a ∈ w, a + 1 < size μ) →
      ∀ a ∈ w.map (fun a => size μ - 2 - a), a + 1 < size μ := fun w hw a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have := hw b hb
    omega
  have hflip := flip_mem_edgeSpanBack hq h
  rw [sub_mul, map_sub, flip_crossingWord_mul_e _ _ h₁, flip_crossingWord_mul_e _ _ h₂,
    s.rev_rev, wordSign_congr (hv _ h₁) (hv _ h₂) (by simp [hlen]) hperm, ← smul_sub] at hflip
  set c : k := wordSign (w₂.map fun a => size μ - 2 - a) s with hc
  have hc0 : c * c = 1 := by
    rw [hc, wordSign_eq _ _ (hv _ h₂), mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul, mul_mul_mul_comm, orderParity_mul_self, orderParity_mul_self, one_mul]
  rw [sub_mul, ← one_smul k (_ - _), ← hc0, mul_smul]
  exact Submodule.smul_mem _ c hflip

section Pass

variable (hR : ∀ c ∈ R, μ c ≤ 1) {q n : ℕ} (hqn : q + n < size μ) (s : Canon.KLR.Seq μ)

include hR hqn

omit hR in
/-- An identity with a dot read from the other side. -/
theorem flip_x_sub_mem {a b a' b' : ℕ} (ha : a + a' + 1 = size μ) (hb : b + b' + 1 = size μ)
    (h : (x P μ a * crossingWord P μ (passLetters (size μ - 1 - q - n) n) -
      crossingWord P μ (passLetters (size μ - 1 - q - n) n) * x P μ b) * e P s.rev ∈
        edgeSpan P μ R (size μ - 1 - q - n) n) :
    (x P μ a' * crossingWord P μ (passLetters q n).reverse -
      crossingWord P μ (passLetters q n).reverse * x P μ b') * e P s ∈
        edgeSpanBack P μ R (q + 1) n := by
  have hflip := flip_mem_edgeSpanBack (q := q) (by omega) h
  have hv : ∀ d ∈ passLetters (size μ - 1 - q - n) n, d + 1 < size μ := fun d hd => by
    have := mem_passLetters hd; omega
  rw [sub_mul, mul_assoc, mul_assoc, x_mul_e, ← mul_assoc (crossingWord P μ _), map_sub,
    map_mul (Canon.KLR.flip P μ) (x P μ a),
    map_mul (Canon.KLR.flip P μ) (crossingWord P μ _ * e P s.rev), flip_crossingWord_mul_e _ _ hv,
    flip_x P (by omega), flip_x P (by omega),
    s.rev_rev, map_sub_passLetters _ q n (by omega), smul_mul_assoc, mul_smul_comm, ← smul_sub,
    show size μ - 1 - a = a' by omega, show size μ - 1 - b = b' by omega, mul_assoc _ (e P s),
    ← x_mul_e] at hflip
  set c : k := wordSign (passLetters q n).reverse s with hc
  have hc0 : c * c = 1 := by
    rw [hc, wordSign_eq _ _ fun d hd => by
        have := mem_passLetters (List.mem_reverse.1 hd); omega, mul_mul_mul_comm, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul, mul_mul_mul_comm, orderParity_mul_self,
      orderParity_mul_self, one_mul]
  rw [sub_mul, mul_assoc, mul_assoc, ← one_smul k (_ - _), ← hc0, mul_smul]
  exact Submodule.smul_mem _ c hflip

/-- **A dot of the block** slides under a strand that passes it to the left. -/
theorem x_mul_passBack_sub_mem {i : ℕ} (hi : i < n) :
    (x P μ (q + i + 1) * crossingWord P μ (passLetters q n).reverse -
      crossingWord P μ (passLetters q n).reverse * x P μ (q + i)) * e P s ∈
        edgeSpanBack P μ R (q + 1) n :=
  flip_x_sub_mem hqn s (by omega) (by omega)
    (x_mul_pass_sub_mem hR (by omega) s.rev (show n - 1 - i < n by omega))

/-- **The dot of a strand** passes the block with it to the left. -/
theorem x_mul_passBack_sub_mem' :
    (x P μ q * crossingWord P μ (passLetters q n).reverse -
      crossingWord P μ (passLetters q n).reverse * x P μ (q + n)) * e P s ∈
        edgeSpanBack P μ R (q + 1) n :=
  flip_x_sub_mem hqn s (by omega) (by omega)
    (x_mul_pass_sub_mem' hR (by omega) s.rev)

/-- **A crossing of the block** slides under a strand that passes it to the left. -/
theorem tau_mul_passBack_sub_mem {i : ℕ} (hi : i + 1 < n) :
    (tau P μ (q + i + 1) * crossingWord P μ (passLetters q n).reverse -
      crossingWord P μ (passLetters q n).reverse * tau P μ (q + i)) * e P s ∈
        edgeSpanBack P μ R (q + 1) n := by
  obtain ⟨o, ho⟩ : ∃ o, o + q + n + 1 = size μ := ⟨size μ - 1 - q - n, by omega⟩
  have h := tau_mul_pass_sub_mem (P := P) hR (by omega) s.rev (q := o) (n := n)
    (i := n - 2 - i) (by omega)
  have hm := flip_sub_mem (q := q) ho (w₁ := (o + (n - 2 - i)) :: passLetters o n)
    (w₂ := passLetters o n ++ [o + (n - 2 - i) + 1])
    (fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · omega
      · have := mem_passLetters hd; omega)
    (fun d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · have := mem_passLetters hd; omega
      · simp at hd; omega)
    (by simp) ?_ s (by simpa [crossingWord] using h)
  · simp only [List.map_cons, List.map_append, List.map_nil,
      map_sub_passLetters o q n (by omega),
      show size μ - 2 - (o + (n - 2 - i)) = q + i + 1 by omega,
      show size μ - 2 - (o + (n - 2 - i) + 1) = q + i by omega] at hm
    simpa [crossingWord] using hm
  · simp only [List.map_cons, List.map_append, List.map_nil,
      map_sub_passLetters o q n (by omega),
      show size μ - 2 - (o + (n - 2 - i)) = q + i + 1 by omega,
      show size μ - 2 - (o + (n - 2 - i) + 1) = q + i by omega, wordPerm, wordPerm_append,
      wordPerm_reverse, mul_one]
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
    refine Equiv.ext fun p => ?_
    simp only [Equiv.Perm.mul_apply, wordPerm_passLetters, Equiv.swap_apply_def]
    split_ifs <;> omega

omit hqn in
/-- **Two neighbours** pass the block to the left together as one after the other. -/
theorem tau_mul_passPairBack_sub_mem (hqn' : q + n + 1 < size μ) :
    (tau P μ q * (crossingWord P μ (passLetters (q + 1) n).reverse *
        crossingWord P μ (passLetters q n).reverse) -
      crossingWord P μ (passLetters (q + 1) n).reverse *
        crossingWord P μ (passLetters q n).reverse *
        tau P μ (q + n)) * e P s ∈ edgeSpanBack P μ R (q + 2) n := by
  obtain ⟨o, ho⟩ : ∃ o, o + (q + 1) + n + 1 = size μ := ⟨size μ - 2 - q - n, by omega⟩
  have h := tau_mul_passPair_sub_mem (P := P) hR (by omega) s.rev (q := o) (n := n) (by omega)
  have hm := flip_sub_mem (q := q + 1) ho
    (w₁ := (o + n) :: (passLetters o n ++ passLetters (o + 1) n))
    (w₂ := passLetters o n ++ passLetters (o + 1) n ++ [o])
    (fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · omega
      · rcases List.mem_append.1 hd with hd | hd <;> have := mem_passLetters hd <;> omega)
    (fun d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · rcases List.mem_append.1 hd with hd | hd <;> have := mem_passLetters hd <;> omega
      · simp at hd; omega)
    (by simp [add_assoc]) ?_ s (by simpa [crossingWord, mul_assoc] using h)
  · simp only [List.map_cons, List.map_append, List.map_nil,
      map_sub_passLetters (μ := μ) o (q + 1) n (by omega),
      map_sub_passLetters (μ := μ) (o + 1) q n (by omega),
      show size μ - 2 - (o + n) = q by omega, show size μ - 2 - o = q + n by omega] at hm
    simpa [crossingWord, mul_assoc] using hm
  · simp only [List.map_cons, List.map_append, List.map_nil,
      map_sub_passLetters (μ := μ) o (q + 1) n (by omega),
      map_sub_passLetters (μ := μ) (o + 1) q n (by omega),
      show size μ - 2 - (o + n) = q by omega, show size μ - 2 - o = q + n by omega, wordPerm,
      wordPerm_append, wordPerm_reverse, mul_one, ← mul_inv_rev]
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
    have h₀ : ∀ o, wordPerm (passLetters o n) o = o + n := fun o => by
      rw [wordPerm_passLetters, if_pos rfl]
    rw [Equiv.mul_swap_eq_swap_mul]
    congr 2
    · rw [Equiv.Perm.mul_apply, wordPerm_passLetters (q + 1), if_neg (by omega),
        if_neg (by omega), h₀]
    · rw [Equiv.Perm.mul_apply, h₀, wordPerm_passLetters q, if_neg (by omega), if_neg (by omega)]
      omega

end Pass

end FloerLinks.Webster.RedKLR

end
