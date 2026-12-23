/-
A block of coloured strands passes another one in a stack of pieces.
-/
import Canon.FoamCategories.Webster.Proofs.CupSlide.PassElement
import Canon.FoamCategories.Webster.Proofs.RedKLR.OrderedColours

/-!
# Blocks of coloured strands passing each other

Read from the top, two neighbouring strands of any colours cross in one piece of a diagram with
crossing red strands, in their position. So a block of strands passes another one in a stack of
pieces. Its word is that of the shuffle, its degree is the sum of those of the pairs of strands
from the two blocks, and it has one crossing of red strands for each pair of red strands.

## Main definitions

* `FloerLinks.Webster.RedStrip.levelColours`: the colours of the strands at a height.
* `FloerLinks.Webster.RedStrip.pairCost`: the degree of the crossing of two coloured strands.
* `FloerLinks.Webster.RedStrip.IsPass`: colours at the top pass to those below along a word.

## Main statements

* `FloerLinks.Webster.RedStrip.isPass_blocks`: two blocks pass each other.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (extParams colours colours_append redCount redValue)
open Canon.KLR (passLetters shuffleLetters crossingWord)
open KLR KLR.StendhalTriple RedKLR
open KLR.WStendhalDiagram (IsStack redPerm redCross stackDegree)
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The colours of the strands at a height, where the red strands come from the places `σ` of the
top. -/
def levelColours (σ : Equiv.Perm (Fin l)) (t : StendhalTriple lam ν) : List (I ⊕ ℕ) :=
  (colours 0 t.word).map (orderColour I σ⁻¹)

omit [Field k] in
/-- At the top the colours are those of the word. -/
theorem levelColours_one (t : StendhalTriple lam ν) : levelColours 1 t = colours 0 t.word := by
  refine (List.map_congr_left fun c _ => ?_).trans (List.map_id _)
  rcases c with i | c
  · rfl
  show (Sum.inr (labelPerm (1 : Equiv.Perm (Fin l))⁻¹ c) : I ⊕ ℕ) = Sum.inr c
  by_cases h : c < l
  · rw [inv_one]
    exact congrArg Sum.inr (labelPerm_val 1 ⟨c, h⟩)
  · exact congrArg Sum.inr (labelPerm_of_le _ (not_lt.1 h))

variable (C : QuantumGroup.CartanDatum I) (pair : Fin l → Fin l → ℤ) (lam) in
/-- The degree of the crossing of a strand of the first colour on the left at the top with one of
the second on its right. -/
def pairCost : I ⊕ ℕ → I ⊕ ℕ → ℤ
  | .inl i, .inl j => -C.pairing j i
  | .inl i, .inr m => (C.d i : ℤ) * redValue lam m i
  | .inr m, .inl i => (C.d i : ℤ) * redValue lam m i
  | .inr m, .inr n => if h : m < l ∧ n < l then -pair ⟨m, h.1⟩ ⟨n, h.2⟩ else 0

/-- Whether two colours are red, as a number. -/
def redBoth : I ⊕ ℕ → I ⊕ ℕ → ℕ
  | .inr _, .inr _ => 1
  | _, _ => 0

variable (C : QuantumGroup.CartanDatum I) (pair : Fin l → Fin l → ℤ)
  {D₀ : Canon.CartanDatum I} (P : Canon.KLRParameters D₀ k) (μ : I →₀ ℕ)

variable (lam ν) in
/-- Below any height with the colours `a` there is a stack to one with the colours `b`, with the
word of the letters `w`, of degree `d` and with `n` crossings of red strands. -/
def IsPass (a b : List (I ⊕ ℕ)) (w : List ℕ) (d : ℤ) (n : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin l)) (t : StendhalTriple lam ν), levelColours σ t = a →
    ∃ (s : StendhalTriple lam ν) (L : List (WStendhalDiagram.Piece lam ν)),
      IsStack L s t ∧ levelColours (σ * redPerm L) s = b ∧
        stackWord μ P lam L = crossingWord (extParams P lam) _ w ∧
        stackDegree C pair σ L = d ∧ (L.map WStendhalDiagram.Piece.redCount).sum = n

variable {C pair P μ}

/-- No crossing leaves the colours. -/
theorem isPass_nil (a : List (I ⊕ ℕ)) : IsPass lam ν C pair P μ a a [] 0 0 :=
  fun σ t h => ⟨t, [], rfl, by simpa [redPerm] using h, rfl, rfl, rfl⟩

/-- Passes follow each other. -/
theorem IsPass.trans {a b c : List (I ⊕ ℕ)} {w w' : List ℕ} {d d' : ℤ} {n n' : ℕ}
    (h : IsPass lam ν C pair P μ a b w d n) (h' : IsPass lam ν C pair P μ b c w' d' n') :
    IsPass lam ν C pair P μ a c (w ++ w') (d + d') (n + n') := by
  intro σ t ht
  obtain ⟨s, L, hL, hs, hw, hd, hn⟩ := h σ t ht
  obtain ⟨s', L', hL', hs', hw', hd', hn'⟩ := h' _ s hs
  refine ⟨s', L ++ L', hL.append hL', ?_, ?_, ?_, by simp [hn, hn']⟩
  · rwa [WStendhalDiagram.redPerm_append, ← mul_assoc]
  · rw [stackWord_append, hw, hw', Canon.KLR.crossingWord_append]
  · rw [WStendhalDiagram.stackDegree_append, hd, hd']

omit [Field k] in
/-- The labels of the red colours of a line. -/
theorem mem_colours_inr {m c : ℕ} {L : List (Option I)}
    (h : (Sum.inr c : I ⊕ ℕ) ∈ colours m L) : m ≤ c ∧ c < m + redCount L := by
  have : c ∈ (colours m L).filterMap Sum.getRight? := List.mem_filterMap.2 ⟨_, h, rfl⟩
  rw [filterMap_getRight_colours] at this
  simpa using this

variable (C pair P μ) in
/-- **Two neighbouring strands cross in one piece.** -/
theorem isPass_cross (A B : List (I ⊕ ℕ)) (x y : I ⊕ ℕ) :
    IsPass lam ν C pair P μ (A ++ x :: y :: B) (A ++ y :: x :: B) [A.length]
      (pairCost lam C pair x y) (redBoth x y) := by
  intro σ t ht
  have hword : t.word =
      A.map Sum.getLeft? ++ Sum.getLeft? x :: Sum.getLeft? y :: B.map Sum.getLeft? := by
    have := congrArg (List.map Sum.getLeft?) ht
    rw [levelColours, List.map_map, List.map_congr_left (g := Sum.getLeft?)
      fun c _ => by rcases c with i | c <;> rfl, map_getLeft?_colours] at this
    simpa using this
  generalize hA : A.map Sum.getLeft? = A' at hword
  generalize B.map Sum.getLeft? = B' at hword
  generalize Sum.getLeft? x = a at hword
  generalize Sum.getLeft? y = b at hword
  have hlen : A'.length = A.length := by rw [← hA, List.length_map]
  rw [levelColours, hword, colours_append, List.map_append] at ht
  obtain ⟨hA', hxy⟩ := List.append_inj ht (by simp [hlen])
  -- the triple with the two strands exchanged
  obtain ⟨s, hs⟩ := exists_word_eq (lam := lam) (w := A' ++ b :: a :: B')
    ((Multiset.coe_eq_coe.2 ((List.Perm.swap a b B').append_left A')).trans
      (hword ▸ t.coe_word))
  have hsa : Canon.KLR.swapAt s.word A'.length = t.word := by
    rw [hs, Canon.KLR.swapAt_append, hword]
  rcases a with _ | i <;> rcases b with _ | j <;>
    simp only [colours, List.map_cons, List.cons.injEq, zero_add] at hxy <;>
    obtain ⟨rfl, rfl, rfl⟩ := hxy
  · obtain ⟨m, hm⟩ := exists_of_getElem?_eq_none (s := t) (p := A'.length + 1)
      (by rw [hword]; simp)
    have hm1 : (m : ℕ) = redCount A' + 1 := by
      rw [← redCount_take_redPos t m, hm, hword, List.take_append,
        List.take_of_length_le (by omega)]
      simp [Canon.Stendhal.redCount_append, redCount]
    let i : Fin (l - 1) := ⟨redCount A', by have := m.isLt; omega⟩
    obtain ⟨hstack, hpos⟩ := isStack_redCross (i := i) (A := A') (B := B') hword rfl
    have hlo : labelPerm σ⁻¹ (redCount A') = (σ (lo i) : Fin l) := by
      rw [show redCount A' = ((lo i : Fin l) : ℕ) from rfl, labelPerm_val, inv_inv]
    have hhi : labelPerm σ⁻¹ (redCount A' + 1) = (σ (hi i) : Fin l) := by
      rw [show redCount A' + 1 = ((hi i : Fin l) : ℕ) from rfl, labelPerm_val, inv_inv]
    have hsw : ∀ c : ℕ, c ≠ redCount A' → c ≠ redCount A' + 1 →
        labelPerm (σ * Equiv.swap (lo i) (hi i))⁻¹ c = labelPerm σ⁻¹ c := by
      intro c h1 h2
      by_cases hc : c < l
      · rw [show c = ((⟨c, hc⟩ : Fin l) : ℕ) from rfl, labelPerm_val, labelPerm_val, inv_inv,
          inv_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
        · exact fun e => h1 (congrArg Fin.val e)
        · exact fun e => h2 (congrArg Fin.val e)
      · rw [labelPerm_of_le _ (not_lt.1 hc), labelPerm_of_le _ (not_lt.1 hc)]
    refine ⟨t, [redCross i t], hstack, ?_, ?_, ?_, rfl⟩
    · rw [levelColours, hword, colours_append, List.map_append, ← hA']
      simp only [zero_add, colours, List.map_cons, redPerm, redCross, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, WStendhalDiagram.Piece.redPerm, Sum.elim_inr]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun c hc => ?_) (congrArg₂ List.cons ?_
        (congrArg₂ List.cons ?_ (List.map_congr_left fun c hc => ?_)))
      · rcases c with c | c
        · rfl
        · have := mem_colours_inr hc
          exact congrArg Sum.inr (hsw c (by omega) (by omega))
      · show (Sum.inr (labelPerm _ (redCount A')) : I ⊕ ℕ) = Sum.inr (labelPerm _ _)
        rw [hhi, show redCount A' = ((lo i : Fin l) : ℕ) from rfl, labelPerm_val, inv_inv,
          Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      · show (Sum.inr (labelPerm _ (redCount A' + 1)) : I ⊕ ℕ) = Sum.inr (labelPerm _ _)
        rw [hlo, show redCount A' + 1 = ((hi i : Fin l) : ℕ) from rfl, labelPerm_val, inv_inv,
          Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      · rcases c with c | c
        · rfl
        · have := mem_colours_inr hc
          exact congrArg Sum.inr (hsw c (by omega) (by omega))
    · rw [stackWord_cons, stackWord_nil, mul_one, ← hlen, ← hpos,
        Canon.KLR.crossingWord_cons]
      simp [crossingWord]
      rfl
    · show -pair (σ (lo i)) (σ (hi i)) + 0 = pairCost lam C pair (Sum.inr _) (Sum.inr _)
      rw [hlo, hhi, add_zero, pairCost, dif_pos ⟨(σ (lo i)).isLt, (σ (hi i)).isLt⟩]
  · obtain ⟨m, hm⟩ := exists_of_getElem?_eq_none (s := t) (p := A'.length) (by rw [hword]; simp)
    have hm0 : redCount A' = (m : ℕ) := by
      rw [← redCount_take_redPos t m, hm, hword, List.take_left]
    obtain ⟨t', p, ht', hp, hpw, hpd⟩ :=
      exists_piece_black_red (k := k) C pair (s := s) (m := m) hs hm0
    obtain rfl : t' = t := word_injective (ht'.trans hword.symm)
    refine ⟨s, [Sum.inl p], hp, ?_, ?_, ?_, rfl⟩
    · rw [levelColours, hs, colours_append, List.map_append, ← hA']
      simp [colours, redPerm, WStendhalDiagram.Piece.redPerm]
    · rw [stackWord_cons, stackWord_nil, mul_one, hpw, ← hlen]
      simp [crossingWord]
    · show WStendhalDiagram.Piece.degree C pair σ (Sum.inl p) + 0 =
        pairCost lam C pair (Sum.inr (labelPerm σ⁻¹ (redCount A'))) (Sum.inl j)
      rw [hpd, add_zero, hm0, labelPerm_val, inv_inv, pairCost, Canon.Stendhal.redValue,
        dif_pos (σ m).isLt]
  · obtain ⟨m, hm⟩ := exists_of_getElem?_eq_none (s := t) (p := A'.length + 1)
      (by rw [hword]; simp)
    have hm0 : redCount A' = (m : ℕ) := by
      rw [← redCount_take_redPos t m, hm, hword, List.take_append,
        List.take_of_length_le (by omega)]
      simp [Canon.Stendhal.redCount_append, redCount]
    obtain ⟨t', p, ht', hp, hpw, hpd⟩ :=
      exists_piece_red_black (k := k) C pair (s := s) (m := m) hs hm0
    obtain rfl : t' = t := word_injective (ht'.trans hword.symm)
    refine ⟨s, [Sum.inl p], hp, ?_, ?_, ?_, rfl⟩
    · rw [levelColours, hs, colours_append, List.map_append, ← hA']
      simp [colours, redPerm, WStendhalDiagram.Piece.redPerm]
    · rw [stackWord_cons, stackWord_nil, mul_one, hpw, ← hlen]
      simp [crossingWord]
    · show WStendhalDiagram.Piece.degree C pair σ (Sum.inl p) + 0 =
        pairCost lam C pair (Sum.inl i) (Sum.inr (labelPerm σ⁻¹ (redCount A')))
      rw [hpd, add_zero, hm0, labelPerm_val, inv_inv, pairCost, Canon.Stendhal.redValue,
        dif_pos (σ m).isLt]
  · obtain ⟨u, hu, huj⟩ := exists_of_getElem?_eq_some (s := s) (p := A'.length) (i := j)
      (by rw [hs]; simp)
    obtain ⟨v, hv, hvi⟩ := exists_of_getElem?_eq_some (s := s) (p := A'.length + 1) (i := i)
      (by rw [hs]; simp)
    obtain ⟨a, ha₁, ha₂, hadj⟩ := exists_adjacent_of_pos s (b := u) (c := v) (by omega)
    have hpos : blackPos s.kappa (lo a) = A'.length := by rw [ha₁, hu]
    have htop : s.swap a = t := word_injective (by rw [word_swap hadj, hpos, hsa])
    refine ⟨s, [Sum.inl (StendhalDiagram.cross a s)],
      ⟨neighbours_of_adjacent hadj, htop, rfl⟩, ?_, ?_, ?_, rfl⟩
    · rw [levelColours, hs, colours_append, List.map_append, ← hA']
      simp [colours, redPerm, WStendhalDiagram.Piece.redPerm]
    · rw [stackWord_cons, stackWord_nil, mul_one, ← hlen, ← hpos]
      simp [crossingWord, pieceWord, StendhalDiagram.cross]
    · show ((-C.pairing (s.seq (lo a)) (s.seq (hi a)) : ℤ) : ℤ) + 0 =
        pairCost lam C pair (Sum.inl i) (Sum.inl j)
      rw [ha₁, ha₂, huj, hvi, add_zero]
      rfl

variable (C pair P μ) in
/-- A strand passes a block. -/
theorem isPass_strand (A : List (I ⊕ ℕ)) (x : I ⊕ ℕ) : ∀ (a B : List (I ⊕ ℕ)),
    IsPass lam ν C pair P μ (A ++ (a ++ x :: B)) (A ++ x :: (a ++ B))
      (passLetters A.length a.length) (a.map (pairCost lam C pair · x)).sum
      (a.map (redBoth · x)).sum := by
  intro a
  induction a using List.reverseRecOn with
  | nil => exact fun B => isPass_nil _
  | append_singleton a y ih =>
    intro B
    convert (isPass_cross C pair P μ (A ++ a) B y x).trans
      (by simpa using ih (y :: B) :
        IsPass lam ν C pair P μ ((A ++ a) ++ x :: y :: B) (A ++ x :: (a ++ y :: B))
          (passLetters A.length a.length) (a.map (pairCost lam C pair · x)).sum
          (a.map (redBoth · x)).sum) using 1
    · simp
    · simp
    · simp [RedKLR.passLetters_succ]
    · simp [add_comm]
    · simp [add_comm]

variable (C pair P μ) in
/-- **Two blocks pass each other.** -/
theorem isPass_blocks (a B : List (I ⊕ ℕ)) : ∀ (b A : List (I ⊕ ℕ)),
    IsPass lam ν C pair P μ (A ++ (a ++ (b ++ B))) (A ++ (b ++ (a ++ B)))
      (shuffleLetters A.length (List.replicate b.length false ++
        (List.replicate a.length true ++ List.replicate B.length false)))
      (b.map fun x => (a.map (pairCost lam C pair · x)).sum).sum
      (b.map fun x => (a.map (redBoth · x)).sum).sum := by
  intro b
  induction b with
  | nil =>
    intro A
    convert isPass_nil (lam := lam) (ν := ν) (C := C) (pair := pair) (P := P) (μ := μ)
      (A ++ (a ++ B)) using 1
    · simp
    · simp
    · simpa using Canon.KLR.shuffleLetters_replicate_append_replicate a.length B.length A.length
    · rfl
    · rfl
  | cons x b ih =>
    intro A
    convert (isPass_strand C pair P μ A x a (b ++ B)).trans
      (by simpa using ih (A ++ [x]) :
        IsPass lam ν C pair P μ (A ++ x :: (a ++ (b ++ B))) (A ++ x :: (b ++ (a ++ B)))
          (shuffleLetters (A.length + 1) (List.replicate b.length false ++
            (List.replicate a.length true ++ List.replicate B.length false)))
          (b.map fun x => (a.map (pairCost lam C pair · x)).sum).sum
          (b.map fun x => (a.map (redBoth · x)).sum).sum) using 1
    · simp
    · simp
    · simp [List.replicate_succ, shuffleLetters, List.count_append, List.count_replicate]
    · simp
    · simp

end FloerLinks.Webster.RedStrip

end
