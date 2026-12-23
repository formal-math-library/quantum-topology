/-
Stacks of pieces as words in the KLR algebra of the extended datum.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.Crossing

/-!
# Stacks of pieces as words in the KLR algebra of the extended datum

A piece of a diagram with crossing red strands is a dot or a crossing in one position, whatever
the labels. So a stack of pieces is a word in the KLR algebra of the extended datum, and the order
of the red colours at its top gives that at its bottom. Modulo red dots the word of a stack of
pieces of Stendhal diagrams is its value in the algebra of Stendhal diagrams, read in the corner
of the order.

## Main definitions

* `FloerLinks.Webster.RedKLR.stackWord`: the word of a list of pieces.
* `FloerLinks.Webster.RedKLR.stackVal`: it, cut by the colours at the top, modulo red dots.

## Main statements

* `FloerLinks.Webster.RedKLR.e_mul_stackWord`: the colours at the bottom of a stack.
* `FloerLinks.Webster.RedKLR.stackVal_black`: stacks of pieces of Stendhal diagrams.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit redEmbedding Realises)
open KLR KLR.StendhalTriple
open KLR.WStendhalDiagram (IsStack redPerm redCross)
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u}

/-- The colours in the order of a product of permutations. -/
theorem orderSeq_mul_val {l : ℕ} {μ : I →₀ ℕ} (c π : Equiv.Perm (Fin l)) (z : Triple μ l) :
    (orderSeq μ (c * π) z).1 = (orderSeq μ c z).1.map (orderColour I π) := by
  rw [orderSeq_val, orderSeq_val, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  rcases a with j | m
  · rfl
  · show Sum.inr (labelPerm (c * π) m) = Sum.inr (labelPerm π (labelPerm c m))
    congr 1
    by_cases h : m < l
    · rw [show m = ((⟨m, h⟩ : Fin l) : ℕ) from rfl, labelPerm_val, labelPerm_val, labelPerm_val,
        mul_inv_rev]
      rfl
    · rw [labelPerm_of_le _ (not_lt.1 h), labelPerm_of_le _ (not_lt.1 h),
        labelPerm_of_le _ (not_lt.1 h)]

variable {l : ℕ} {lam' : Fin l → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

/-- Above a bare crossing the two red colours are exchanged, in any order. -/
theorem orderSeq_crossing_mul_swap (i : Fin (l - 1)) (π : Equiv.Perm (Fin l))
    {s : StendhalTriple lam' ν} (h : IsJoined i s) :
    (orderSeq μ (crossingPerm i * π) (s.toTriple hν)).swap (redPos s.kappa (lo i)) =
      orderSeq μ π (s.toTriple hν) := by
  refine Canon.KLR.Seq.ext ?_
  show Canon.KLR.swapAt (orderSeq μ (crossingPerm i * π) (s.toTriple hν)).1 _ = _
  rw [orderSeq_mul_val, Canon.KLR.swapAt_map, orderSeq_val]
  exact congrArg (List.map _) (congrArg Canon.KLR.Seq.val (orderSeq_crossing_swap hν h))

variable {k : Type v} [Field k] {D : Canon.CartanDatum I} (P : Canon.KLRParameters D k)
  (lam : Fin l → I → ℕ)

variable (μ) in
/-- The dot or crossing of a piece, in its position. -/
def pieceWord : WStendhalDiagram.Piece lam' ν → RedAlgebra P lam μ :=
  Sum.elim
    (Sum.elim (fun x => Canon.KLR.x (Canon.Stendhal.extParams P lam) _ (blackPos x.2.kappa x.1))
      (Sum.elim
        (fun x => Canon.KLR.tau (Canon.Stendhal.extParams P lam) _ (blackPos x.2.kappa (lo x.1)))
        (Sum.elim
          (fun x => Canon.KLR.tau (Canon.Stendhal.extParams P lam) _ (redPos x.2.1.kappa x.1))
          fun x => Canon.KLR.tau (Canon.Stendhal.extParams P lam) _ (redPos x.2.1.kappa x.1))))
    fun x => Canon.KLR.tau (Canon.Stendhal.extParams P lam) _ (redPos x.2.kappa (lo x.1))

variable (μ) in
/-- The word of a list of pieces, read from the top. -/
def stackWord (L : List (WStendhalDiagram.Piece lam' ν)) : RedAlgebra P lam μ :=
  (L.map (pieceWord μ P lam)).prod

/-- The word of the empty list is `1`. -/
@[simp]
theorem stackWord_nil :
    stackWord μ P lam ([] : List (WStendhalDiagram.Piece lam' ν)) = 1 := rfl

/-- The word of a list is that of its first piece times that of the rest. -/
@[simp]
theorem stackWord_cons (p : WStendhalDiagram.Piece lam' ν)
    (L : List (WStendhalDiagram.Piece lam' ν)) :
    stackWord μ P lam (p :: L) = pieceWord μ P lam p * stackWord μ P lam L := by
  simp [stackWord]

/-- The word of a list over a list is the product. -/
theorem stackWord_append (L L' : List (WStendhalDiagram.Piece lam' ν)) :
    stackWord μ P lam (L ++ L') = stackWord μ P lam L * stackWord μ P lam L' := by
  simp [stackWord]

/-- The colours below a piece. -/
theorem e_mul_pieceWord (π : Equiv.Perm (Fin l)) {p : WStendhalDiagram.Piece lam' ν}
    (h : p.IsValid) :
    Canon.KLR.e (Canon.Stendhal.extParams P lam) (orderSeq μ π (p.top.toTriple hν)) *
        pieceWord μ P lam p =
      pieceWord μ P lam p * Canon.KLR.e (Canon.Stendhal.extParams P lam)
        (orderSeq μ (p.redPerm⁻¹ * π) (p.bottom.toTriple hν)) := by
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩
  all_goals simp only [pieceWord, Sum.elim_inl, Sum.elim_inr, WStendhalDiagram.Piece.redPerm,
    inv_one, one_mul, WStendhalDiagram.Piece.top, WStendhalDiagram.Piece.bottom,
    StendhalDiagram.Piece.top, StendhalDiagram.Piece.bottom]
  · rw [Canon.KLR.x_mul_e]
  · have ha : s.Adjacent a := StendhalTriple.adjacent_of_neighbours h
    obtain ⟨l₁, l₂, h1, h2⟩ := ha.exists_split hν
    rw [toTriple_swap hν ha, orderSeq_swap _ h1 h2 (.inl (by simp)), Canon.KLR.tau_mul_e]
  · obtain ⟨l₁, l₂, h1, -, h2⟩ := (show s.Step m t from h).exists_split hν
    rw [toTriple_step hν (show s.Step m t from h), orderSeq_swap _ h1 h2 (.inr (by simp)),
      Canon.KLR.tau_mul_e]
  · obtain ⟨l₁, l₂, h1, -, h2⟩ := (show s.Step m t from h).exists_split' hν
    rw [toTriple_step' hν (show s.Step m t from h), orderSeq_swap _ h1 h2 (.inl (by simp)),
      Canon.KLR.tau_mul_e]
  · have hp : (Equiv.swap (lo m) (hi m))⁻¹ = crossingPerm m := Equiv.swap_inv _ _
    rw [hp, ← orderSeq_crossing_mul_swap hν m π (show IsJoined m s from h),
      Canon.KLR.tau_mul_e]

/-- The colours at the bottom of a stack. -/
theorem e_mul_stackWord {L : List (WStendhalDiagram.Piece lam' ν)} {a b : StendhalTriple lam' ν}
    (π : Equiv.Perm (Fin l)) (h : IsStack L a b) :
    Canon.KLR.e (Canon.Stendhal.extParams P lam) (orderSeq μ π (b.toTriple hν)) *
        stackWord μ P lam L =
      stackWord μ P lam L * Canon.KLR.e (Canon.Stendhal.extParams P lam)
        (orderSeq μ ((redPerm L)⁻¹ * π) (a.toTriple hν)) := by
  induction L generalizing b π with
  | nil =>
    obtain rfl : a = b := h
    simp [redPerm]
  | cons p L ih =>
    obtain ⟨hv, rfl, hL⟩ := h
    rw [stackWord_cons, ← mul_assoc, e_mul_pieceWord hν P lam π hv, mul_assoc, ih _ hL,
      ← mul_assoc, show ((redPerm L)⁻¹ * (p.redPerm⁻¹ * π)) = (redPerm (p :: L))⁻¹ * π by
        rw [redPerm, redPerm, List.map_cons, List.prod_cons, mul_inv_rev, mul_assoc]]

/-- The word of a list cut by the colours at its top in the order `π`, modulo red dots. -/
def stackVal (π : Equiv.Perm (Fin l)) (L : List (WStendhalDiagram.Piece lam' ν))
    (b : StendhalTriple lam' ν) : RedAlgebra P lam μ ⧸ redIdeal P lam μ :=
  redQuotientMap P lam μ (Canon.KLR.e (Canon.Stendhal.extParams P lam)
    (orderSeq μ π (b.toTriple hν)) * stackWord μ P lam L)

/-- The value of a stack over a stack. -/
theorem stackVal_append {L L' : List (WStendhalDiagram.Piece lam' ν)}
    {c b : StendhalTriple lam' ν} (π : Equiv.Perm (Fin l)) (h : IsStack L c b) :
    stackVal hν P lam π (L ++ L') b =
      stackVal hν P lam π L b * stackVal hν P lam ((redPerm L)⁻¹ * π) L' c := by
  rw [stackVal, stackVal, stackVal, ← map_mul, stackWord_append,
    ← mul_assoc (_ * stackWord μ P lam L), e_mul_stackWord hν P lam π h,
    mul_assoc (stackWord μ P lam L), Canon.KLR.e_mul_self, ← e_mul_stackWord hν P lam π h]
  simp only [mul_assoc]

/-- The value of an idempotent of another sequence times that of a stack is zero. -/
theorem orderIdem_mul_stackVal_of_ne (π : Equiv.Perm (Fin l)) {L : List (WStendhalDiagram.Piece lam' ν)}
    {b c : StendhalTriple lam' ν} (h : c ≠ b) :
    redQuotientMap P lam μ (Canon.KLR.e (Canon.Stendhal.extParams P lam)
        (orderSeq μ π (c.toTriple hν))) * stackVal hν P lam π L b = 0 := by
  rw [stackVal, ← map_mul, ← mul_assoc, Canon.KLR.e_mul_of_ne, zero_mul, map_zero]
  intro e
  exact h ((tripleEquiv hν).injective (orderSeq_injective μ π e))

section Black

variable {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsParameterPolynomials C Q) (w : Equiv.Perm (Fin l))

/-- The value of one valid piece of a Stendhal diagram. -/
theorem orderEmbedding_pieceVal {p : StendhalDiagram.Piece lam' ν} (h : p.IsValid) :
    orderEmbedding hQ.toOther lam μ w (StendhalAlgebra.toOther hQ (lam ∘ ⇑w⁻¹) hν
        (pieceVal Q (lam ∘ ⇑w⁻¹) (Sum.inl p : WStendhalDiagram.Piece lam' ν))) =
      stackVal hν hQ.toOther lam w [(Sum.inl p : WStendhalDiagram.Piece lam' ν)]
        (WStendhalDiagram.Piece.top (Sum.inl p)) := by
  rw [stackVal, stackWord_cons, stackWord_nil, mul_one, e_mul_pieceWord hν hQ.toOther lam w (p := Sum.inl p) h]
  rcases p with ⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩
  all_goals simp only [pieceVal, pieceWord, Sum.elim_inl, Sum.elim_inr,
    WStendhalDiagram.Piece.redPerm, inv_one, one_mul, WStendhalDiagram.Piece.bottom,
    StendhalDiagram.Piece.bottom]
  · rw [StendhalAlgebra.toOther_dot, orderEmbedding_x_mul_e]
    rfl
  · have ha : (s.relabel (lam ∘ ⇑w⁻¹)).Adjacent a := StendhalTriple.adjacent_of_neighbours h
    obtain ⟨l₁, l₂, h1, h2⟩ := ha.exists_split hν
    rw [dif_pos ha, StendhalAlgebra.toOther_cross,
      orderEmbedding_tau_mul_e _ h1 h2 (.inl (by simp))]
    rfl
  · have h' : (s.relabel (lam ∘ ⇑w⁻¹)).Step m (t.relabel (lam ∘ ⇑w⁻¹)) := h
    obtain ⟨l₁, l₂, h1, -, h2⟩ := h'.exists_split hν
    rw [dif_pos h', StendhalAlgebra.toOther_up hQ (lam := lam ∘ ⇑w⁻¹) hν h',
      orderEmbedding_tau_mul_e _ h1 h2 (.inr (by simp))]
    rfl
  · have h' : (s.relabel (lam ∘ ⇑w⁻¹)).Step m (t.relabel (lam ∘ ⇑w⁻¹)) := h
    obtain ⟨l₁, l₂, h1, -, h2⟩ := h'.exists_split' hν
    rw [dif_pos h', StendhalAlgebra.toOther_down hQ (lam := lam ∘ ⇑w⁻¹) hν h',
      orderEmbedding_tau_mul_e _ h1 h2 (.inl (by simp))]
    rfl

/-- The idempotent of a triple in an order. -/
theorem orderEmbedding_idem (s : StendhalTriple (lam ∘ ⇑w⁻¹) ν) :
    orderEmbedding hQ.toOther lam μ w (StendhalAlgebra.toOther hQ (lam ∘ ⇑w⁻¹) hν
        (StendhalAlgebra.idem Q _ s)) =
      redQuotientMap hQ.toOther lam μ (Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther lam)
        (orderSeq μ w (s.toTriple hν))) := by
  rw [StendhalAlgebra.toOther_idem, orderEmbedding_e]

/-- **Stacks of pieces of Stendhal diagrams** have their values in the corner of the order. -/
theorem stackVal_black {L : List (StendhalDiagram.Piece lam' ν)} {a b : StendhalTriple lam' ν}
    (h : IsStack (L.map Sum.inl) a b) :
    stackVal hν hQ.toOther lam w (L.map Sum.inl) b =
      orderEmbedding hQ.toOther lam μ w (StendhalAlgebra.toOther hQ (lam ∘ ⇑w⁻¹) hν
        (StendhalAlgebra.idem Q _ (b.relabel _) *
          listVal Q (lam ∘ ⇑w⁻¹) (L.map Sum.inl))) := by
  induction L generalizing b with
  | nil =>
    rw [List.map_nil, listVal_nil, mul_one, orderEmbedding_idem, stackVal, stackWord_nil, mul_one]
    rfl
  | cons p L ih =>
    obtain ⟨hv, rfl, hL⟩ := h
    obtain ⟨ht, hb, -⟩ := pieceVal_eq (μ := lam ∘ ⇑w⁻¹) Q
      (Sum.inl p : WStendhalDiagram.Piece lam' ν)
    rw [List.map_cons, listVal_cons, ← mul_assoc, ht, ← hb, mul_assoc, map_mul,
      orderEmbedding_mul, orderEmbedding_pieceVal hν lam hQ w hv, ← ih hL, ← List.singleton_append,
      stackVal_append hν hQ.toOther lam w
        (show IsStack [(Sum.inl p : WStendhalDiagram.Piece lam' ν)] _ _ from ⟨hv, rfl, rfl⟩)]
    simp [redPerm, WStendhalDiagram.Piece.redPerm]

end Black

end FloerLinks.Webster.RedKLR

end
