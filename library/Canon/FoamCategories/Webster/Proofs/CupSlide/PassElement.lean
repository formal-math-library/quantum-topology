import Canon.FoamCategories.Webster.Proofs.RedKLR.PairPass
import Canon.FoamCategories.Webster.Proofs.CupSlide.BlockValues
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossingBraid
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# The class of a red strand passed across a box

A red strand next to a box crosses the first red strand of the box, the black strands in the box
and the second red strand. The diagram gives an element of the bimodule of the product of the two
transpositions. Its value in the block of an order is the word of crossings in the positions that
it passes, and its degree is the sum of those of its crossings.

## Main statements

* `FloerLinks.Webster.RedStrip.exists_redPass_left`: a strand on the right of the box passes
  to its left, read from the top.
* `FloerLinks.Webster.RedStrip.exists_redPass_right`: a strand on the left passes to the right.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (Triple extParams redContent redCount redCount_append)
open Canon.KLR (passLetters crossingWord)
open KLR KLR.StendhalTriple RedKLR MulOpposite
open KLR.WStendhalDiagram (IsStack IsReducedFor redPerm redCross stackDegree)
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
  (C : QuantumGroup.CartanDatum I) (pair : Fin l → Fin l → ℤ)

/-! ### One crossing -/

/-- A red strand and a black one on its right cross in one piece, in their position. -/
theorem exists_piece_red_black {s : StendhalTriple lam ν} {A B : List (Option I)} {i : I}
    {m : Fin l} (h : s.word = A ++ none :: some i :: B) (hm : redCount A = m) :
    ∃ (t : StendhalTriple lam ν) (p : StendhalDiagram.Piece lam ν),
      t.word = A ++ some i :: none :: B ∧ IsStack [Sum.inl p] s t ∧
      (∀ {D₀ : Canon.CartanDatum I} (P : Canon.KLRParameters D₀ k)
          (lam₀ : Fin l → I → ℕ) (μ : I →₀ ℕ),
        pieceWord μ P lam₀ (Sum.inl p) = Canon.KLR.tau (extParams P lam₀) _ A.length) ∧
      ∀ σ, WStendhalDiagram.Piece.degree C pair σ (Sum.inl p) =
        (C.d i : ℤ) * lam (σ m) i := by
  have hred : s.word[A.length]? = some none := by rw [h]; simp
  have hblack : s.word[A.length + 1]? = some (some i) := by rw [h]; simp
  have hpos : redPos s.kappa m = A.length :=
    redPos_eq_of_redCount s hred (by rw [h]; simpa using hm)
  obtain ⟨b, hb, -⟩ := exists_of_getElem?_eq_some hblack
  obtain ⟨t, hst, -⟩ := exists_step_of_pos s (hpos.symm ▸ hb)
  refine ⟨t, StendhalDiagram.left m s t, ?_, ⟨hst, rfl, rfl⟩, ?_, fun σ => ?_⟩
  · rw [hst.word_eq, h, hpos, Canon.KLR.swapAt_append]
  · intro D₀ P lam₀ μ
    rw [← hpos]
    rfl
  · have hs : (s.kappa m : ℕ) < Multiset.card ν := hst.strand.isLt
    have hi : s.seq hst.strand = i := by
      have h' := getElem?_blackPos s hst.strand
      rw [hst.blackPos_strand, hpos, hblack] at h'
      simpa using h'.symm
    show WStendhalDiagram.redBlackDegree C σ m s = _
    rw [WStendhalDiagram.redBlackDegree, dif_pos hs]
    exact congrArg (fun i => (C.d i : ℤ) * lam (σ m) i) hi

/-- A black strand and a red one on its right cross in one piece, in their position. -/
theorem exists_piece_black_red {s : StendhalTriple lam ν} {A B : List (Option I)} {i : I}
    {m : Fin l} (h : s.word = A ++ some i :: none :: B) (hm : redCount A = m) :
    ∃ (t : StendhalTriple lam ν) (p : StendhalDiagram.Piece lam ν),
      t.word = A ++ none :: some i :: B ∧ IsStack [Sum.inl p] s t ∧
      (∀ {D₀ : Canon.CartanDatum I} (P : Canon.KLRParameters D₀ k)
          (lam₀ : Fin l → I → ℕ) (μ : I →₀ ℕ),
        pieceWord μ P lam₀ (Sum.inl p) = Canon.KLR.tau (extParams P lam₀) _ A.length) ∧
      ∀ σ, WStendhalDiagram.Piece.degree C pair σ (Sum.inl p) =
        (C.d i : ℤ) * lam (σ m) i := by
  have hblack : s.word[A.length]? = some (some i) := by rw [h]; simp
  have hred : s.word[A.length + 1]? = some none := by rw [h]; simp
  have hpos : redPos s.kappa m = A.length + 1 :=
    redPos_eq_of_redCount s hred (by
      rw [h, List.take_append, List.take_of_length_le (by omega)]
      simp [redCount_append, redCount, hm])
  obtain ⟨b, hb, -⟩ := exists_of_getElem?_eq_some hblack
  obtain ⟨r, hr, -⟩ := exists_step_to_of_pos s (a := b) (m := m) (by omega)
  have hpos' : redPos r.kappa m = A.length := by
    have := hr.redPos_target
    omega
  refine ⟨r, StendhalDiagram.right m r s, ?_, ⟨hr, rfl, rfl⟩, ?_, fun σ => ?_⟩
  · have h' := (Canon.KLR.swapAt_swapAt r.word A.length).symm
    rw [← hpos', ← hr.word_eq, hpos', h, Canon.KLR.swapAt_append] at h'
    exact h'
  · intro D₀ P lam₀ μ
    rw [← hpos']
    rfl
  · have hs : (r.kappa m : ℕ) < Multiset.card ν := hr.strand.isLt
    have hi : r.seq hr.strand = i := by
      have h' := getElem?_blackPos s hr.strand
      rw [hr.blackPos_strand_target, hpos', hblack] at h'
      have hseq : s.seq = r.seq := by rw [hr.1]
      rw [← hseq]
      simpa using h'.symm
    show WStendhalDiagram.redBlackDegree C σ m r = _
    rw [WStendhalDiagram.redBlackDegree, dif_pos hs]
    exact congrArg (fun i => (C.d i : ℤ) * lam (σ m) i) hi

/-! ### A red strand across black strands -/

omit [Field k] in
/-- Black strands are no red ones. -/
theorem redCount_map_some : ∀ bs : List I, redCount (bs.map some) = 0
  | [] => rfl
  | _ :: bs => by simpa [redCount] using redCount_map_some bs

/-- A red strand crosses black strands on its right one after another. -/
theorem exists_stack_red_blacks {s : StendhalTriple lam ν} {A : List (Option I)} {m : Fin l}
    (hm : redCount A = m) : ∀ {bs : List I} {B : List (Option I)},
    s.word = A ++ none :: (bs.map some ++ B) →
    ∃ (t : StendhalTriple lam ν) (L : List (StendhalDiagram.Piece lam ν)),
      t.word = A ++ (bs.map some ++ none :: B) ∧ IsStack (L.map Sum.inl) s t ∧
      (∀ {D₀ : Canon.CartanDatum I} (P : Canon.KLRParameters D₀ k) (lam₀ : Fin l → I → ℕ)
          (μ : I →₀ ℕ),
        stackWord μ P lam₀ (L.map Sum.inl) =
          crossingWord (extParams P lam₀) _ (passLetters A.length bs.length)) ∧
      ∀ σ, stackDegree C pair σ (L.map Sum.inl) =
        (bs.map fun i => (C.d i : ℤ) * lam (σ m) i).sum := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil =>
    exact fun {B} h => ⟨s, [], by simpa using h, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  | append_singleton bs i ih =>
    intro B h
    obtain ⟨t, L, ht, hL, hw, hd⟩ := ih (B := some i :: B) (by simpa using h)
    obtain ⟨t', p, ht', hp, hpw, hpd⟩ := exists_piece_red_black (k := k) C pair (s := t)
      (A := A ++ bs.map some) (B := B) (i := i) (m := m) (by simpa using ht)
      (by rw [redCount_append, redCount_map_some, hm, add_zero])
    refine ⟨t', p :: L, by simpa using ht', ⟨hp.1, hp.2.1, hp.2.2 ▸ hL⟩, ?_, fun σ => ?_⟩
    · intro D₀ P lam₀ μ
      rw [List.map_cons, stackWord_cons, hw, hpw, List.length_append, List.length_append,
        List.length_map, List.length_singleton, RedKLR.passLetters_succ,
        Canon.KLR.crossingWord_cons]
    · rw [List.map_cons, stackDegree, hpd, WStendhalDiagram.Piece.redPerm, Sum.elim_inl, mul_one,
        hd, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_comm]

/-- A red strand crosses black strands on its left one after another. -/
theorem exists_stack_blacks_red {s : StendhalTriple lam ν} : ∀ {bs : List I}
    {A B : List (Option I)} {m : Fin l}, redCount A = m →
    s.word = A ++ (bs.map some ++ none :: B) →
    ∃ (t : StendhalTriple lam ν) (L : List (StendhalDiagram.Piece lam ν)),
      t.word = A ++ none :: (bs.map some ++ B) ∧ IsStack (L.map Sum.inl) s t ∧
      (∀ {D₀ : Canon.CartanDatum I} (P : Canon.KLRParameters D₀ k) (lam₀ : Fin l → I → ℕ)
          (μ : I →₀ ℕ),
        stackWord μ P lam₀ (L.map Sum.inl) =
          crossingWord (extParams P lam₀) _ (List.range' A.length bs.length)) ∧
      ∀ σ, stackDegree C pair σ (L.map Sum.inl) =
        (bs.map fun i => (C.d i : ℤ) * lam (σ m) i).sum := by
  intro bs
  induction bs with
  | nil =>
    exact fun {A B m} _ h => ⟨s, [], by simpa using h, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  | cons i bs ih =>
    intro A B m hm h
    obtain ⟨t, L, ht, hL, hw, hd⟩ := ih (A := A ++ [some i]) (B := B) (m := m)
      (by simp [redCount_append, redCount, hm]) (by simpa using h)
    obtain ⟨t', p, ht', hp, hpw, hpd⟩ := exists_piece_black_red (k := k) C pair (s := t)
      (A := A) (B := bs.map some ++ B) (i := i) (m := m) (by simpa using ht) hm
    refine ⟨t', p :: L, by simpa using ht', ⟨hp.1, hp.2.1, hp.2.2 ▸ hL⟩, ?_, fun σ => ?_⟩
    · intro D₀ P lam₀ μ
      rw [List.map_cons, stackWord_cons, hw, hpw, List.length_cons, List.range'_succ,
        Canon.KLR.crossingWord_cons, List.length_append, List.length_singleton]
    · rw [List.map_cons, stackDegree, hpd, WStendhalDiagram.Piece.redPerm, Sum.elim_inl, mul_one,
        hd, List.map_cons, List.sum_cons]

/-! ### The class of a stack -/

variable {Q : I → I → MvPolynomial (Fin 2) k} {w : Equiv.Perm (Fin l)}

/-- A reduced stack has a class between its two arrangements, with the value of its word and its
degree. -/
theorem exists_class_of_stack {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    {L : List (WStendhalDiagram.Piece lam ν)} (hL : IsStack L (s.relabel lam) t)
    (hw : IsReducedFor w L) :
    ∃ x : BraidingBimodule Q lam w ν,
      TensorProductAlgebra.idem Q lam t • x = x ∧
      op (TensorProductAlgebra.idem Q (lam ∘ ⇑w⁻¹) s) • x = x ∧
      (∀ {C₀ : QuantumGroup.CartanDatum I} (hQ : IsParameterPolynomials C₀ Q)
          (lam₀ : Fin l → I → ℕ) {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
          (π : Equiv.Perm (Fin l)) (h : lam = lam₀ ∘ ⇑π⁻¹),
        braidingValue hQ lam₀ hν π w h x = colourValue hQ.toOther lam₀ μ
          (stackWord μ hQ.toOther lam₀ L *
            Canon.KLR.e _ (orderSeq μ (w * π) (s.toTriple hν)))) ∧
      x ∈ BraidingBimodule.degreePiece Q lam w ν
        (fun z => WStendhalDiagram.pairDegree C pair z.2.2) (stackDegree C pair 1 L) := by
  let z : WStendhalModule.Index lam w ν := ⟨s, t, WStendhalDiagram.mk L hL hw⟩
  refine ⟨BraidingBimodule.mk Q lam w ν (LocalWQuotient.mk (WStendhalModule.of z)), ?_, ?_, ?_,
    Submodule.subset_span ⟨z, rfl, rfl⟩⟩
  · refine (BraidingBimodule.gen_smul_mk (Sum3.in₀ t) _).trans ?_
    refine congrArg (fun y => BraidingBimodule.mk Q lam w ν (LocalWQuotient.mk y)) ?_
    refine (WStendhalModule.extend_of _ _).trans ?_
    exact dif_pos rfl
  · refine (BraidingBimodule.op_gen_smul_mk (Sum3.in₀ s) _).trans ?_
    refine congrArg (fun y => BraidingBimodule.mk Q lam w ν (LocalWQuotient.mk y)) ?_
    refine (WStendhalModule.extend_of _ _).trans ?_
    refine (dif_pos rfl).trans ?_
    exact congrArg (fun D => WStendhalModule.of (⟨s, t, D⟩ : WStendhalModule.Index lam w ν))
      (congrArg (Quot.mk _) (Subtype.ext (List.append_nil L)))
  · intro C₀ hQ lam₀ μ hν π h
    refine (braidingValue_class hQ lam₀ hν π w h (WStendhalModule.of z)).trans ?_
    rw [quotientVal_mk]
    refine (congrArg (blockMap hQ.toOther lam₀ μ)
      ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _))).trans ?_
    show blockMap _ _ _ (stackVal hν hQ.toOther lam₀ π L t) = _
    rw [stackVal, e_mul_stackWord hν hQ.toOther lam₀ π hL, hw.1, inv_inv]
    rfl

/-! ### The passes -/

variable {i₁ i₂ : Fin (l - 1)}

omit [Field k] in
/-- Two red strands next to each other cross in their position. -/
theorem isStack_redCross {i : Fin (l - 1)} {s : StendhalTriple lam ν} {A B : List (Option I)}
    (h : s.word = A ++ none :: none :: B) (hA : redCount A = i) :
    IsStack [redCross i s] s s ∧ redPos s.kappa (lo i) = A.length := by
  have hlo : redPos s.kappa (lo i) = A.length :=
    redPos_eq_of_redCount s (by rw [h]; simp) (by rw [h]; simpa using hA)
  have hhi : redPos s.kappa (hi i) = A.length + 1 :=
    redPos_eq_of_redCount s (by rw [h]; simp)
      (by rw [h, List.take_append, List.take_of_length_le (by omega)]
          simp [redCount_append, redCount, hA])
  refine ⟨⟨show s.kappa (lo i) = s.kappa (hi i) from Fin.ext ?_, rfl, rfl⟩, hlo⟩
  have hv : ((hi i : Fin l) : ℕ) = (lo i : ℕ) + 1 := rfl
  simp only [redPos] at hlo hhi
  omega

/-- **A red strand passed to the left across a box**, read from the top: the class, its value and
its degree. -/
theorem exists_redPass_left (hi₁ : (i₁ : ℕ) = i₂ + 1)
    {s : StendhalTriple (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) ν}
    {A B : List (Option I)} {bs : List I}
    (hs : s.word = A ++ none :: none :: (bs.map some ++ none :: B)) (hA : redCount A = i₂) :
    ∃ t : StendhalTriple lam ν, t.word = A ++ none :: (bs.map some ++ none :: none :: B) ∧
      ∃ x : BraidingBimodule Q lam (crossingPerm i₂ * crossingPerm i₁) ν,
        TensorProductAlgebra.idem Q lam t • x = x ∧
        op (TensorProductAlgebra.idem Q _ s) • x = x ∧
        (∀ {C₀ : QuantumGroup.CartanDatum I} (hQ : IsParameterPolynomials C₀ Q)
            (lam₀ : Fin l → I → ℕ) {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
            (π : Equiv.Perm (Fin l)) (h : lam = lam₀ ∘ ⇑π⁻¹),
          braidingValue hQ lam₀ hν π (crossingPerm i₂ * crossingPerm i₁) h x =
            colourValue hQ.toOther lam₀ μ
              (crossingWord (extParams hQ.toOther lam₀) _ (passLetters A.length (bs.length + 2)) *
                Canon.KLR.e _ (orderSeq μ (crossingPerm i₂ * crossingPerm i₁ * π)
                  (s.toTriple hν)))) ∧
        x ∈ BraidingBimodule.degreePiece Q lam (crossingPerm i₂ * crossingPerm i₁) ν
          (fun z => WStendhalDiagram.pairDegree C pair z.2.2)
          ((bs.map fun i => (C.d i : ℤ) * lam (hi i₁) i).sum -
            (pair (lo i₁) (hi i₁) + pair (lo i₂) (hi i₁))) := by
  set s' : StendhalTriple lam ν := s.relabel lam
  have hs' : s'.word = A ++ none :: none :: (bs.map some ++ none :: B) := hs
  obtain ⟨hb, hbpos⟩ := isStack_redCross hs' hA
  obtain ⟨t, L, ht, hL, hLw, hLd⟩ := exists_stack_red_blacks (k := k) C pair (s := s')
    (A := A ++ [none]) (m := hi i₂) (bs := bs) (B := none :: B)
    (by simp [redCount_append, redCount, hA]) (by simpa using hs')
  obtain ⟨hc, hcpos⟩ := isStack_redCross (i := i₁) (A := A ++ none :: bs.map some) (B := B)
    (by simpa using ht) (by rw [redCount_append, redCount, redCount_map_some, hA, hi₁])
  have hstack : IsStack (redCross i₁ t :: (L.map Sum.inl ++ [redCross i₂ s'])) s' t :=
    ⟨hc.1, rfl, hL.append hb⟩
  have hperm : redPerm (L.map Sum.inl : List (WStendhalDiagram.Piece lam ν)) = 1 :=
    WStendhalDiagram.redPerm_map_inl L
  have hlo : lo i₁ = hi i₂ := Fin.ext hi₁
  have hne : lo i₂ ≠ lo i₁ ∧ lo i₂ ≠ hi i₁ := by
    constructor <;> (intro e; have e' := congrArg Fin.val e; simp [hi₁] at e' <;> omega)
  have hred : IsReducedFor (crossingPerm i₂ * crossingPerm i₁)
      (redCross i₁ t :: (L.map Sum.inl ++ [redCross i₂ s'])) := by
    constructor
    · rw [← List.singleton_append, WStendhalDiagram.redPerm_append,
        WStendhalDiagram.redPerm_append, hperm]
      simp [redPerm, redCross, WStendhalDiagram.Piece.redPerm, crossingPerm, mul_inv_rev]
    · rw [inversions_crossingPerm_mul_adjacent (.inr hi₁), FoamCat.Webster.inversions_swap_lo_hi,
        FoamCat.Webster.inversions_swap_lo_hi]
      simp [redCross, WStendhalDiagram.Piece.redCount, Function.comp_def]
  obtain ⟨x, hx₁, hx₂, hx₃, hx₄⟩ := exists_class_of_stack C pair (Q := Q) hstack hred
  refine ⟨t, by simpa using ht.trans (by simp), x, hx₁, hx₂, ?_, ?_⟩
  · intro C₀ hQ lam₀ μ hν π h
    rw [hx₃ hQ lam₀ hν π h, stackWord_cons, stackWord_append, hLw, stackWord_cons, stackWord_nil,
      mul_one]
    congr 2
    show Canon.KLR.tau _ _ (redPos t.kappa (lo i₁)) * (_ *
      Canon.KLR.tau _ _ (redPos s'.kappa (lo i₂))) = _
    rw [hcpos, hbpos, RedKLR.passLetters_succ, passLetters, Canon.KLR.crossingWord_cons,
      Canon.KLR.crossingWord_append]
    simp [crossingWord, add_left_comm]
  · convert hx₄ using 2
    rw [stackDegree, WStendhalDiagram.stackDegree_append, hLd, hperm, mul_one, stackDegree,
      stackDegree]
    simp only [WStendhalDiagram.Piece.degree, redCross, WStendhalDiagram.Piece.redPerm,
      Sum.elim_inr, Equiv.Perm.one_apply, one_mul, add_zero]
    rw [← hlo, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
    ring

/-- **A red strand passed to the right across a box**, read from the top: the class, its value and
its degree. -/
theorem exists_redPass_right (hi₂ : (i₂ : ℕ) = i₁ + 1)
    {s : StendhalTriple (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) ν}
    {A B : List (Option I)} {bs : List I}
    (hs : s.word = A ++ none :: (bs.map some ++ none :: none :: B)) (hA : redCount A = i₁) :
    ∃ t : StendhalTriple lam ν, t.word = A ++ none :: none :: (bs.map some ++ none :: B) ∧
      ∃ x : BraidingBimodule Q lam (crossingPerm i₂ * crossingPerm i₁) ν,
        TensorProductAlgebra.idem Q lam t • x = x ∧
        op (TensorProductAlgebra.idem Q _ s) • x = x ∧
        (∀ {C₀ : QuantumGroup.CartanDatum I} (hQ : IsParameterPolynomials C₀ Q)
            (lam₀ : Fin l → I → ℕ) {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
            (π : Equiv.Perm (Fin l)) (h : lam = lam₀ ∘ ⇑π⁻¹),
          braidingValue hQ lam₀ hν π (crossingPerm i₂ * crossingPerm i₁) h x =
            colourValue hQ.toOther lam₀ μ
              (crossingWord (extParams hQ.toOther lam₀) _
                  (List.range' A.length (bs.length + 2)) *
                Canon.KLR.e _ (orderSeq μ (crossingPerm i₂ * crossingPerm i₁ * π)
                  (s.toTriple hν)))) ∧
        x ∈ BraidingBimodule.degreePiece Q lam (crossingPerm i₂ * crossingPerm i₁) ν
          (fun z => WStendhalDiagram.pairDegree C pair z.2.2)
          ((bs.map fun i => (C.d i : ℤ) * lam (lo i₁) i).sum -
            (pair (lo i₁) (hi i₁) + pair (lo i₁) (hi i₂))) := by
  set s' : StendhalTriple lam ν := s.relabel lam
  have hs' : s'.word = A ++ none :: (bs.map some ++ none :: none :: B) := hs
  obtain ⟨hb, hbpos⟩ := isStack_redCross (i := i₂) (A := A ++ none :: bs.map some) (B := B)
    (s := s') (by simpa using hs') (by rw [redCount_append, redCount, redCount_map_some, hA, hi₂])
  obtain ⟨t, L, ht, hL, hLw, hLd⟩ := exists_stack_blacks_red (k := k) C pair (s := s')
    (A := A ++ [none]) (m := hi i₁) (bs := bs) (B := none :: B)
    (by simp [redCount_append, redCount, hA]) (by simpa using hs')
  obtain ⟨hc, hcpos⟩ := isStack_redCross (i := i₁) (A := A) (s := t) (by simpa using ht) hA
  have hstack : IsStack (redCross i₁ t :: (L.map Sum.inl ++ [redCross i₂ s'])) s' t :=
    ⟨hc.1, rfl, hL.append hb⟩
  have hperm : redPerm (L.map Sum.inl : List (WStendhalDiagram.Piece lam ν)) = 1 :=
    WStendhalDiagram.redPerm_map_inl L
  have hlo : hi i₁ = lo i₂ := Fin.ext hi₂.symm
  have hne : hi i₂ ≠ lo i₁ ∧ hi i₂ ≠ hi i₁ := by
    constructor <;> (intro e; have e' := congrArg Fin.val e; simp [hi₂] at e' <;> omega)
  have hred : IsReducedFor (crossingPerm i₂ * crossingPerm i₁)
      (redCross i₁ t :: (L.map Sum.inl ++ [redCross i₂ s'])) := by
    constructor
    · rw [← List.singleton_append, WStendhalDiagram.redPerm_append,
        WStendhalDiagram.redPerm_append, hperm]
      simp [redPerm, redCross, WStendhalDiagram.Piece.redPerm, crossingPerm, mul_inv_rev]
    · rw [inversions_crossingPerm_mul_adjacent (.inl hi₂), FoamCat.Webster.inversions_swap_lo_hi,
        FoamCat.Webster.inversions_swap_lo_hi]
      simp [redCross, WStendhalDiagram.Piece.redCount, Function.comp_def]
  obtain ⟨x, hx₁, hx₂, hx₃, hx₄⟩ := exists_class_of_stack C pair (Q := Q) hstack hred
  refine ⟨t, by simpa using ht.trans (by simp), x, hx₁, hx₂, ?_, ?_⟩
  · intro C₀ hQ lam₀ μ hν π h
    rw [hx₃ hQ lam₀ hν π h, stackWord_cons, stackWord_append, hLw, stackWord_cons, stackWord_nil,
      mul_one]
    congr 2
    show Canon.KLR.tau _ _ (redPos t.kappa (lo i₁)) * (_ *
      Canon.KLR.tau _ _ (redPos s'.kappa (lo i₂))) = _
    rw [hcpos, hbpos, List.range'_succ, Canon.KLR.crossingWord_cons, List.range'_1_concat,
      Canon.KLR.crossingWord_append]
    simp [crossingWord, add_comm, add_left_comm]
  · convert hx₄ using 2
    rw [stackDegree, WStendhalDiagram.stackDegree_append, hLd, hperm, mul_one, stackDegree,
      stackDegree]
    simp only [WStendhalDiagram.Piece.degree, redCross, WStendhalDiagram.Piece.redPerm,
      Sum.elim_inr, Equiv.Perm.one_apply, one_mul, add_zero]
    rw [← hlo, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
    ring

/-! ### The degree of a pass of a box -/

open FoamCat.Webster KLR.CupCap QuantumGroup in
/-- The pairings of a label with a weight and with its dual sum to its crossings with the black
strands of their box, so a pass across a box has degree `0`. -/
theorem sum_scaledDegree_eq_redPair [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ}
    [NeZero D] (hD : (D : ℤ) = C.index) {w : List I} (hw : C.IsLongestWord w) {a b r : Fin l}
    (hab : lam b = dualWeight C w (lam a)) {bs : List I}
    (hbs : (bs : Multiset I) = content C w (lam a)) :
    (bs.map fun i => ((scaledDatum C D).d i : ℤ) * lam r i).sum =
      redPair C D lam a r + redPair C D lam b r := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw
  have hne : C.index ≠ 0 := (C.index_pos hC).ne'
  have hroot : C.toWeight (fun i => ((content C w (lam a)).count i : ℤ)) =
      (fun i => (lam a i : ℤ)) + fun i => (lam b i : ℤ) := by
    rw [content_eq_divContent, toWeight_count_divContent]
    refine (sum_extremalSequence C hC (lam a) [] w hw.1).trans ?_
    rw [List.nil_append, List.reverse_nil, sub_eq_add_neg]
    refine congrArg₂ (· + ·) rfl (funext fun i => ?_)
    rw [hab, natCast_dualWeight C hw]
    rfl
  rw [redPair, redPair, hD, Int.mul_ediv_cancel_left _ hne, Int.mul_ediv_cancel_left _ hne,
    ← CartanDatum.scaledWeightForm_add_left, ← hroot, C.scaledWeightForm_toWeight_left, ← hD,
    ← hbs, CartanDatum.form, Finset.mul_sum]
  simp only [Multiset.coe_count]
  rw [Finset.sum_list_map_count, Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    rw [List.count_eq_zero.2 (by simpa using hi), zero_smul]]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [scaledDatum]
  ring

open FoamCat.Webster in
/-- The pairing of two red labels is symmetric. -/
theorem redPair_comm [Fintype I] [DecidableEq I] (C : QuantumGroup.CartanDatum I) (D : ℕ)
    (a b : Fin l) : redPair C D lam a b = redPair C D lam b a := by
  rw [redPair, redPair, QuantumGroup.CartanDatum.scaledWeightForm_comm]

end FloerLinks.Webster.RedStrip

end
