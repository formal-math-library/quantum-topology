/-
One cup below the box of another.
-/
import Canon.FoamCategories.Webster.Proofs.CupStack.BoxWindow

/-!
# The product of two cups

In the product of the bimodules of two cups the upper cup has its maximum at a gap `Q₁` of an
arrangement and the lower one at a gap `Q₂` outside the box of the upper one, in all the
arrangements of that box at once. The classes obtained span, dots and crossings away from both
gaps pass them, both gaps move by crossings, and exactly what one of the boxes kills, the upper
one read at its shifted position `O`, goes to zero.

## Main definitions

* `FloerLinks.Webster.IsStackGap`: the two gaps.
* `FloerLinks.Webster.stackClass`, `FloerLinks.Webster.stackKilled`: the classes and what
  the boxes kill.

## Main results

* `FloerLinks.Webster.op_smul_stackClass_eq_zero_iff`,
  `FloerLinks.Webster.exists_idem_smul_eq_stackClass`.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open RightGradedModuleCat.GradedBimodule
open KLR.StendhalTriple
open KLRAlgebra (Seq lo hi)
open Canon.Stendhal (redCount redCount_append)

section Products

universe u' v' t'

variable {R : Type v'} [CommRing R] {A B E : Type u'} [Ring A] [Algebra R A] [Ring B]
  [Algebra R B] [Ring E] [Algebra R E] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {ℰ : ℤ → Submodule R E}
  (G : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) (H : RightGradedModuleCat.GradedBimodule ℬ ℰ ℤ)

omit [GradedAlgebra 𝒜] in
/-- The algebra between moves across a tensor. -/
theorem prodTmul_op_smul (x : G.carrier) (r : B) (y : H.carrier) :
    prodTmul G H (op r • x) y = prodTmul G H x (r • y) :=
  tmulHom_smul x r y

omit [GradedAlgebra 𝒜] in
/-- The left action on a tensor. -/
theorem smul_prodTmul (r : A) (x : G.carrier) (y : H.carrier) :
    r • prodTmul G H x y = prodTmul G H (r • x) y :=
  rfl

omit [GradedAlgebra 𝒜] in
/-- The right action on a tensor. -/
theorem op_smul_prodTmul (r : E) (x : G.carrier) (y : H.carrier) :
    op r • prodTmul G H x y = prodTmul G H x (op r • y) :=
  rfl

omit [GradedAlgebra 𝒜] in
/-- A functional on the right factor that kills what kills a class of the left factor, which
spans the part at an idempotent, reads the tensors with that class. -/
theorem exists_lift_of_span {X : Type*} [AddCommGroup X] {e : A} {γ : G.carrier}
    (hγ : e • γ = γ) (hspan : ∀ x : G.carrier, ∃ z : B, e • x = op z • γ)
    (φ : H.carrier →+ X) (hφ : ∀ z : B, op z • γ = 0 → ∀ y, φ (z • y) = 0) :
    ∃ Ψ : (prodBimodule G H).carrier →+ X, ∀ y, Ψ (prodTmul G H γ y) = φ y := by
  choose z hz using hspan
  have hdet : ∀ r r' : B, op r • γ = op r' • γ → ∀ y, φ (r • y) = φ (r' • y) := by
    intro r r' he y
    rw [← sub_eq_zero, ← map_sub, ← sub_smul]
    exact hφ _ (by rw [op_sub, sub_smul, he, sub_self]) y
  refine ⟨BalancedTensorProduct.lift (AddMonoidHom.mk'
    (fun x => φ.comp (DistribSMul.toAddMonoidHom _ (z x))) fun x x' => AddMonoidHom.ext fun y => ?_)
    fun x r y => ?_, fun y => ?_⟩
  · show φ (z (x + x') • y) = φ (z x • y) + φ (z x' • y)
    rw [← map_add, ← add_smul]
    refine hdet _ _ ?_ y
    rw [← hz, smul_add, hz, hz, op_add, add_smul]
  · show φ (z (op r • x) • y) = φ (z x • r • y)
    rw [smul_smul]
    refine hdet _ _ ?_ y
    rw [← hz, smul_comm, hz, smul_smul, ← op_mul]
  · show φ (z γ • y) = φ y
    rw [hdet _ 1 (by rw [← hz, hγ, op_one, one_smul]), one_smul]

omit [GradedAlgebra 𝒜] in
/-- What takes all tensors to multiples of one element takes everything there. -/
theorem exists_smul_eq_of_tmul {r : A} {γ : (prodBimodule G H).carrier}
    (h : ∀ x y, ∃ z : E, r • prodTmul G H x y = op z • γ) (e : (prodBimodule G H).carrier) :
    ∃ z : E, r • e = op z • γ := by
  induction e using tmulHom_induction with
  | zero =>
    refine ⟨0, ?_⟩
    show r • (0 : (prodBimodule G H).carrier) = _
    rw [smul_zero, op_zero, zero_smul]
  | tmul x y => exact h x y
  | add x y hx hy =>
    obtain ⟨z, hz⟩ := hx
    obtain ⟨z', hz'⟩ := hy
    have e : ∀ u v : (prodBimodule G H).carrier, r • (u + v) = r • u + r • v := smul_add r
    refine ⟨z + z', (e x y).trans ?_⟩
    rw [hz, hz', op_add, add_smul]

end Products

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ)
  (w : List I) {l : ℕ} (lamP : Fin (l + 4) → I → ℕ) (a : Fin (l + 1)) (b : Fin (l + 3))
  {ν : Multiset I}

/-- The red strands between two cups. -/
abbrev midRow : Fin (l + 2) → I → ℕ := lamP ∘ gapSkip (l := l + 2) b

/-- The black strands of the upper box. -/
abbrev upperContent : Multiset I := capContent C w (midRow lamP b) a

/-- The black strands of the lower box. -/
abbrev lowerContent : Multiset I := capContent C w (l := l + 2) lamP b

/-- The tensors of the classes of two cups. -/
abbrev stackTmul (ν : Multiset I) :
    (cupBimodule C Q D w (midRow lamP b) a ν).carrier →+
      (cupBimodule C Q D w (l := l + 2) lamP b (ν + upperContent C w lamP a b)).carrier →+
        (prodBimodule (cupBimodule C Q D w (midRow lamP b) a ν)
          (cupBimodule C Q D w (l := l + 2) lamP b (ν + upperContent C w lamP a b))).carrier :=
  prodTmul _ _

/-- Gaps for two cups, the lower one outside the box of the upper one at the shifted position
`O`. -/
structure IsStackGap (W : List (Option I)) (Q₁ Q₂ O : ℕ) : Prop where
  /-- The gap of the upper cup. -/
  le_length : Q₁ ≤ W.length
  /-- The red strands on its left. -/
  redCount_take : redCount (W.take Q₁) = a
  /-- The gap of the lower cup, below every arrangement of the upper box. -/
  inner : ∀ X : List (Option I), X.length = Multiset.card (upperContent C w lamP a b) + 2 → redCount
      X = 2 →
    Q₂ ≤ (insertWord W Q₁ X).length ∧ redCount ((insertWord W Q₁ X).take Q₂) = b
  /-- The position of the upper box below the lower one. -/
  shift : ∀ i < Multiset.card (upperContent C w lamP a b) + 2, boxShiftPos Q₂
      (Multiset.card (lowerContent C w lamP b)) (Q₁ + i) = O + i
  /-- The lower gap is outside the upper box. -/
  ne : ∀ i, i + 1 < Multiset.card (upperContent C w lamP a b) + 2 → Q₁ + i + 1 ≠ Q₂

/-- The middle arrangements of both boxes. -/
def stackIdem (W : List (Option I)) (Q₁ Q₂ : ℕ) :
    TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) :=
  ∑ᶠ L : Seq (upperContent C w lamP a b), gapIdem Q lamP (lowerContent C w lamP b)
      (insertWord W Q₁ (boxWord (List.ofFn L.1))) Q₂

/-- The classes of the lower cup below all the arrangements of the upper box. -/
def boxSum (ν : Multiset I) (W : List (Option I)) (Q₁ Q₂ : ℕ) :
    (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))).carrier :=
  ∑ s : StendhalTriple (capPair (midRow lamP b) a) (upperContent C w lamP a b),
    cupWordClass C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))
        (insertWord W Q₁ s.word) Q₂

/-- The class of two cups at gaps of an arrangement. -/
def stackClass (ν : Multiset I) (t : StendhalTriple ((midRow lamP b) ∘ gapSkip a) ν) (Q₁ Q₂ : ℕ) :
    (prodBimodule (cupBimodule C Q D w (midRow lamP b) a ν)
      (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b)))).carrier :=
  prodTmul _ _ (gapClass C Q D w (midRow lamP b) a t Q₁) (boxSum C Q D w lamP a b ν t.word Q₁ Q₂)

/-- The placements of the lower box in all the middle arrangements of the upper one. -/
def lowerBox (W : List (Option I)) (Q₁ Q₂ : ℕ)
    (s : StendhalTriple (capPair (l := l + 2) lamP b) (lowerContent C w lamP b)) :
    TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) :=
  ∑ᶠ L : Seq (upperContent C w lamP a b),
    idemWord Q lamP (insertWord (insertWord W Q₁ (boxWord (List.ofFn L.1))) Q₂ s.word)

/-- What the two boxes kill. -/
def stackKilled (W : List (Option I)) (Q₁ Q₂ O : ℕ) :
    Submodule (TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) +
        (lowerContent C w lamP b)))ᵐᵒᵖ
      (TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b))) :=
  Submodule.span _ (insert (1 - stackIdem C Q w lamP a b W Q₁ Q₂)
    (((fun v => stackIdem C Q w lamP a b W Q₁ Q₂ *
        windowDiagram Q lamP Q₂ (lowerBox C Q w lamP a b W Q₁ Q₂) v) ''
        boxKills C Q D w (lamP b.castSucc) (lamP b.succ)) ∪
      ((fun v => stackIdem C Q w lamP a b W Q₁ Q₂ *
        windowDiagram Q lamP O (fun s : StendhalTriple (capPair (midRow lamP b) a)
            (upperContent C w lamP a b) =>
          gapIdem Q lamP (lowerContent C w lamP b) (insertWord W Q₁ s.word) Q₂) v) ''
        boxKills C Q D w ((midRow lamP b) a.castSucc) ((midRow lamP b) a.succ))))

variable {C Q D w lamP a b} {W : List (Option I)} {Q₁ Q₂ O : ℕ}

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The words of the upper box below an arrangement. -/
theorem word_insertTriple_eq {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
    {g : Multiset I} (x : CapPlace lamPlus j ν) (s : StendhalTriple (capPair lamPlus j) g) :
    (insertTriple x s).word = insertWord x.triple.word (x.pos + j) s.word :=
  word_insertTriple x s

omit [Fintype I] [DecidableEq I] in
/-- A middle word of a box has two red strands. -/
theorem redCount_boxWord (L : List I) : redCount (boxWord L) = 2 := by
  simp only [boxWord, List.cons_append]
  induction L with
  | nil => rfl
  | cons i L ih => simpa [redCount] using ih

omit [Fintype I] [DecidableEq I] in
/-- A middle word of the upper box is that of an arrangement. -/
theorem exists_word_eq_boxWord {r : Fin 2 → I → ℕ} {g : Multiset I} (L : Seq g) :
    ∃ s : StendhalTriple r g, s.word = boxWord (List.ofFn L.1) :=
  ⟨middleTriple r L, word_middle _ rfl rfl⟩

variable (h : IsStackGap C w lamP a b W Q₁ Q₂ O)

include h

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] [DecidableEq I] in
/-- The lower gap below a word of the upper box. -/
theorem IsStackGap.inner_word (s : StendhalTriple (capPair (midRow lamP b) a)
    (upperContent C w lamP a b)) :
    Q₂ ≤ (insertWord W Q₁ s.word).length ∧
      redCount ((insertWord W Q₁ s.word).take Q₂) = b :=
  h.inner _ (by simp) (redCount_word_box s)

omit [Fintype I] in
/-- The middle arrangements of the upper box keep the classes below them. -/
theorem gapIdem_smul_boxSum :
    gapIdem (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b) (upperContent C w lamP a b) W
        Q₁ • boxSum C Q D w lamP a b ν W Q₁ Q₂ =
      ∑ᶠ L : Seq (upperContent C w lamP a b), cupWordClass C Q D w (l := l + 2) lamP b
          (ν + (upperContent C w lamP a b))
        (insertWord W Q₁ (boxWord (List.ofFn L.1))) Q₂ := by
  classical
  rw [gapIdem_eq_sum, finsum_eq_sum_of_fintype, Finset.sum_smul]
  refine Finset.sum_congr rfl fun L _ => ?_
  obtain ⟨s, hs⟩ := exists_word_eq_boxWord (r := capPair (midRow lamP b) a) L
  rw [← hs, boxSum, Finset.smul_sum, Finset.sum_eq_single s]
  · exact idemWord_smul_cupWordClass
  · exact fun s' _ hne => idemWord_smul_cupWordClass_of_ne fun e =>
      hne (word_injective (eq_of_insertWord_eq h.le_length h.le_length (by simp) e).2).symm
  · exact fun hn => absurd (Finset.mem_univ s) hn

omit [Fintype I] in
/-- The middle arrangements of both boxes fix the middle classes. -/
theorem stackIdem_smul_gapIdem_smul_boxSum :
    op (stackIdem (ν := ν) C Q w lamP a b W Q₁ Q₂) •
        gapIdem (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b) (upperContent C w lamP a b)
            W Q₁ • boxSum C Q D w lamP a b ν W Q₁ Q₂ =
      gapIdem (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b) (upperContent C w lamP a b) W
          Q₁ • boxSum C Q D w lamP a b ν W Q₁ Q₂ := by
  classical
  rw [gapIdem_smul_boxSum h, finsum_eq_sum_of_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  obtain ⟨s, hs⟩ := exists_word_eq_boxWord (r := capPair (midRow lamP b) a) L
  have hi := h.inner_word s
  conv_lhs => rw [← hs, ← gapIdem_smul_cupWordClass hi.1, smul_smul, ← op_mul]
  rw [show gapIdem Q lamP (lowerContent C w lamP b) (insertWord W Q₁ s.word) Q₂ *
      stackIdem (ν := ν) C Q w lamP a b W Q₁ Q₂ =
      gapIdem Q lamP (lowerContent C w lamP b) (insertWord W Q₁ s.word) Q₂ from ?_,
          gapIdem_smul_cupWordClass hi.1, hs]
  rw [stackIdem, finsum_eq_sum_of_fintype]
  refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single L (fun L' _ hne => ?_)
    fun hn => absurd (Finset.mem_univ L) hn).trans (by rw [← hs, gapIdem_mul_self hi.1]))
  obtain ⟨s', hs'⟩ := exists_word_eq_boxWord (r := capPair (midRow lamP b) a) L'
  rw [← hs']
  refine gapIdem_mul_gapIdem_of_ne hi.1 (h.inner_word s').1 fun e => hne ?_
  have he := (eq_of_insertWord_eq h.le_length h.le_length (by simp) e).2
  rw [hs, hs'] at he
  exact (Subtype.ext (List.ofFn_injective (boxWord_injective he))).symm

omit [Fintype I] in
/-- An arrangement of the upper box picks its class below. -/
theorem idemWord_smul_boxSum (s : StendhalTriple (capPair (midRow lamP b) a)
    (upperContent C w lamP a b)) :
    idemWord (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b) (insertWord W Q₁ s.word) •
        boxSum C Q D w lamP a b ν W Q₁ Q₂ =
      cupWordClass C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))
          (insertWord W Q₁ s.word) Q₂ := by
  classical
  rw [boxSum, Finset.smul_sum, Finset.sum_eq_single s]
  · exact idemWord_smul_cupWordClass
  · exact fun s' _ hne => idemWord_smul_cupWordClass_of_ne fun e =>
      hne (word_injective (eq_of_insertWord_eq h.le_length h.le_length (by simp) e).2).symm
  · exact fun hn => absurd (Finset.mem_univ s) hn

omit [Fintype I] in
/-- The middle arrangements of the lower box below an arrangement of the upper one pick its
class. -/
theorem op_gapIdem_smul_boxSum (s : StendhalTriple (capPair (midRow lamP b) a)
    (upperContent C w lamP a b)) :
    op (gapIdem (ν := ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) Q lamP
        (lowerContent C w lamP b) (insertWord W Q₁ s.word) Q₂) •
        boxSum C Q D w lamP a b ν W Q₁ Q₂ =
      cupWordClass C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))
          (insertWord W Q₁ s.word) Q₂ := by
  classical
  rw [boxSum, Finset.smul_sum, Finset.sum_eq_single s]
  · exact gapIdem_smul_cupWordClass (h.inner_word s).1
  · intro s' _ hne
    rw [← gapIdem_smul_cupWordClass (h.inner_word s').1, smul_smul, ← op_mul,
      gapIdem_mul_gapIdem_of_ne (h.inner_word s').1 (h.inner_word s).1 fun e => hne
        (word_injective (eq_of_insertWord_eq h.le_length h.le_length (by simp) e).2),
      op_zero, zero_smul]
  · exact fun hn => absurd (Finset.mem_univ s) hn

omit [Fintype I] in
/-- Diagrams of the upper box pass the lower cup to their shifted positions. -/
theorem windowDiagram_smul_boxSum
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair (midRow lamP b) a)
        (upperContent C w lamP a b))) :
    windowDiagram (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b) Q₁
        (fun s => idemWord Q (midRow lamP b) (insertWord W Q₁ s.word)) v •
        boxSum C Q D w lamP a b ν W Q₁ Q₂ =
      op (windowDiagram (ν := ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) Q lamP O
          (fun s : StendhalTriple (capPair (midRow lamP b) a) (upperContent C w lamP a b) =>
          gapIdem Q lamP (lowerContent C w lamP b) (insertWord W Q₁ s.word) Q₂) v) •
        boxSum C Q D w lamP a b ν W Q₁ Q₂ := by
  classical
  induction v using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, AlgHom.commutes]; exact
      (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))).central c _
  | grade1 y =>
    obtain ⟨s, hy | ⟨p, hp, hy⟩ | ⟨p, hp, hy⟩⟩ := windowDiagram_ι_cases (Q := Q) y
    · rw [hy, hy, idemWord_smul_boxSum h, op_gapIdem_smul_boxSum h]
    · rw [hy, hy, ← smul_smul, idemWord_smul_boxSum h,
        dotPos_smul_cupWordClass (h.inner_word s).1 (h.inner_word s).2, h.shift p hp, ←
            op_gapIdem_smul_boxSum h,
        smul_smul, ← op_mul, gapIdem_mul_dotPos]
    · have hi := h.inner_word (s.swapPos p)
      rw [hy, hy, ← smul_smul, idemWord_smul_boxSum h, crossPos_smul_cupWordClass (h.inner_word s).1
          (h.inner_word s).2
          (h.ne p hp), swapAt_insertWord_inside h.le_length (by simpa using hp), ← word_swapPos,
        ← op_gapIdem_smul_boxSum h, smul_smul, ← op_mul, h.shift p (by omega)]
      congr 2
      have := gapIdem_swapAt_mul_crossPos (Q := Q) (lam := lamP)
          (ν := ν + (upperContent C w lamP a b) + (lowerContent C w lamP b))
          (g := (lowerContent C w lamP b))
        (h.inner_word s).1 (h.ne p hp)
      rwa [swapAt_insertWord_inside h.le_length (by simpa using hp), ← word_swapPos,
        h.shift p (by omega)] at this
  | mul u v hu hv =>
    rw [map_mul, map_mul, ← smul_smul, hv, smul_comm, hu, smul_smul, ← op_mul]
  | add u v hu hv => rw [map_add, map_add, add_smul, hu, hv, op_add, add_smul]

omit h

variable {t : StendhalTriple ((lamP ∘ gapSkip (l := l + 2) b) ∘ gapSkip a) ν}
  (ht : IsStackGap C w lamP a b t.word Q₁ Q₂ O)

include ht

omit [Fintype I] in
/-- The middle arrangements of the upper box keep the class of the product. -/
theorem prodTmul_gapClass_gapIdem_smul
    (m : (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))).carrier) :
    (stackTmul C Q D w lamP a b ν) (gapClass C Q D w (midRow lamP b) a t Q₁)
        (gapIdem (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b)
        (upperContent C w lamP a b) t.word Q₁ • m) =
      (stackTmul C Q D w lamP a b ν) (gapClass C Q D w (midRow lamP b) a t Q₁) m :=
  by
  rw [← prodTmul_op_smul, gapIdem_smul_gapClass ht.le_length]

omit [Fintype I] ht in
/-- A class of the product lies at its arrangement. -/
theorem idem_smul_stackClass :
    TensorProductAlgebra.idem Q ((midRow lamP b) ∘ gapSkip a) t • stackClass C Q D w lamP a b ν t Q₁
        Q₂ =
      stackClass C Q D w lamP a b ν t Q₁ Q₂ := by
  rw [stackClass, smul_prodTmul, idem_smul_gapClass]

omit [Fintype I] in
/-- The middle arrangements below fix a class of the product. -/
theorem stackIdem_smul_stackClass :
    op (stackIdem (ν := ν) C Q w lamP a b t.word Q₁ Q₂) • stackClass C Q D w lamP a b ν t Q₁ Q₂ =
      stackClass C Q D w lamP a b ν t Q₁ Q₂ := by
  rw [stackClass, ← prodTmul_gapClass_gapIdem_smul ht, op_smul_prodTmul,
    stackIdem_smul_gapIdem_smul_boxSum ht]

omit [Fintype I] in
/-- A dot passes both cups. -/
theorem dotPos_smul_stackClass (p : ℕ) :
    dotPos (ν := ν) Q ((midRow lamP b) ∘ gapSkip a) p • stackClass C Q D w lamP a b ν t Q₁ Q₂ =
      op (dotPos (ν := ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) Q lamP
          (boxShiftPos Q₂ (Multiset.card (lowerContent C w lamP b))
          (boxShiftPos Q₁ (Multiset.card (upperContent C w lamP a b)) p))) •
        stackClass C Q D w lamP a b ν t Q₁ Q₂ := by
  rw [stackClass, smul_prodTmul, dotPos_smul_gapClass ht.le_length ht.redCount_take,
    prodTmul_op_smul, op_smul_prodTmul]
  refine congrArg _ ?_
  rw [boxSum, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ =>
    dotPos_smul_cupWordClass (ht.inner_word s).1 (ht.inner_word s).2 _

omit [Fintype I] in
/-- A crossing away from both gaps passes both cups. -/
theorem crossPos_smul_stackClass {p : ℕ} (hp : p + 1 ≠ Q₁)
    (hp' : boxShiftPos Q₁ (Multiset.card (upperContent C w lamP a b)) p + 1 ≠ Q₂) :
    crossPos (ν := ν) Q ((midRow lamP b) ∘ gapSkip a) p • stackClass C Q D w lamP a b ν t Q₁ Q₂ =
      op (crossPos (ν := ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) Q lamP
          (boxShiftPos Q₂ (Multiset.card (lowerContent C w lamP b))
          (boxShiftPos Q₁ (Multiset.card (upperContent C w lamP a b)) p))) •
        stackClass C Q D w lamP a b ν (t.swapPos p) Q₁ Q₂ := by
  rw [stackClass, stackClass, smul_prodTmul,
    crossPos_smul_gapClass ht.le_length ht.redCount_take hp, prodTmul_op_smul, op_smul_prodTmul]
  refine congrArg _ ?_
  rw [boxSum, boxSum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [crossPos_smul_cupWordClass (ht.inner_word s).1 (ht.inner_word s).2 hp', word_swapPos,
    swapAt_insertWord ht.le_length hp (N := Multiset.card (upperContent C w lamP a b)) (by simp)]

omit [Fintype I] in
/-- The lower cup moves past a strand. -/
theorem stackClass_move_inner {O' : ℕ}
    (ht' : IsStackGap C w lamP a b t.word Q₁ (Q₂ + 1) O') :
    stackClass C Q D w lamP a b ν t Q₁ (Q₂ + 1) =
      op (boxMove (ν := ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) Q lamP Q₂
          (Multiset.card (lowerContent C w lamP b))) •
        stackClass C Q D w lamP a b ν t Q₁ Q₂ := by
  rw [stackClass, stackClass, op_smul_prodTmul, boxSum, boxSum, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  exact cupWordClass_move (ht'.inner_word s).1 (ht.inner_word s).2 (ht'.inner_word s).2

omit [Fintype I] in
/-- The upper cup moves past a strand, below the lower one at the shifted position. -/
theorem stackClass_move_outer {O' : ℕ}
    (ht' : IsStackGap C w lamP a b t.word (Q₁ + 1) Q₂ O')
    (hne : ∀ i < Multiset.card (upperContent C w lamP a b) + 2, Q₁ + i + 1 ≠ Q₂) :
    stackClass C Q D w lamP a b ν t (Q₁ + 1) Q₂ =
      op (boxMove (ν := ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) Q lamP O
          (Multiset.card (upperContent C w lamP a b))) •
        stackClass C Q D w lamP a b ν t Q₁ Q₂ := by
  rw [stackClass, stackClass, gapClass_move ht'.le_length ht.redCount_take ht'.redCount_take,
    prodTmul_op_smul, op_smul_prodTmul]
  refine congrArg _ ?_
  rw [boxSum, boxSum, Finset.smul_sum, Finset.smul_sum, boxMove_eq_crossList, boxMove_eq_crossList]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [crossList_smul_cupWordClass _ (fun r hr => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      exact hne i (by simpa using hi)) (ht'.inner_word s).1 (ht'.inner_word s).2,
    foldr_swapAt_insertWord ht'.le_length (by simp), List.map_map]
  congr 3
  exact List.map_congr_left fun i hi => ht.shift i (by simpa using hi)

omit [Fintype I] in
/-- The degree of a class of the product. -/
theorem stackClass_mem_deg :
    stackClass C Q D w lamP a b ν t Q₁ Q₂ ∈
      (prodBimodule (cupBimodule C Q D w (midRow lamP b) a ν)
        (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b)))).deg
        (-(D * boxShift C w ((midRow lamP b) a.castSucc) : ℤ) +
          -(D * boxShift C w (lamP b.castSucc) : ℤ)) := by
  refine AddSubgroup.subset_closure ⟨_, _, _, gapClass_mem_deg ht.le_length ht.redCount_take,
    boxSum C Q D w lamP a b ν t.word Q₁ Q₂, sum_mem fun s _ => ?_, rfl, rfl⟩
  have hi := ht.inner_word s
  by_cases hu : ∃ u : StendhalTriple (midRow lamP b) (ν + (upperContent C w lamP a b)), u.word =
      insertWord t.word Q₁ s.word
  · obtain ⟨u, hu⟩ := hu
    rw [← hu, cupWordClass_word]
    exact gapClass_mem_deg (hu ▸ hi.1) (hu ▸ hi.2)
  · rw [cupWordClass_eq_zero (not_exists.1 hu)]
    exact zero_mem _

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The placements of the upper box in the middle arrangements keep the classes of the middle
ones. -/
theorem sum_idemWord_mul_gapIdem :
    gapIdem (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b) (upperContent C w lamP a b)
        t.word Q₁ *
        ∑ s : StendhalTriple (capPair (midRow lamP b) a) (upperContent C w lamP a b), idemWord Q
            (midRow lamP b) (insertWord t.word Q₁ s.word) =
      gapIdem Q (midRow lamP b) (upperContent C w lamP a b) t.word Q₁ := by
  classical
  rw [gapIdem_eq_sum]
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun L _ => ?_)
  obtain ⟨s, hs⟩ := exists_word_eq_boxWord (r := capPair (midRow lamP b) a) L
  rw [← hs]
  refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single s (fun s' _ hne => ?_)
    fun hn => absurd (Finset.mem_univ s) hn).trans idemWord_mul_self)
  exact idemWord_mul_idemWord_of_ne fun e =>
    hne (word_injective (eq_of_insertWord_eq ht.le_length ht.le_length (by simp) e).2).symm

omit [Fintype I] [DecidableEq I] in
/-- A maximum of the lower cup below a middle arrangement of the upper box. -/
theorem exists_capPlace_middle (L : Seq (upperContent C w lamP a b)) :
    ∃ y : CapPlace (l := l + 2) lamP b (ν + (upperContent C w lamP a b)), y.pos + b = Q₂ ∧
      y.triple.word = insertWord t.word Q₁ (boxWord (List.ofFn L.1)) := by
  obtain ⟨x, hx, hxP⟩ := exists_capPlace t (P := Q₁) (by simpa using ht.le_length) ht.redCount_take
  have huw : (insertTriple x (middleTriple (capPair (midRow lamP b) a) L)).word =
      insertWord t.word Q₁ (boxWord (List.ofFn L.1)) := by
    rw [word_insertTriple_eq, word_middle _ rfl rfl, hx, hxP]
    rfl
  have h := ht.inner (boxWord (List.ofFn L.1)) (by simp) (redCount_boxWord _)
  obtain ⟨y, hy, hyP⟩ := exists_capPlace (lamPlus := lamP) (j := b)
    (insertTriple x (middleTriple (capPair (midRow lamP b) a) L)) (P := Q₂)
    (by have h1 := h.1; rw [← huw] at h1; simpa using h1) (by rw [huw]; exact h.2)
  exact ⟨y, hyP, hy ▸ huw⟩

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- In one middle arrangement of the upper box the placements of the lower one are the diagram
inserted at its maximum. -/
theorem gapIdem_mul_lowerBox (L : Seq (upperContent C w lamP a b))
    {y : CapPlace (l := l + 2) lamP b (ν + (upperContent C w lamP a b))}
    (hyP : y.pos + b = Q₂)
    (hy : y.triple.word = insertWord t.word Q₁ (boxWord (List.ofFn L.1)))
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair (l := l + 2) lamP b)
        (lowerContent C w lamP b))) :
    gapIdem Q lamP (lowerContent C w lamP b) y.triple.word Q₂ *
        windowDiagram Q lamP Q₂ (lowerBox (ν := ν) C Q w lamP a b t.word Q₁ Q₂) v =
      gapIdem Q lamP (lowerContent C w lamP b) y.triple.word Q₂ * insertDiagram y v ∧
    ∃ F : TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)),
      gapIdem Q lamP (lowerContent C w lamP b) y.triple.word Q₂ * insertDiagram y v =
        stackIdem C Q w lamP a b t.word Q₁ Q₂ *
          windowDiagram Q lamP Q₂ (lowerBox (ν := ν) C Q w lamP a b t.word Q₁ Q₂) v * F := by
  classical
  set U : Seq (upperContent C w lamP a b) → List (Option I) := fun L' => insertWord t.word Q₁
      (boxWord (List.ofFn L'.1))
    with hU
  have hUP : ∀ L', Q₂ ≤ (U L').length := fun L' =>
    (ht.inner _ (by simp) (redCount_boxWord _)).1
  have hUinj : Function.Injective U := fun L' L'' e => Subtype.ext (List.ofFn_injective
    (boxWord_injective (eq_of_insertWord_eq ht.le_length ht.le_length (by simp) e).2))
  rw [show y.triple.word = U L from hy]
  set gI := gapIdem (ν := ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) Q lamP
      (lowerContent C w lamP b) (U L) Q₂ with hgI
  set F := ∑ s : StendhalTriple (capPair (l := l + 2) lamP b) (lowerContent C w lamP b),
    idemWord (ν := ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) Q lamP
        (insertWord (U L) Q₂ s.word) with hF
  obtain ⟨h1, h2, h3⟩ := mul_windowDiagram (Q := Q) (lam := lamP)
      (ν := ν + (upperContent C w lamP a b) + (lowerContent C w lamP b))
    (r := capPair (l := l + 2) lamP b) (g := (lowerContent C w lamP b)) hUP hUinj L v
  have hins : insertDiagram (Q := Q) y v = windowDiagram Q lamP Q₂
      (fun s => idemWord Q lamP (insertWord (U L) Q₂ s.word)) v := by
    rw [insertDiagram_eq_windowDiagram, hyP]
    refine congrArg (fun E => windowDiagram Q lamP Q₂ E v) (funext fun s => ?_)
    rw [← idemWord_word, word_insertTriple_eq, hyP, show y.triple.word = U L from hy]
  have hlow : lowerBox (ν := ν) C Q w lamP a b t.word Q₁ Q₂ =
      fun s => ∑ L', idemWord Q lamP (insertWord (U L') Q₂ s.word) :=
    funext fun s => finsum_eq_sum_of_fintype _
  have hgF : gI * F = gI := by
    rw [hgI, gapIdem_eq_sum]
    refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun L₂ _ => ?_)
    obtain ⟨s, hs⟩ := exists_word_eq_boxWord (r := capPair (l := l + 2) lamP b) L₂
    rw [← hs]
    refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single s (fun s' _ hne => ?_)
      fun hn => absurd (Finset.mem_univ s) hn).trans idemWord_mul_self)
    exact idemWord_mul_idemWord_of_ne fun e =>
      hne (word_injective (eq_of_insertWord_eq (hUP L) (hUP L) (by simp) e).2).symm
  have hπF : stackIdem (ν := ν) C Q w lamP a b t.word Q₁ Q₂ * F = gI := by
    rw [stackIdem, finsum_eq_sum_of_fintype]
    refine (Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single L (fun L' _ hne => ?_)
      fun hn => absurd (Finset.mem_univ L) hn).trans hgF)
    rw [gapIdem_eq_sum]
    refine (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun L₂ _ =>
      (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun s _ => ?_))
    exact idemWord_mul_idemWord_of_ne fun e =>
      hne (hUinj (eq_of_insertWord_eq (hUP L') (hUP L) (by simp) e).1)
  rw [hins, hlow]
  refine ⟨?_, F, ?_⟩
  · rw [← hgF, mul_assoc, h1, ← h2, ← mul_assoc]
  · rw [mul_assoc, h3, ← h2, ← mul_assoc, hπF]

variable (hcap₂ : HasCapModules C Q D w (l := l + 2) lamP b
  (ν + capContent C w (lamP ∘ gapSkip (l := l + 2) b) a))

include hcap₂

omit [Fintype I] in
/-- What kills the class of the lower cup in one middle arrangement is killed by the pair. -/
theorem gapIdem_mul_mem_stackKilled (L : Seq (upperContent C w lamP a b))
    {z : TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b))}
    (hz : op z • cupWordClass C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))
      (insertWord t.word Q₁ (boxWord (List.ofFn L.1))) Q₂ = 0) :
    gapIdem Q lamP (lowerContent C w lamP b) (insertWord t.word Q₁ (boxWord (List.ofFn L.1))) Q₂ * z
        ∈
      stackKilled C Q D w lamP a b t.word Q₁ Q₂ O := by
  classical
  obtain ⟨y, hyP, hy⟩ := exists_capPlace_middle ht L
  rw [← hy] at hz ⊢
  rw [cupWordClass_word, ← hyP, op_smul_gapClass_eq_zero_iff hcap₂] at hz
  set K := stackKilled (ν := ν) C Q D w lamP a b t.word Q₁ Q₂ O
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨v, hv, rfl⟩
    · rw [← gapIdem_eq_capIdem (C := C) (w := w) y, hyP, mul_sub, mul_one,
        gapIdem_mul_self (hy ▸ (ht.inner _ (by simp) (redCount_boxWord _)).1), sub_self]
      exact zero_mem _
    · obtain ⟨-, F, hF⟩ := gapIdem_mul_lowerBox (Q := Q) ht L hyP hy v
      show _ * insertDiagram y v ∈ K
      rw [hF]
      exact K.smul_mem (op F) (Submodule.subset_span (.inr (.inl ⟨v, hv, rfl⟩)))
  | zero => rw [mul_zero]; exact zero_mem _
  | add z z' _ _ hz hz' => rw [mul_add]; exact add_mem hz hz'
  | smul c z _ hz =>
    rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, ← MulOpposite.smul_eq_mul_unop]
    exact K.smul_mem c hz

omit [Fintype I] in
/-- What the lower box kills goes to zero below each middle class. -/
theorem op_windowDiagram_smul_cupWordClass (L : Seq (upperContent C w lamP a b))
    {v : FreeAlgebra k (StendhalAlgebra.Gen (capPair (l := l + 2) lamP b)
        (lowerContent C w lamP b))}
    (hv : v ∈ boxKills C Q D w (lamP b.castSucc) (lamP b.succ)) :
    op (windowDiagram Q lamP Q₂ (lowerBox (ν := ν) C Q w lamP a b t.word Q₁ Q₂) v) •
      cupWordClass C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))
        (insertWord t.word Q₁ (boxWord (List.ofFn L.1))) Q₂ = 0 := by
  obtain ⟨y, hyP, hy⟩ := exists_capPlace_middle ht L
  have hlen : Q₂ ≤ y.triple.word.length :=
    hy ▸ (ht.inner _ (by simp) (redCount_boxWord _)).1
  rw [← hy, ← gapIdem_smul_cupWordClass hlen, smul_smul, ← op_mul,
    (gapIdem_mul_lowerBox ht L hyP hy v).1, op_mul, ← smul_smul, gapIdem_smul_cupWordClass hlen,
    cupWordClass_word, ← hyP, op_smul_gapClass_eq_zero_iff hcap₂]
  exact Submodule.subset_span (.inr ⟨v, hv, rfl⟩)

omit [Fintype I] in
/-- The placements of the upper box take a class below to a multiple of the classes at the lower
gap. -/
theorem exists_sum_idemWord_smul_eq
    (m : (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))).carrier) :
    ∃ Z : TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)),
      (∑ s : StendhalTriple (capPair (midRow lamP b) a) (upperContent C w lamP a b),
          idemWord (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b)
              (insertWord t.word Q₁ s.word)) • m =
        op Z • boxSum C Q D w lamP a b ν t.word Q₁ Q₂ := by
  classical
  obtain ⟨x, hx, hxP⟩ := exists_capPlace t (P := Q₁) (by simpa using ht.le_length) ht.redCount_take
  have hw : ∀ s : StendhalTriple (capPair (midRow lamP b) a) (upperContent C w lamP a b),
      insertWord t.word Q₁ s.word = (insertTriple x s).word := fun s => by
    rw [word_insertTriple_eq, hx, hxP]
  choose z hz using fun s : StendhalTriple (capPair (midRow lamP b) a) (upperContent C w lamP a b)
      =>
    exists_idem_smul_eq hcap₂ (t := insertTriple x s) (P := Q₂)
      (hw s ▸ (ht.inner_word s).1) (hw s ▸ (ht.inner_word s).2) m
  refine ⟨∑ s, gapIdem Q lamP (lowerContent C w lamP b) (insertWord t.word Q₁ s.word) Q₂ * z s, ?_⟩
  rw [Finset.sum_smul, Finset.op_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [op_mul, ← smul_smul, op_gapIdem_smul_boxSum ht, hw s, idemWord_word, hz s, cupWordClass_word]

omit [Fintype I] in
/-- The middle classes read below: the part of the product at the lower gap. -/
theorem exists_lowerPart :
    ∃ φ : (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))).carrier →+
        TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) ⧸
          (stackKilled (ν := ν) C Q D w lamP a b t.word Q₁ Q₂ O).toAddSubgroup,
      (∀ r, φ (op r • boxSum C Q D w lamP a b ν t.word Q₁ Q₂) =
          QuotientAddGroup.mk (stackIdem C Q w lamP a b t.word Q₁ Q₂ * r)) ∧
        ∀ y m, φ ((gapIdem (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b)
            (upperContent C w lamP a b) t.word Q₁ * y) • m) = φ (y • m) := by
  classical
  obtain ⟨x, hx, hxP⟩ := exists_capPlace t (P := Q₁) (by simpa using ht.le_length) ht.redCount_take
  set K := stackKilled (ν := ν) C Q D w lamP a b t.word Q₁ Q₂ O
  set U : Seq (upperContent C w lamP a b) → List (Option I) := fun L => insertWord t.word Q₁
      (boxWord (List.ofFn L.1))
    with hU
  have hUg : ∀ L, Q₂ ≤ (U L).length ∧ redCount ((U L).take Q₂) = b := fun L =>
    ht.inner _ (by simp) (redCount_boxWord _)
  have hUw : ∀ L, ∃ u : StendhalTriple (midRow lamP b) (ν + (upperContent C w lamP a b)), u.word = U
      L := fun L =>
    ⟨insertTriple x (middleTriple (capPair (midRow lamP b) a) L), by
      rw [word_insertTriple_eq, word_middle _ rfl rfl, hx, hxP]; rfl⟩
  choose u hu using hUw
  set M₂ := (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))).carrier
  let Rel : M₂ → (Seq (upperContent C w lamP a b) → TensorProductAlgebra Q lamP
      (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b))) → Prop := fun m z =>
    ∀ L, idemWord (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b) (U L) • m =
      op (z L) • cupWordClass C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b)) (U L) Q₂
  have hRel : ∀ m, ∃ z, Rel m z := fun m => by
    choose z hz using fun L => exists_idem_smul_eq hcap₂ (t := u L) (P := Q₂)
      ((hu L).symm ▸ (hUg L).1) ((hu L).symm ▸ (hUg L).2) m
    exact ⟨z, fun L => by rw [← hu L, idemWord_word, cupWordClass_word]; exact hz L⟩
  let val : (Seq (upperContent C w lamP a b) → TensorProductAlgebra Q lamP
      (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b))) →
      TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) ⧸
          K.toAddSubgroup :=
    fun z => QuotientAddGroup.mk (∑ L, gapIdem Q lamP (lowerContent C w lamP b) (U L) Q₂ * z L)
  have huniq : ∀ m z z', Rel m z → Rel m z' → val z = val z' := fun m z z' hz hz' => by
    refine QuotientAddGroup.eq_iff_sub_mem.2 ((congrArg (· ∈ K) (Finset.sum_sub_distrib ..)).mp
      (K.sum_mem fun L _ => ?_))
    rw [← mul_sub]
    refine gapIdem_mul_mem_stackKilled ht hcap₂ L ?_
    show op (z L - z' L) • cupWordClass C Q D w (l := l + 2) lamP b
        (ν + (upperContent C w lamP a b)) (U L) Q₂ = 0
    rw [op_sub, sub_smul, ← hz L, ← hz' L, sub_self]
  choose zc hzc using hRel
  let φ : M₂ →+ TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) +
      (lowerContent C w lamP b)) ⧸ K.toAddSubgroup :=
    AddMonoidHom.mk' (fun m => val (zc m)) fun m m' => by
      rw [huniq _ (zc (m + m')) (zc m + zc m') (hzc _) fun L => by
        rw [smul_add, hzc m L, hzc m' L, ← add_smul]; rfl]
      show QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
      rw [← QuotientAddGroup.mk_add, ← Finset.sum_add_distrib]
      simp only [Pi.add_apply, mul_add]
  refine ⟨φ, fun r => ?_, fun y m => huniq _ _ _ (hzc _) fun L => ?_⟩
  · show val (zc _) = _
    rw [huniq _ _ (fun _ => r) (hzc _) fun L => by
      obtain ⟨s, hs⟩ := exists_word_eq_boxWord (r := capPair (midRow lamP b) a) L
      rw [smul_comm, hU]
      simp only [← hs]
      rw [idemWord_smul_boxSum ht s]]
    refine congrArg QuotientAddGroup.mk ?_
    rw [stackIdem, finsum_eq_sum_of_fintype]
    exact (Finset.sum_mul _ _ _).symm
  · rw [← hzc (y • m) L, smul_smul, smul_smul, ← mul_assoc]
    have he : idemWord (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b) (U L) * gapIdem Q
        (midRow lamP b) (upperContent C w lamP a b) t.word Q₁ =
        idemWord Q (midRow lamP b) (U L) := by
      rw [gapIdem_eq_sum]
      refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single L (fun L' _ hne => ?_)
        fun hn => absurd (Finset.mem_univ L) hn).trans idemWord_mul_self)
      exact idemWord_mul_idemWord_of_ne fun e => hne (Subtype.ext (List.ofFn_injective
        (boxWord_injective
          (eq_of_insertWord_eq ht.le_length ht.le_length (by simp) e).2))).symm
    rw [he]

variable (hcap₁ : HasCapModules C Q D w (lamP ∘ gapSkip (l := l + 2) b) a ν)

include hcap₁

omit [Fintype I] hcap₁ in
/-- The part read below the lower gap is killed by what the upper box kills. -/
theorem lowerPart_smul_eq_zero {x : CapPlace (midRow lamP b) a ν} (hx : x.triple = t)
    (hxP : x.pos + a = Q₁)
    (φ : (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))).carrier →+
      TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)) ⧸
        (stackKilled (ν := ν) C Q D w lamP a b t.word Q₁ Q₂ O).toAddSubgroup)
    (hφC : ∀ r, φ (op r • boxSum C Q D w lamP a b ν t.word Q₁ Q₂) =
      QuotientAddGroup.mk (stackIdem C Q w lamP a b t.word Q₁ Q₂ * r))
    (hφI : ∀ y m, φ ((gapIdem (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b)
        (upperContent C w lamP a b) t.word Q₁ * y) • m) = φ (y • m))
    {y : TensorProductAlgebra Q (midRow lamP b) (ν + (upperContent C w lamP a b))}
        (hy : y ∈ boxKilled C Q D w x)
    (m : (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b))).carrier) : φ
        (y • m) = 0 := by
  classical
  have hxI : capIdem C Q w x = gapIdem Q (midRow lamP b) (upperContent C w lamP a b) t.word Q₁ := by
      rw [← gapIdem_eq_capIdem, hx, hxP]
  have hins : ∀ v : FreeAlgebra k (StendhalAlgebra.Gen (capPair (midRow lamP b) a)
      (upperContent C w lamP a b)),
      insertDiagram (Q := Q) x v = windowDiagram Q (midRow lamP b) Q₁
      (fun s => idemWord Q (midRow lamP b) (insertWord t.word Q₁ s.word)) v := fun v => by
    rw [insertDiagram_eq_windowDiagram, hxP]
    refine congrArg (fun E => windowDiagram Q (midRow lamP b) Q₁ E v) (funext fun s => ?_)
    rw [← idemWord_word, word_insertTriple_eq, hx, hxP]
  suffices ∀ m, φ (y • m) = 0 from this m
  induction hy using Submodule.span_induction with
  | mem y hy =>
    intro m
    rcases hy with rfl | ⟨v, hv, rfl⟩
    · rw [← hφI, hxI, mul_sub, mul_one, gapIdem_mul_self ht.le_length, sub_self, zero_smul,
        map_zero]
    · set F := ∑ s : StendhalTriple (capPair (midRow lamP b) a) (upperContent C w lamP a b),
        idemWord (ν := ν + (upperContent C w lamP a b)) Q (midRow lamP b)
            (insertWord t.word Q₁ s.word) with hF
      have hcomm : F * insertDiagram x v = insertDiagram x v * F := by
        rw [hins]
        exact (mul_windowDiagram (Q := Q) (lam := (midRow lamP b))
            (ν := ν + (upperContent C w lamP a b)) (ι := Unit)
          (W := fun _ => t.word) (P := Q₁) (fun _ => ht.le_length)
          (fun _ _ _ => rfl) () v).2.1
      obtain ⟨Z', hZ'⟩ := exists_sum_idemWord_smul_eq ht hcap₂ m
      show φ (insertDiagram x v • m) = 0
      rw [← hφI, ← sum_idemWord_mul_gapIdem ht, mul_assoc, hcomm, ← smul_smul, ← smul_smul,
        hZ', ← one_smul (TensorProductAlgebra Q (midRow lamP b) (ν + (upperContent C w lamP a b)))
            (insertDiagram x v • _)]
      rw [← mul_one (gapIdem Q (midRow lamP b) (upperContent C w lamP a b) t.word Q₁), mul_one,
          smul_smul, hφI, one_smul, hins,
        smul_comm, windowDiagram_smul_boxSum ht, smul_smul, ← op_mul, hφC]
      refine (QuotientAddGroup.eq_zero_iff _).2 ?_
      rw [← mul_assoc]
      exact (stackKilled (ν := ν) C Q D w lamP a b t.word Q₁ Q₂ O).smul_mem (op Z')
          (Submodule.subset_span (.inr (.inr ⟨v, hv, rfl⟩)))
  | zero => intro m; rw [zero_smul, map_zero]
  | add y y' _ _ hy hy' => intro m; rw [add_smul, map_add, hy, hy', add_zero]
  | smul c y _ hy =>
    intro m
    rw [MulOpposite.smul_eq_mul_unop, ← smul_smul, hy]

omit [Fintype I] in
/-- What goes to zero below a class of the product is killed by the boxes. -/
theorem mem_stackKilled_of_op_smul_eq_zero {Z : TensorProductAlgebra Q lamP
    (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b))}
    (hZ : op Z • stackClass C Q D w lamP a b ν t Q₁ Q₂ = 0) :
    Z ∈ stackKilled C Q D w lamP a b t.word Q₁ Q₂ O := by
  obtain ⟨x, hx, hxP⟩ := exists_capPlace t (P := Q₁) (by simpa using ht.le_length) ht.redCount_take
  obtain ⟨φ, hφC, hφI⟩ := exists_lowerPart ht hcap₂
  obtain ⟨Ψ, hΨ⟩ := exists_lift_of_span (cupBimodule C Q D w (midRow lamP b) a ν)
    (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b)))
        (idem_smul_gapClass t Q₁)
    (fun e => exists_idem_smul_eq hcap₁ ht.le_length ht.redCount_take e) φ fun z hz =>
      lowerPart_smul_eq_zero ht hcap₂ hx hxP φ hφC hφI
        ((op_smul_gapClass_eq_zero_iff hcap₁ x z).1 (by rw [hx, hxP]; exact hz))
  have h0 := congrArg Ψ hZ
  rw [stackClass, op_smul_prodTmul, hΨ, map_zero, hφC, QuotientAddGroup.eq_zero_iff] at h0
  have h2 := (stackKilled (ν := ν) C Q D w lamP a b t.word Q₁ Q₂ O).smul_mem (op Z)
    (Submodule.subset_span (Set.mem_insert _ _))
  have h3 := add_mem h0 h2
  change stackIdem C Q w lamP a b t.word Q₁ Q₂ * Z +
    (1 - stackIdem C Q w lamP a b t.word Q₁ Q₂) * Z ∈ _ at h3
  rwa [← add_mul, add_sub_cancel, one_mul] at h3

omit [Fintype I] in
/-- **Exactly what one of the two boxes kills goes to zero** below a class of the product. -/
theorem op_smul_stackClass_eq_zero_iff (Z : TensorProductAlgebra Q lamP
    (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b))) :
    op Z • stackClass C Q D w lamP a b ν t Q₁ Q₂ = 0 ↔
      Z ∈ stackKilled C Q D w lamP a b t.word Q₁ Q₂ O := by
  classical
  obtain ⟨x, hx, hxP⟩ := exists_capPlace t (P := Q₁) (by simpa using ht.le_length) ht.redCount_take
  have hxI : capIdem C Q w x = gapIdem Q (midRow lamP b) (upperContent C w lamP a b) t.word Q₁ := by
      rw [← gapIdem_eq_capIdem, hx, hxP]
  have hins : ∀ v : FreeAlgebra k (StendhalAlgebra.Gen (capPair (midRow lamP b) a)
      (upperContent C w lamP a b)),
      insertDiagram (Q := Q) x v = windowDiagram Q (midRow lamP b) Q₁
      (fun s => idemWord Q (midRow lamP b) (insertWord t.word Q₁ s.word)) v := fun v => by
    rw [insertDiagram_eq_windowDiagram, hxP]
    refine congrArg (fun E => windowDiagram Q (midRow lamP b) Q₁ E v) (funext fun s => ?_)
    rw [← idemWord_word, word_insertTriple_eq, hx, hxP]
  have hzero : ∀ y ∈ boxKilled C Q D w x, op y • gapClass C Q D w (midRow lamP b) a t Q₁ = 0 := by
    intro y hy
    rw [← hx, ← hxP]
    exact (op_smul_gapClass_eq_zero_iff hcap₁ x y).2 hy
  refine ⟨mem_stackKilled_of_op_smul_eq_zero ht hcap₂ hcap₁, ?_⟩
  intro hZ
  induction hZ using Submodule.span_induction with
  | mem Z hZ =>
    rcases hZ with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [op_sub, sub_smul, op_one, one_smul, stackIdem_smul_stackClass ht, sub_self]
    · rw [op_mul, ← smul_smul, stackIdem_smul_stackClass ht, stackClass,
        ← prodTmul_gapClass_gapIdem_smul ht, op_smul_prodTmul, gapIdem_smul_boxSum ht,
        finsum_eq_sum_of_fintype, Finset.smul_sum]
      refine (congrArg _ (Finset.sum_eq_zero fun L _ => ?_)).trans (map_zero _)
      exact op_windowDiagram_smul_cupWordClass ht hcap₂ L hv
    · rw [op_mul, ← smul_smul, stackIdem_smul_stackClass ht, stackClass, op_smul_prodTmul,
        ← windowDiagram_smul_boxSum ht, ← hins, ← prodTmul_op_smul,
        hzero _ (Submodule.subset_span (.inr ⟨v, hv, rfl⟩))]
      exact DFunLike.congr_fun (map_zero _) _
  | zero => rw [op_zero, zero_smul]
  | add Z Z' _ _ hZ hZ' => rw [op_add, add_smul, hZ, hZ', add_zero]
  | smul c Z _ hZ =>
    rw [MulOpposite.smul_eq_mul_unop, op_mul, op_unop, ← smul_smul, hZ, smul_zero]

omit [Fintype I] in
/-- **The classes span** the part of the product at their arrangement. -/
theorem exists_idem_smul_eq_stackClass
    (e : (prodBimodule (cupBimodule C Q D w (midRow lamP b) a ν)
      (cupBimodule C Q D w (l := l + 2) lamP b (ν + (upperContent C w lamP a b)))).carrier) :
    ∃ Z : TensorProductAlgebra Q lamP (ν + (upperContent C w lamP a b) + (lowerContent C w lamP b)),
      TensorProductAlgebra.idem Q ((midRow lamP b) ∘ gapSkip a) t • e =
        op Z • stackClass C Q D w lamP a b ν t Q₁ Q₂ := by
  refine exists_smul_eq_of_tmul _ _ (fun g m => ?_) e
  obtain ⟨z, hz⟩ := exists_idem_smul_eq hcap₁ ht.le_length ht.redCount_take g
  obtain ⟨Z, hZ⟩ := exists_sum_idemWord_smul_eq ht hcap₂ (z • m)
  refine ⟨Z, ?_⟩
  rw [smul_prodTmul, hz, prodTmul_op_smul, ← prodTmul_gapClass_gapIdem_smul ht,
    ← sum_idemWord_mul_gapIdem ht, ← smul_smul, hZ, prodTmul_gapClass_gapIdem_smul ht,
    stackClass, op_smul_prodTmul]

end FloerLinks.Webster

end
