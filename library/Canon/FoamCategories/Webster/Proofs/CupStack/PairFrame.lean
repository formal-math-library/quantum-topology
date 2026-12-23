/-
Bimodules presented by two distant boxes.
-/
import Canon.FoamCategories.Webster.Proofs.CapPositions
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso
import Canon.Other.Proofs.DiagramAlgebra.KLR.Concat

/-!
# Bimodules presented by two distant boxes

Over each arrangement at the top put two boxes at gaps of its word, the left one before the right
one. A bimodule has such a presentation if it is spanned on the right by their classes, dots and
crossings away from the gaps pass both boxes at their positions, each box moves past a black
strand by the crossings of its positions, and exactly what one of the boxes kills goes to zero.
Two bimodules with such presentations in one degree are isomorphic.

## Main definitions

* `FloerLinks.Webster.insertWord`, `FloerLinks.Webster.pairWord`: words with one and two
  boxes.
* `FloerLinks.Webster.gapIdem`, `FloerLinks.Webster.pairIdem`: their middle arrangements.
* `FloerLinks.Webster.windowDiagram`: diagrams of a box placed at a position.
* `FloerLinks.Webster.pairKilled`: what two boxes kill.
* `FloerLinks.Webster.IsPairFrame`: the presentation.

## Main results

* `FloerLinks.Webster.nonempty_iso_of_isPairFrame`: two presentations give an isomorphism.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite CategoryTheory
open KLR.StendhalTriple
open KLRAlgebra (Seq lo hi)
open Canon.Stendhal (redCount redCount_append)

variable {I : Type u}

section Lists

variable {W X Y : List (Option I)} {P R p : ℕ}

/-- A word with another inserted at a position. -/
def insertWord (W : List (Option I)) (P : ℕ) (X : List (Option I)) : List (Option I) :=
  W.take P ++ X ++ W.drop P

/-- A word with two boxes inserted at two positions, the one at the first on the left. -/
def pairWord (W : List (Option I)) (P R : ℕ) (X Y : List (Option I)) : List (Option I) :=
  insertWord (insertWord W R Y) P X

@[simp]
theorem length_insertWord : (insertWord W P X).length = W.length + X.length := by
  have := congrArg List.length (List.take_append_drop P W)
  simp only [insertWord, List.length_append] at this ⊢
  omega

/-- Inserting between two parts of a word. -/
theorem insertWord_append {A B : List (Option I)} (hA : A.length = P) :
    insertWord (A ++ B) P X = A ++ X ++ B := by
  rw [insertWord, List.take_left' hA, List.drop_left' hA]

/-- The box on the left may be inserted first. -/
theorem pairWord_eq (hPR : P ≤ R) (hR : R ≤ W.length) :
    pairWord W P R X Y = insertWord (insertWord W P X) (R + X.length) Y := by
  obtain ⟨A, B, C', hA, hB, rfl⟩ :
      ∃ A B C', A.length = P ∧ B.length = R - P ∧ W = A ++ B ++ C' := by
    refine ⟨W.take P, (W.drop P).take (R - P), W.drop R, by simp; omega, by simp; omega, ?_⟩
    rw [← List.take_add, Nat.add_sub_cancel' hPR, List.take_append_drop]
  have hAB : (A ++ B).length = R := by simp; omega
  rw [pairWord, insertWord_append hAB, List.append_assoc A B C', insertWord_append hA,
    show A ++ B ++ Y ++ C' = A ++ (B ++ Y ++ C') by simp only [List.append_assoc],
    insertWord_append hA, show A ++ X ++ (B ++ C') = (A ++ X ++ B) ++ C' by
      simp only [List.append_assoc],
    insertWord_append (by simp; omega)]
  simp only [List.append_assoc]

/-- An exchange away from the gap is made below the inserted word at the shifted position. -/
theorem swapAt_insertWord (hP : P ≤ W.length) (hp : p + 1 ≠ P) {N : ℕ} (hX : X.length = N + 2) :
    Canon.KLR.swapAt (insertWord W P X) (boxShiftPos P N p) =
      insertWord (Canon.KLR.swapAt W p) P X := by
  have hA : (W.take P).length = P := by rw [List.length_take, min_eq_left hP]
  rcases lt_or_ge p P with h | h
  · have h' : p + 1 < (W.take P).length := by omega
    rw [boxShiftPos, if_pos h]
    conv_rhs => rw [← List.take_append_drop P W, Canon.KLR.swapAt_append_left _ _ h']
    simp only [insertWord, List.append_assoc]
    rw [Canon.KLR.swapAt_append_left _ _ h',
      List.take_left' (by rw [(Canon.KLR.swapAt_perm _ _).length_eq, hA]),
      List.drop_left' (by rw [(Canon.KLR.swapAt_perm _ _).length_eq, hA])]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    conv_rhs => rw [← List.take_append_drop P W,
      show P + d = (W.take P).length + d by omega, Canon.KLR.swapAt_append_right]
    simp only [insertWord]
    rw [boxShiftPos, if_neg (by omega), show P + d + (N + 2) = (W.take P ++ X).length + d by
      simp only [List.length_append, hA, hX]; omega, Canon.KLR.swapAt_append_right,
      List.take_left' hA, List.drop_left' hA]

/-- An exchange inside the inserted word. -/
theorem swapAt_insertWord_inside (hP : P ≤ W.length) (hp : p + 1 < X.length) :
    Canon.KLR.swapAt (insertWord W P X) (P + p) = insertWord W P (Canon.KLR.swapAt X p) := by
  have hA : (W.take P).length = P := by rw [List.length_take, min_eq_left hP]
  simp only [insertWord, List.append_assoc]
  conv_lhs => rw [show P + p = (W.take P).length + p by omega, Canon.KLR.swapAt_append_right,
    Canon.KLR.swapAt_append_left _ _ hp]

/-- The red strands on the left of the inserted word. -/
theorem redCount_take_insertWord_left (hR : R ≤ P) (hP : P ≤ W.length) :
    redCount ((insertWord W P X).take R) = redCount (W.take R) := by
  rw [insertWord, List.append_assoc,
    List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
    min_eq_left hR]

/-- The red strands on the right of the inserted word. -/
theorem redCount_take_insertWord_right (hR : P ≤ R) (hP : P ≤ W.length) :
    redCount ((insertWord W P X).take (R + X.length)) = redCount (W.take R) + redCount X := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hR
  have hl : (W.take P ++ X).length = P + X.length := by
    rw [List.length_append, List.length_take, min_eq_left hP]
  rw [insertWord, List.take_append, List.take_of_length_le (by omega), hl,
    show P + d + X.length - (P + X.length) = d by omega, List.take_add, redCount_append,
    redCount_append, redCount_append]
  omega

/-- The red strands grow along a word. -/
theorem redCount_take_mono (h : P ≤ R) : redCount (W.take P) ≤ redCount (W.take R) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, redCount_append]
  omega

/-- For each count of red strands a word has a gap that is not next to a given pair, unless that
pair cannot cross. -/
theorem exists_gap_ne {c : ℕ} (hc : c ≤ redCount W) (p : ℕ) :
    (W[p]? = some none ∧ W[p + 1]? = some none) ∨ W.length ≤ p + 1 ∨
      ∃ P ≤ W.length, redCount (W.take P) = c ∧ p + 1 ≠ P := by
  have hle := Stendhal.gapPos_le c W
  have hcount := Stendhal.redCount_take_gapPos c W hc
  by_cases hne : p + 1 = Stendhal.gapPos c W
  · rcases Stendhal.gapPos_cases c W with h | h
    · exact .inr (.inl (by omega))
    rw [← hne] at h hle hcount
    obtain ⟨o, ho⟩ : ∃ o, W[p]? = some o := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    cases o with
    | none => exact .inl ⟨ho, h⟩
    | some i =>
      refine .inr (.inr ⟨p, by omega, ?_, by omega⟩)
      rw [List.take_add_one, redCount_append, ho] at hcount
      simpa using hcount
  · exact .inr (.inr ⟨_, hle, hcount, hne⟩)

end Lists

variable {k : Type v} [Field k] {n : ℕ}

section Elements

variable (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin n → I → ℕ) {ν : Multiset I}

/-- The middle arrangements of a box with content `g` at a position of a word. -/
def gapIdem (g : Multiset I) (W : List (Option I)) (P : ℕ) : TensorProductAlgebra Q lam ν :=
  ∑ᶠ L : Seq g, idemWord Q lam (insertWord W P (boxWord (List.ofFn L.1)))

/-- The middle arrangements of two boxes at two positions of a word. -/
def pairIdem (g g' : Multiset I) (W : List (Option I)) (P R : ℕ) : TensorProductAlgebra Q lam ν :=
  ∑ᶠ L : Seq g, ∑ᶠ L' : Seq g',
    idemWord Q lam (pairWord W P R (boxWord (List.ofFn L.1)) (boxWord (List.ofFn L'.1)))

/-- Combinations of diagrams of a box placed at the position `O`, the arrangements of the box
standing for the elements `E`. -/
def windowDiagram {r : Fin 2 → I → ℕ} {g : Multiset I} (O : ℕ)
    (E : StendhalTriple r g → TensorProductAlgebra Q lam ν) :
    FreeAlgebra k (StendhalAlgebra.Gen r g) →ₐ[k] TensorProductAlgebra Q lam ν :=
  FreeAlgebra.lift k <| Sum.elim E <|
    Sum.elim (fun y => dotPos Q lam (O + blackPos y.2.kappa y.1) * E y.2) <|
    Sum.elim (fun y => crossPos Q lam (O + blackPos y.1.2.kappa (lo y.1.1)) * E y.1.2) <|
    Sum.elim (fun y => crossPos Q lam (O + redPos y.1.2.1.kappa y.1.1) * E y.1.2.1)
      fun y => crossPos Q lam (O + redPos y.1.2.1.kappa y.1.1) * E y.1.2.2

end Elements

variable [Fintype I] [DecidableEq I] (C : CartanDatum I)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)

/-- The combinations of diagrams of a box that its module kills. -/
def boxKills (μ μ' : I → ℕ) :
    Set (FreeAlgebra k (StendhalAlgebra.Gen ![μ, μ'] (content C w μ))) :=
  {v | TensorProductAlgebra.flip Q ![μ, μ']
      (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) ∈
    Submodule.span (Block C Q w μ μ') (killed C Q D w μ μ' : Set (Block C Q w μ μ'))}

/-- What two boxes at two gaps of a word kill below them: the complement of their middle
arrangements and what is killed in each. -/
def pairKilled (lam : Fin n → I → ℕ) (N : Multiset I) (μ μ' η η' : I → ℕ) (W : List (Option I))
    (P R : ℕ) :
    Submodule (TensorProductAlgebra Q lam N)ᵐᵒᵖ (TensorProductAlgebra Q lam N) :=
  Submodule.span _ (insert (1 - pairIdem Q lam (content C w μ) (content C w η) W P R)
    (((fun v => pairIdem Q lam (content C w μ) (content C w η) W P R *
        windowDiagram Q lam P (fun s : StendhalTriple ![μ, μ'] (content C w μ) =>
          ∑ᶠ L : Seq (content C w η),
            idemWord Q lam (pairWord W P R s.word (boxWord (List.ofFn L.1)))) v) ''
        boxKills C Q D w μ μ') ∪
      ((fun v => pairIdem Q lam (content C w μ) (content C w η) W P R *
        windowDiagram Q lam (R + (Multiset.card (content C w μ) + 2))
          (fun s : StendhalTriple ![η, η'] (content C w η) => ∑ᶠ L : Seq (content C w μ),
            idemWord Q lam (pairWord W P R (boxWord (List.ofFn L.1)) s.word)) v) ''
        boxKills C Q D w η η')))

/-- Two gaps of an arrangement with `i` and `j` red strands on their left, in this order. -/
def IsPairGap {l : ℕ} {lamT : Fin l → I → ℕ} {ν : Multiset I} (i j : ℕ)
    (t : StendhalTriple lamT ν) (P R : ℕ) : Prop :=
  P ≤ R ∧ R ≤ t.word.length ∧ redCount (t.word.take P) = i ∧ redCount (t.word.take R) = j

variable {C Q D w}

variable {l : ℕ} {lamT : Fin l → I → ℕ} {ν : Multiset I} {lam : Fin n → I → ℕ} {N : Multiset I}

variable (w) in
/-- The classes `δ` of two boxes at the gaps `i`, `j` present a bimodule in degree `d`. -/
structure IsPairFrame (μ μ' η η' : I → ℕ) (i j : ℕ) (d : ℤ)
    (G : RightGradedModuleCat.GradedBimodule (grading C Q D lamT ν) (grading C Q D lam N) ℤ)
    (δ : StendhalTriple lamT ν → ℕ → ℕ → G.carrier) : Prop where
  /-- A class lies at its arrangement. -/
  idem_smul : ∀ t P R, TensorProductAlgebra.idem Q lamT t • δ t P R = δ t P R
  /-- The middle arrangements below fix a class. -/
  pairIdem_smul : ∀ t P R, IsPairGap i j t P R →
    op (pairIdem (ν := N) Q lam (content C w μ) (content C w η) t.word P R) • δ t P R = δ t P R
  /-- Dots pass the boxes. -/
  dot_smul : ∀ t P R p, IsPairGap i j t P R → dotPos (ν := ν) Q lamT p • δ t P R =
    op (dotPos (ν := N) Q lam (boxShiftPos P (Multiset.card (content C w μ))
      (boxShiftPos R (Multiset.card (content C w η)) p))) • δ t P R
  /-- Crossings away from the gaps pass the boxes. -/
  cross_smul : ∀ t P R p, IsPairGap i j t P R → p + 1 ≠ P → p + 1 ≠ R →
    crossPos (ν := ν) Q lamT p • δ t P R =
      op (crossPos (ν := N) Q lam (boxShiftPos P (Multiset.card (content C w μ))
        (boxShiftPos R (Multiset.card (content C w η)) p))) • δ (t.swapPos p) P R
  /-- The left box moves past a strand. -/
  move_left : ∀ t P R, IsPairGap i j t P R → IsPairGap i j t (P + 1) R →
    δ t (P + 1) R = op (boxMove (ν := N) Q lam P (Multiset.card (content C w μ))) • δ t P R
  /-- The right box moves past a strand. -/
  move_right : ∀ t P R, IsPairGap i j t P R → IsPairGap i j t P (R + 1) →
    δ t P (R + 1) = op (boxMove (ν := N) Q lam (R + (Multiset.card (content C w μ) + 2))
      (Multiset.card (content C w η))) • δ t P R
  /-- Exactly what the boxes kill goes to zero. -/
  smul_eq_zero_iff : ∀ t P R, IsPairGap i j t P R → ∀ Z : TensorProductAlgebra Q lam N,
    op Z • δ t P R = 0 ↔
    Z ∈ pairKilled C Q D w lam N μ μ' η η' t.word P R
  /-- The classes span. -/
  exists_smul : ∀ t P R, IsPairGap i j t P R → ∀ x : G.carrier,
    ∃ Z : TensorProductAlgebra Q lam N,
      TensorProductAlgebra.idem Q lamT t • x = op Z • δ t P R
  /-- The degree of a class. -/
  mem_deg : ∀ t P R, IsPairGap i j t P R → δ t P R ∈ G.deg d

namespace IsPairFrame

variable {μ μ' η η' : I → ℕ} {i j : ℕ} {d : ℤ}
  {G G' : RightGradedModuleCat.GradedBimodule (grading C Q D lamT ν) (grading C Q D lam N) ℤ}
  {δ : StendhalTriple lamT ν → ℕ → ℕ → G.carrier}
  {δ' : StendhalTriple lamT ν → ℕ → ℕ → G'.carrier}

variable (δ δ' i j) in
/-- The pairs of elements that the classes of two presentations give. -/
def pairs : AddSubgroup (G.carrier × G'.carrier) :=
  AddSubgroup.closure {x | ∃ t P R, ∃ Z : TensorProductAlgebra Q lam N,
    IsPairGap i j t P R ∧ x = (op Z • δ t P R, op Z • δ' t P R)}

omit [Fintype I] [DecidableEq I] in
/-- The classes at any gaps reach those at the leftmost ones. -/
theorem exists_eq_op_smul (h : IsPairFrame w μ μ' η η' i j d G δ)
    (h' : IsPairFrame w μ μ' η η' i j d G' δ') {t : StendhalTriple lamT ν} {P₀ R₀ : ℕ}
    (h₀ : IsPairGap i j t P₀ R₀) :
    ∀ P R, IsPairGap i j t P R → P₀ ≤ P → R₀ ≤ R →
      ∃ Z : TensorProductAlgebra Q lam N,
        δ t P R = op Z • δ t P₀ R₀ ∧ δ' t P R = op Z • δ' t P₀ R₀ := by
  obtain ⟨hPR₀, hR₀, hi₀, hj₀⟩ := h₀
  have hright : ∀ a, ∀ R, IsPairGap i j t P₀ R → R₀ + a = R →
      ∃ Z : TensorProductAlgebra Q lam N,
        δ t P₀ R = op Z • δ t P₀ R₀ ∧ δ' t P₀ R = op Z • δ' t P₀ R₀ := by
    intro a
    induction a with
    | zero =>
      rintro R - rfl
      exact ⟨1, by rw [op_one, one_smul, add_zero], by rw [op_one, one_smul, add_zero]⟩
    | succ a ih =>
      intro R hR hRa
      subst hRa
      obtain ⟨-, hlen, -, hj⟩ := hR
      have hmid : IsPairGap i j t P₀ (R₀ + a) := by
        refine ⟨by omega, by omega, hi₀, le_antisymm ?_ ?_⟩
        · exact hj ▸ redCount_take_mono (by omega)
        · exact hj₀ ▸ redCount_take_mono (by omega)
      obtain ⟨Z, hZ, hZ'⟩ := ih (R₀ + a) hmid rfl
      have hto : IsPairGap i j t P₀ (R₀ + a + 1) := ⟨by omega, by omega, hi₀, hj⟩
      refine ⟨Z * boxMove Q lam (R₀ + a + (Multiset.card (content C w μ) + 2))
        (Multiset.card (content C w η)), ?_, ?_⟩
      · rw [← add_assoc, h.move_right t _ _ hmid hto, hZ, smul_smul, ← op_mul]
      · rw [← add_assoc, h'.move_right t _ _ hmid hto, hZ', smul_smul, ← op_mul]
  intro P R hg hP hR
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hP
  clear hP
  induction a with
  | zero => exact hright _ R hg (Nat.add_sub_of_le hR)
  | succ a ih =>
    obtain ⟨hle, hlen, hi, hj⟩ := hg
    have hmid : IsPairGap i j t (P₀ + a) R := by
      refine ⟨by omega, hlen, le_antisymm ?_ ?_, hj⟩
      · exact hi ▸ redCount_take_mono (by omega)
      · exact hi₀ ▸ redCount_take_mono (by omega)
    obtain ⟨Z, hZ, hZ'⟩ := ih hmid
    have hto : IsPairGap i j t (P₀ + a + 1) R := ⟨hle, hlen, hi, hj⟩
    refine ⟨Z * boxMove Q lam (P₀ + a) (Multiset.card (content C w μ)), ?_, ?_⟩
    · rw [← add_assoc, h.move_left t _ _ hmid hto, hZ, smul_smul, ← op_mul]
    · rw [← add_assoc, h'.move_left t _ _ hmid hto, hZ', smul_smul, ← op_mul]

omit [Fintype I] [DecidableEq I] in
/-- The leftmost gaps of an arrangement. -/
theorem exists_first_gap (hij : i ≤ j) (hj : j ≤ l) (t : StendhalTriple lamT ν) :
    ∃ P₀ R₀, IsPairGap i j t P₀ R₀ ∧ ∀ P R, IsPairGap i j t P R → P₀ ≤ P ∧ R₀ ≤ R := by
  classical
  have hex : ∀ c ≤ l, ∃ P, P ≤ t.word.length ∧ redCount (t.word.take P) = c := fun c hc =>
    ⟨_, FloerLinks.Webster.Stendhal.gapPos_le c t.word, FloerLinks.Webster.Stendhal.redCount_take_gapPos c t.word (by
      have := redCount_take_word t (Multiset.card ν + l)
      rw [List.take_of_length_le (by simp), Finset.filter_true_of_mem
        (fun m _ => redPos_lt t.kappa m), Finset.card_univ, Fintype.card_fin] at this
      omega)⟩
  have h1 := hex i (by omega)
  have h2 := hex j hj
  refine ⟨Nat.find h1, Nat.find h2, ⟨?_, (Nat.find_spec h2).1, (Nat.find_spec h1).2,
    (Nat.find_spec h2).2⟩, fun P R hg => ⟨Nat.find_le ⟨hg.1.trans hg.2.1, hg.2.2.1⟩,
    Nat.find_le ⟨hg.2.1, hg.2.2.2⟩⟩⟩
  by_contra hlt
  have h3 := redCount_take_mono (W := t.word) (not_le.1 hlt).le
  rw [(Nat.find_spec h1).2, (Nat.find_spec h2).2] at h3
  exact hlt (le_of_eq (by congr 1; funext P; rw [show j = i by omega]))

omit [Fintype I] [DecidableEq I] in
/-- A pair with first entry zero has second entry zero. -/
theorem snd_eq_zero_of_mem_pairs (h : IsPairFrame w μ μ' η η' i j d G δ)
    (h' : IsPairFrame w μ μ' η η' i j d G' δ') (hij : i ≤ j) (hj : j ≤ l)
    {y : G'.carrier} (hy : ((0 : G.carrier), y) ∈ pairs i j δ δ') : y = 0 := by
  classical
  choose P₀ R₀ hg₀ hmin using fun t : StendhalTriple lamT ν => exists_first_gap hij hj t
  have key : ∀ x ∈ pairs i j δ δ', ∃ Z : StendhalTriple lamT ν → TensorProductAlgebra Q lam N,
      x.1 = ∑ t, op (Z t) • δ t (P₀ t) (R₀ t) ∧ x.2 = ∑ t, op (Z t) • δ' t (P₀ t) (R₀ t) := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t, P, R, Z, hg, rfl⟩ := hx
      obtain ⟨M, h1, h2⟩ := exists_eq_op_smul h h' (hg₀ t) P R hg (hmin t P R hg).1
        (hmin t P R hg).2
      refine ⟨fun s => if s = t then M * Z else 0, ?_, ?_⟩
      · rw [Finset.sum_eq_single t (fun s _ hs => by simp only [if_neg hs, op_zero, zero_smul])
          (fun hn => absurd (Finset.mem_univ t) hn)]
        simp only [↓reduceIte, h1, smul_smul, ← op_mul]
      · rw [Finset.sum_eq_single t (fun s _ hs => by simp only [if_neg hs, op_zero, zero_smul])
          (fun hn => absurd (Finset.mem_univ t) hn)]
        simp only [↓reduceIte, h2, smul_smul, ← op_mul]
    | zero => exact ⟨0, by simp, by simp⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨⟨Z, hZ, hW⟩, Z', hZ', hW'⟩ := And.intro hx hx'
      exact ⟨Z + Z', by simp [hZ, hZ', add_smul, Finset.sum_add_distrib],
        by simp [hW, hW', add_smul, Finset.sum_add_distrib]⟩
    | neg x _ hx =>
      obtain ⟨Z, hZ, hW⟩ := hx
      exact ⟨-Z, by simp [hZ], by simp [hW]⟩
  obtain ⟨Z, hZ, hW⟩ := key _ hy
  rw [show y = ((0 : G.carrier), y).2 from rfl, hW]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [h'.smul_eq_zero_iff t _ _ (hg₀ t), ← h.smul_eq_zero_iff t _ _ (hg₀ t)]
  have hone := congrArg (TensorProductAlgebra.idem Q lamT t • ·) hZ
  simp only [smul_zero, Finset.smul_sum] at hone
  rw [Finset.sum_eq_single t (fun s _ hs => by
      rw [smul_comm, ← h.idem_smul s, smul_smul,
        TensorProductAlgebra.idem_mul_idem_of_ne Q lamT (Ne.symm hs), zero_smul, smul_zero])
    (fun hn => absurd (Finset.mem_univ t) hn), smul_comm, h.idem_smul] at hone
  exact hone.symm

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A generator is an idempotent, a dot in a position or a crossing in a position. -/
theorem mk_ι_cases (g : StendhalAlgebra.Gen lamT ν) :
    ∃ t : StendhalTriple lamT ν,
      TensorProductAlgebra.mk Q lamT (StendhalAlgebra.mk Q lamT (FreeAlgebra.ι k g)) =
          TensorProductAlgebra.idem Q lamT t ∨
        (∃ p, TensorProductAlgebra.mk Q lamT (StendhalAlgebra.mk Q lamT (FreeAlgebra.ι k g)) =
          dotPos Q lamT p * TensorProductAlgebra.idem Q lamT t) ∨
        ∃ p, TensorProductAlgebra.mk Q lamT (StendhalAlgebra.mk Q lamT (FreeAlgebra.ι k g)) =
          crossPos Q lamT p * TensorProductAlgebra.idem Q lamT t := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact ⟨s, .inl rfl⟩
  · refine ⟨s, .inr (.inl ⟨blackPos s.kappa a, ?_⟩)⟩
    rw [dotPos_mul_idem, StendhalAlgebra.xAt_blackPos Q s rfl]
    rfl
  · refine ⟨s, .inr (.inr ⟨blackPos s.kappa (lo a), ?_⟩)⟩
    rw [crossPos_mul_idem, StendhalAlgebra.tauAt_cross Q h rfl]
    rfl
  · refine ⟨s, .inr (.inr ⟨redPos s.kappa m, ?_⟩)⟩
    rw [crossPos_mul_idem, StendhalAlgebra.tauAt_up Q h rfl]
    rfl
  · refine ⟨t, .inr (.inr ⟨redPos s.kappa m, ?_⟩)⟩
    rw [crossPos_mul_idem, StendhalAlgebra.tauAt_down Q h rfl]
    rfl

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The pairs exchange their entries with the two presentations. -/
theorem swap_mem_pairs {x : G.carrier} {y : G'.carrier} (hx : (x, y) ∈ pairs i j δ δ') :
    (y, x) ∈ pairs i j δ' δ := by
  suffices ∀ z ∈ pairs i j δ δ', z.swap ∈ pairs i j δ' δ from this _ hx
  intro z hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨t, P, R, Z, hg, rfl⟩ := hz
    exact AddSubgroup.subset_closure ⟨t, P, R, Z, hg, rfl⟩
  | zero => exact zero_mem _
  | add z z' _ _ hz hz' => exact add_mem hz hz'
  | neg z _ hz => exact neg_mem hz

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The pairs are stable on the right. -/
theorem op_smul_mem_pairs (b : TensorProductAlgebra Q lam N) {z : G.carrier × G'.carrier}
    (hz : z ∈ pairs i j δ δ') : (op b • z.1, op b • z.2) ∈ pairs i j δ δ' := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨t, P, R, Z, hg, rfl⟩ := hz
    exact AddSubgroup.subset_closure
      ⟨t, P, R, Z * b, hg, by rw [smul_smul, smul_smul, ← op_mul]⟩
  | zero =>
    rw [Prod.fst_zero, Prod.snd_zero, smul_zero, smul_zero]
    exact zero_mem _
  | add z z' _ _ hz hz' =>
    rw [Prod.fst_add, Prod.snd_add, smul_add, smul_add]
    exact add_mem hz hz'
  | neg z _ hz =>
    rw [Prod.fst_neg, Prod.snd_neg, smul_neg, smul_neg]
    exact neg_mem hz

omit [Fintype I] [DecidableEq I] in
/-- A crossing takes a pair to a pair. -/
theorem crossPos_smul_mem_pairs (h : IsPairFrame w μ μ' η η' i j d G δ)
    (h' : IsPairFrame w μ μ' η η' i j d G' δ') (hij : i ≤ j) (hj : j ≤ l)
    {t : StendhalTriple lamT ν} {P R : ℕ} (hg : IsPairGap i j t P R) (p : ℕ) :
    ((crossPos Q lamT p * TensorProductAlgebra.idem Q lamT t) • δ t P R,
      (crossPos Q lamT p * TensorProductAlgebra.idem Q lamT t) • δ' t P R) ∈
        pairs i j δ δ' := by
  have hzero : (Multiset.card ν + l ≤ p + 1 ∨
      t.word[p]? = some none ∧ t.word[p + 1]? = some none) →
      crossPos Q lamT p * TensorProductAlgebra.idem Q lamT t = 0 := by
    rintro (hz | ⟨h1, h2⟩)
    · rw [crossPos_mul_idem, StendhalAlgebra.tauAt_eq_zero_of_le Q t hz, map_zero]
    · rw [crossPos_mul_idem, StendhalAlgebra.tauAt_eq_zero_of_red Q t h1 h2, map_zero]
  by_cases hz : crossPos Q lamT p * TensorProductAlgebra.idem Q lamT t = 0
  · rw [hz, zero_smul, zero_smul]
    exact zero_mem _
  obtain ⟨P', R', hg', hP', hR'⟩ :
      ∃ P' R', IsPairGap i j t P' R' ∧ p + 1 ≠ P' ∧ p + 1 ≠ R' := by
    have hlen : t.word.length = Multiset.card ν + l := by simp
    have hcount : redCount t.word = l := by
      have := redCount_take_word t (Multiset.card ν + l)
      rwa [List.take_of_length_le hlen.le, Finset.filter_true_of_mem
        (fun m _ => redPos_lt t.kappa m), Finset.card_univ, Fintype.card_fin] at this
    rcases exists_gap_ne (W := t.word) (c := i) (by omega) p with h1 | h1 | ⟨P', hP, hPi, hP'⟩
    · exact absurd (hzero (.inr h1)) hz
    · exact absurd (hzero (.inl (by omega))) hz
    by_cases hij' : i = j
    · exact ⟨P', P', ⟨le_rfl, hP, hPi, hij' ▸ hPi⟩, hP', hP'⟩
    rcases exists_gap_ne (W := t.word) (c := j) (by omega) p with h1 | h1 | ⟨R', hR, hRj, hR'⟩
    · exact absurd (hzero (.inr h1)) hz
    · exact absurd (hzero (.inl (by omega))) hz
    refine ⟨P', R', ⟨le_of_not_gt fun hlt => hij' (le_antisymm hij ?_), hR, hPi, hRj⟩, hP', hR'⟩
    rw [← hPi, ← hRj]
    exact redCount_take_mono hlt.le
  obtain ⟨Z, hZ⟩ := h.exists_smul t P' R' hg' (δ t P R)
  rw [h.idem_smul] at hZ
  have hZ' : δ' t P R = op Z • δ' t P' R' := by
    refine sub_eq_zero.1 (snd_eq_zero_of_mem_pairs h h' hij hj ?_)
    have h1 : (δ t P R, δ' t P R) ∈ pairs i j δ δ' :=
      AddSubgroup.subset_closure ⟨t, P, R, 1, hg, by rw [op_one, one_smul, one_smul]⟩
    have h2 : (op Z • δ t P' R', op Z • δ' t P' R') ∈ pairs i j δ δ' :=
      AddSubgroup.subset_closure ⟨t, P', R', Z, hg', rfl⟩
    simpa [← hZ] using sub_mem h1 h2
  have hg'' : IsPairGap i j (t.swapPos p) P' R' := by
    obtain ⟨hle, hlen, hi, hj'⟩ := hg'
    refine ⟨hle, ?_, ?_, ?_⟩
    · simpa using hlen
    · rw [word_swapPos, redCount_take_swapAt _ hP', hi]
    · rw [word_swapPos, redCount_take_swapAt _ hR', hj']
  rw [hZ, hZ', smul_comm, smul_comm _ (op Z) (δ' t P' R'), ← smul_smul, h.idem_smul, ← smul_smul,
    h'.idem_smul, h.cross_smul t P' R' p hg' hP' hR', h'.cross_smul t P' R' p hg' hP' hR',
    smul_smul, smul_smul, ← op_mul]
  exact AddSubgroup.subset_closure ⟨_, P', R', _, hg'', rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- The pairs are stable on the left. -/
theorem smul_mem_pairs (h : IsPairFrame w μ μ' η η' i j d G δ)
    (h' : IsPairFrame w μ μ' η η' i j d G' δ') (hij : i ≤ j) (hj : j ≤ l)
    (a : TensorProductAlgebra Q lamT ν) {z : G.carrier × G'.carrier}
    (hz : z ∈ pairs i j δ δ') : (a • z.1, a • z.2) ∈ pairs i j δ δ' := by
  classical
  induction a using tensorProductAlgebra_induction generalizing z with
  | scalar r =>
    rw [G.central, G'.central]
    exact op_smul_mem_pairs _ hz
  | mul a b ha hb =>
    rw [← smul_smul a b z.1, ← smul_smul a b z.2]
    exact ha (hb hz)
  | add a b ha hb =>
    rw [add_smul, add_smul]
    exact add_mem (ha hz) (hb hz)
  | gen g =>
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨t, P, R, Z, hg, rfl⟩ := hz
      suffices hmain : (TensorProductAlgebra.mk Q lamT
          (StendhalAlgebra.mk Q lamT (FreeAlgebra.ι k g)) • δ t P R,
          TensorProductAlgebra.mk Q lamT (StendhalAlgebra.mk Q lamT (FreeAlgebra.ι k g)) •
            δ' t P R) ∈ pairs i j δ δ' by
        simpa only [smul_comm _ (op Z)] using op_smul_mem_pairs Z hmain
      obtain ⟨s, hs⟩ := mk_ι_cases (Q := Q) g
      by_cases hst : s = t
      · subst hst
        rcases hs with hs | ⟨p, hs⟩ | ⟨p, hs⟩ <;> rw [hs]
        · rw [h.idem_smul, h'.idem_smul]
          exact AddSubgroup.subset_closure
            ⟨s, P, R, 1, hg, by rw [op_one, one_smul, one_smul]⟩
        · rw [← smul_smul, h.idem_smul, ← smul_smul, h'.idem_smul, h.dot_smul s P R p hg,
            h'.dot_smul s P R p hg]
          exact AddSubgroup.subset_closure ⟨s, P, R, _, hg, rfl⟩
        · exact crossPos_smul_mem_pairs h h' hij hj hg p
      · have h0 : ∀ y : TensorProductAlgebra Q lamT ν,
            y * TensorProductAlgebra.idem Q lamT s * TensorProductAlgebra.idem Q lamT t = 0 :=
          fun y => by rw [mul_assoc, TensorProductAlgebra.idem_mul_idem_of_ne Q lamT hst,
            mul_zero]
        rw [← h.idem_smul t P R, ← h'.idem_smul t P R, smul_smul, smul_smul]
        rcases hs with hs | ⟨p, hs⟩ | ⟨p, hs⟩ <;> rw [hs]
        · rw [TensorProductAlgebra.idem_mul_idem_of_ne Q lamT hst, zero_smul, zero_smul]
          exact zero_mem _
        all_goals
          rw [h0, zero_smul, zero_smul]
          exact zero_mem _
    | zero =>
      rw [Prod.fst_zero, Prod.snd_zero, smul_zero, smul_zero]
      exact zero_mem _
    | add z z' _ _ hz hz' =>
      rw [Prod.fst_add, Prod.snd_add, smul_add, smul_add]
      exact add_mem hz hz'
    | neg z _ hz =>
      rw [Prod.fst_neg, Prod.snd_neg, smul_neg, smul_neg]
      exact neg_mem hz

omit [Fintype I] [DecidableEq I] in
/-- Every element has a partner. -/
theorem exists_mem_pairs (h : IsPairFrame w μ μ' η η' i j d G δ) (hij : i ≤ j) (hj : j ≤ l)
    (x : G.carrier) : ∃ y, (x, y) ∈ pairs i j δ δ' := by
  classical
  choose P₀ R₀ hg₀ _ using fun t : StendhalTriple lamT ν => exists_first_gap hij hj t
  choose Z hZ using fun t => h.exists_smul t (P₀ t) (R₀ t) (hg₀ t) x
  refine ⟨∑ t, op (Z t) • δ' t (P₀ t) (R₀ t), ?_⟩
  have hx : x = ∑ t, op (Z t) • δ t (P₀ t) (R₀ t) := by
    rw [← Finset.sum_congr rfl fun t _ => hZ t, ← Finset.sum_smul,
      TensorProductAlgebra.sum_idem Q lamT, one_smul]
  have hsum : ∑ t, (op (Z t) • δ t (P₀ t) (R₀ t), op (Z t) • δ' t (P₀ t) (R₀ t)) ∈
      pairs i j δ δ' :=
    sum_mem fun t _ => AddSubgroup.subset_closure ⟨t, P₀ t, R₀ t, Z t, hg₀ t, rfl⟩
  convert hsum using 1
  exact Prod.ext (by rw [Prod.fst_sum, hx]) (by rw [Prod.snd_sum])

omit [Fintype I] [DecidableEq I] in
/-- Partners have the same degree. -/
theorem proj_mem_pairs (h : IsPairFrame w μ μ' η η' i j d G δ)
    (h' : IsPairFrame w μ μ' η η' i j d G' δ') (z : ℤ) {x : G.carrier × G'.carrier}
    (hx : x ∈ pairs i j δ δ') :
    (G.toRight.proj z x.1, G'.toRight.proj z x.2) ∈ pairs i j δ δ' := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨t, P, R, Z, hg, rfl⟩ := hx
    have hZ : Z ∈ ⨆ m, grading C Q D lam N m := by
      rw [show (⨆ m, grading C Q D lam N m) = ⊤ from TensorProductAlgebra.iSup_grading ..]
      trivial
    refine Submodule.iSup_induction (motive := fun Z => (G.toRight.proj z (op Z • δ t P R),
      G'.toRight.proj z (op Z • δ' t P R)) ∈ pairs i j δ δ') _ hZ ?_ ?_ ?_
    · intro m y hy
      have h1 := G.op_smul_mem hy (h.mem_deg t P R hg)
      have h2 := G'.op_smul_mem hy (h'.mem_deg t P R hg)
      by_cases hz : d + m = z
      · subst hz
        have e1 : G.toRight.proj (d + m) (op y • δ t P R) = op y • δ t P R :=
          G.toRight.proj_of_mem (by simpa using h1)
        have e2 : G'.toRight.proj (d + m) (op y • δ' t P R) = op y • δ' t P R :=
          G'.toRight.proj_of_mem (by simpa using h2)
        rw [e1, e2]
        exact AddSubgroup.subset_closure ⟨t, P, R, y, hg, rfl⟩
      · have e1 : G.toRight.proj z (op y • δ t P R) = 0 :=
          G.toRight.proj_of_mem_ne h1 (by simpa using hz)
        have e2 : G'.toRight.proj z (op y • δ' t P R) = 0 :=
          G'.toRight.proj_of_mem_ne h2 (by simpa using hz)
        rw [e1, e2]
        exact zero_mem _
    · rw [op_zero, zero_smul, zero_smul, map_zero, map_zero]
      exact zero_mem _
    · intro y y' hy hy'
      rw [show op (y + y') = op y + op y' from rfl, add_smul, add_smul, map_add, map_add]
      exact add_mem hy hy'
  | zero =>
    rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
    exact zero_mem _
  | add x x' _ _ hx hx' =>
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
    exact add_mem hx hx'
  | neg x _ hx =>
    rw [Prod.fst_neg, Prod.snd_neg, map_neg, map_neg]
    exact neg_mem hx

end IsPairFrame

omit [Fintype I] [DecidableEq I] in
/-- **Two presentations in one degree give isomorphic bimodules.** -/
theorem nonempty_iso_of_isPairFrame {μ μ' η η' : I → ℕ} {i j : ℕ} {d : ℤ}
    {G G' : RightGradedModuleCat.GradedBimodule (grading C Q D lamT ν) (grading C Q D lam N) ℤ}
    {δ : StendhalTriple lamT ν → ℕ → ℕ → G.carrier}
    {δ' : StendhalTriple lamT ν → ℕ → ℕ → G'.carrier}
    (h : IsPairFrame w μ μ' η η' i j d G δ) (h' : IsPairFrame w μ μ' η η' i j d G' δ')
    (hij : i ≤ j) (hj : j ≤ l) : Nonempty (G ≅ G') := by
  choose f hf using h.exists_mem_pairs (δ' := δ') hij hj
  choose g hg using h'.exists_mem_pairs (δ' := δ) hij hj
  have huniq : ∀ {x y}, (x, y) ∈ IsPairFrame.pairs i j δ δ' → f x = y := fun {x y} hxy =>
    sub_eq_zero.1 (IsPairFrame.snd_eq_zero_of_mem_pairs h h' hij hj
      (by simpa using sub_mem (hf x) hxy))
  refine ⟨bimoduleIsoOfBijective ⟨AddMonoidHom.mk' f fun x x' => huniq (add_mem (hf x) (hf x')),
    fun a x => huniq (IsPairFrame.smul_mem_pairs h h' hij hj a (hf x)),
    fun b x => huniq (IsPairFrame.op_smul_mem_pairs b.unop (hf x)),
    fun z x hx => ?_⟩ ⟨fun x x' hxx => ?_, fun y => ⟨g y, huniq (IsPairFrame.swap_mem_pairs
      (hg y))⟩⟩⟩
  · have := huniq (IsPairFrame.proj_mem_pairs h h' z (hf x))
    simp only [G.toRight.proj_of_mem hx] at this
    show f x ∈ G'.deg z
    rw [this]
    exact G'.toRight.proj_mem z (f x)
  · refine sub_eq_zero.1 (IsPairFrame.snd_eq_zero_of_mem_pairs h' h hij hj
      (IsPairFrame.swap_mem_pairs ?_))
    have := sub_mem (hf x) (hf x')
    rwa [Prod.mk_sub_mk, show f x - f x' = 0 from sub_eq_zero.2 hxx] at this

end FloerLinks.Webster

end
