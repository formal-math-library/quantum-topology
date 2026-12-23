/-
The classes of a cup at the gaps of the words above it.
-/
import Canon.Lemmas.FloerLinks.Webster.CapQuotient
import Canon.FoamCategories.Webster.Proofs.CupStack.PairFrame

/-!
# The classes of a cup at gaps

A cup has a class at each gap of an arrangement at its top. Dots and crossings away from the gap
pass it at their positions, the gap moves past a strand by the crossings of the positions of the
box, and exactly what the box kills goes to zero. The classes are also read at the words of the
arrangements, so that a cup can stand below the box of another one.

## Main definitions

* `FloerLinks.Webster.crossList`: the crossings in a list of positions.
* `FloerLinks.Webster.gapClass`, `FloerLinks.Webster.cupWordClass`: the classes.

## Main results

* `FloerLinks.Webster.gapClass_move`, `FloerLinks.Webster.op_smul_gapClass_eq_zero_iff`,
  `FloerLinks.Webster.crossList_smul_cupWordClass`.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open KLRAlgebra (Seq lo hi)
open Canon.Stendhal (redCount redCount_append)
open scoped TensorProduct

variable {I : Type u}

section Lists

variable {W W' X X' : List (Option I)} {P : ℕ}

/-- An inserted word and the word around it are determined by the result. -/
theorem eq_of_insertWord_eq (hP : P ≤ W.length) (hP' : P ≤ W'.length)
    (hX : X.length = X'.length) (h : insertWord W P X = insertWord W' P X') :
    W = W' ∧ X = X' := by
  simp only [insertWord, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [min_eq_left hP, min_eq_left hP'])
  obtain ⟨h3, h4⟩ := List.append_inj h2 hX
  exact ⟨by rw [← List.take_append_drop P W, h1, h4, List.take_append_drop], h3⟩

/-- The word of a box determines the strands. -/
theorem boxWord_injective : Function.Injective (boxWord : List I → List (Option I)) := fun _ _ h =>
  List.map_injective_iff.2 (Option.some_injective I)
    (List.append_cancel_right (List.cons_eq_cons.1 h).2)

/-- A letter taken to the right past a word by exchanges of neighbours. -/
theorem foldr_swapAt_shift (A : List (Option I)) (o : Option I) (X B : List (Option I)) :
    ((List.range X.length).reverse.map (A.length + ·)).foldr (fun r U => Canon.KLR.swapAt U r)
        (A ++ o :: (X ++ B)) = A ++ X ++ o :: B := by
  induction X generalizing A with
  | nil => simp
  | cons x X ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.reverse_cons, List.map_append,
      List.foldr_append, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      Nat.add_zero, List.cons_append, Canon.KLR.swapAt_append, ← List.map_reverse, List.map_map]
    have := ih (A ++ [x])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at this ⊢
    rw [show ((A.length + ·) ∘ Nat.succ) = (A.length + 1 + ·) from funext fun i => by
      simp only [Function.comp_apply]; omega]
    exact this

/-- The crossings of the positions of a box take it past the strand on its left. -/
theorem foldr_swapAt_insertWord (hP : P + 1 ≤ W.length) {N : ℕ} (hX : X.length = N + 2) :
    ((List.range (N + 2)).reverse.map (P + ·)).foldr (fun r U => Canon.KLR.swapAt U r)
        (insertWord W (P + 1) X) = insertWord W P X := by
  obtain ⟨o, ho⟩ : ∃ o, W[P]? = some o := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hA : (W.take P).length = P := by rw [List.length_take]; omega
  have hdrop : W.drop P = o :: W.drop (P + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at ho
    rw [Option.some.injEq] at ho
    rw [ho]
  have h := foldr_swapAt_shift (W.take P) o X (W.drop (P + 1))
  rw [hA, hX] at h
  simp only [insertWord, List.take_add_one, ho, Option.toList_some, List.append_assoc,
    List.singleton_append, hdrop]
  simpa only [List.append_assoc, List.cons_append] using h

end Lists

section Elements

variable {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ}
  {lam : Fin n → I → ℕ} {ν g : Multiset I} {W W' : List (Option I)} {P p : ℕ}

/-- A word is that of at most one arrangement. -/
theorem idemWord_eq_zero (h : ∀ s : StendhalTriple lam ν, s.word ≠ W) :
    idemWord (ν := ν) Q lam W = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun s => absurd s.2 (h s.1)

/-- The idempotents of words are idempotent. -/
theorem idemWord_mul_self :
    idemWord (ν := ν) Q lam W * idemWord Q lam W = idemWord Q lam W := by
  by_cases h : ∃ s : StendhalTriple lam ν, s.word = W
  · obtain ⟨s, rfl⟩ := h
    rw [idemWord_word, TensorProductAlgebra.idem_mul_idem Q lam]
  · rw [idemWord_eq_zero (not_exists.1 h), mul_zero]

/-- The idempotents of different words are orthogonal. -/
theorem idemWord_mul_idemWord_of_ne (hW : W ≠ W') :
    idemWord (ν := ν) Q lam W * idemWord Q lam W' = 0 := by
  by_cases h : ∃ s : StendhalTriple lam ν, s.word = W
  · obtain ⟨s, rfl⟩ := h
    by_cases h' : ∃ s : StendhalTriple lam ν, s.word = W'
    · obtain ⟨t, rfl⟩ := h'
      rw [idemWord_word, idemWord_word,
        TensorProductAlgebra.idem_mul_idem_of_ne Q lam fun e => hW (congrArg _ e)]
    · rw [idemWord_eq_zero (not_exists.1 h'), mul_zero]
  · rw [idemWord_eq_zero (not_exists.1 h), zero_mul]

/-- A dot keeps the word. -/
theorem idemWord_mul_dotPos (W : List (Option I)) (p : ℕ) :
    idemWord Q lam W * dotPos (ν := ν) Q lam p = dotPos Q lam p * idemWord Q lam W := by
  by_cases h : ∃ s : StendhalTriple lam ν, s.word = W
  · obtain ⟨s, rfl⟩ := h
    rw [idemWord_word, idem_mul_dotPos]
  · rw [idemWord_eq_zero (not_exists.1 h), zero_mul, mul_zero]

/-- A crossing exchanges two letters of the word. -/
theorem idemWord_swapAt_mul_crossPos (W : List (Option I)) (p : ℕ) :
    idemWord Q lam (Canon.KLR.swapAt W p) * crossPos (ν := ν) Q lam p =
      crossPos Q lam p * idemWord Q lam W := by
  by_cases h : ∃ s : StendhalTriple lam ν, s.word = W
  · obtain ⟨s, rfl⟩ := h
    rw [← word_swapPos, idemWord_word, idemWord_word, idem_swapPos_mul_crossPos]
  · rw [idemWord_eq_zero (not_exists.1 h), idemWord_eq_zero fun s hs => h ⟨s.swapPos p, by
      rw [word_swapPos, hs, Canon.KLR.swapAt_swapAt]⟩, zero_mul, mul_zero]

/-- The middle arrangements at a gap in words. -/
theorem gapIdem_eq_sum [Fintype (Seq g)] :
    gapIdem (ν := ν) Q lam g W P =
      ∑ L : Seq g, idemWord Q lam (insertWord W P (boxWord (List.ofFn L.1))) :=
  finsum_eq_sum_of_fintype _

/-- The middle arrangements at a gap are idempotent. -/
theorem gapIdem_mul_self (hP : P ≤ W.length) :
    gapIdem (ν := ν) Q lam g W P * gapIdem Q lam g W P = gapIdem Q lam g W P := by
  classical
  simp only [gapIdem_eq_sum]
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun L _ => ?_)
  refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single L (fun L' _ hne => ?_)
    fun hn => absurd (Finset.mem_univ L) hn).trans idemWord_mul_self)
  exact idemWord_mul_idemWord_of_ne fun e => hne (Subtype.ext (List.ofFn_injective
    (boxWord_injective (eq_of_insertWord_eq hP hP (by simp) e).2))).symm

/-- The middle arrangements at a gap of different words are orthogonal. -/
theorem gapIdem_mul_gapIdem_of_ne (hP : P ≤ W.length) (hP' : P ≤ W'.length) (hW : W ≠ W') :
    gapIdem (ν := ν) Q lam g W P * gapIdem Q lam g W' P = 0 := by
  classical
  simp only [gapIdem_eq_sum]
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun L _ =>
    (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun L' _ => ?_))
  exact idemWord_mul_idemWord_of_ne fun e => hW (eq_of_insertWord_eq hP hP' (by simp) e).1

/-- A dot keeps the middle arrangements. -/
theorem gapIdem_mul_dotPos (g : Multiset I) (W : List (Option I)) (P p : ℕ) :
    gapIdem Q lam g W P * dotPos (ν := ν) Q lam p = dotPos Q lam p * gapIdem Q lam g W P := by
  classical
  simp only [gapIdem_eq_sum]
  exact (Finset.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun L _ =>
    idemWord_mul_dotPos _ p).trans (Finset.mul_sum _ _ _).symm)

/-- A crossing away from the gap exchanges the middle arrangements of two words. -/
theorem gapIdem_swapAt_mul_crossPos (hP : P ≤ W.length) (hp : p + 1 ≠ P) :
    gapIdem Q lam g (Canon.KLR.swapAt W p) P *
        crossPos (ν := ν) Q lam (boxShiftPos P (Multiset.card g) p) =
      crossPos Q lam (boxShiftPos P (Multiset.card g) p) * gapIdem Q lam g W P := by
  classical
  simp only [gapIdem_eq_sum]
  refine (Finset.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun L _ => ?_).trans
    (Finset.mul_sum _ _ _).symm)
  rw [← swapAt_insertWord hP hp (N := Multiset.card g) (by simp),
    idemWord_swapAt_mul_crossPos]

variable (Q lam) in
/-- The crossings in a list of positions, the last one lowest. -/
def crossList (rs : List ℕ) : TensorProductAlgebra Q lam ν :=
  (rs.map (crossPos Q lam)).prod

/-- The crossings that move a box are those in its positions. -/
theorem boxMove_eq_crossList (P N : ℕ) :
    boxMove (ν := ν) Q lam P N =
      crossList Q lam ((List.range (N + 2)).reverse.map (P + ·)) := by
  rw [crossList, boxMove, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.range_succ_eq_map, List.reverse_cons, ← List.map_reverse]
  simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, List.prod_cons,
    List.prod_append, List.prod_nil, mul_one, Nat.add_zero, Function.comp_def, ← add_assoc]
  congr 2
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  rw [show P + 1 + i = P + i.succ by omega]

/-- Crossings take the arrangements of a word to those with the letters exchanged. -/
theorem idemWord_foldr_mul_crossList (rs : List ℕ) (U : List (Option I)) :
    idemWord Q lam (rs.foldr (fun r V => Canon.KLR.swapAt V r) U) * crossList (ν := ν) Q lam rs =
      crossList Q lam rs * idemWord Q lam U := by
  induction rs with
  | nil => simp [crossList]
  | cons r rs ih =>
    rw [List.foldr_cons, crossList, List.map_cons, List.prod_cons, ← crossList, ← mul_assoc,
      idemWord_swapAt_mul_crossPos, mul_assoc, ih, mul_assoc]

/-- The crossings of a box take the middle arrangements at a gap to those at the next one. -/
theorem gapIdem_mul_boxMove (hP : P + 1 ≤ W.length) :
    gapIdem (ν := ν) Q lam g W P * boxMove Q lam P (Multiset.card g) =
      boxMove Q lam P (Multiset.card g) * gapIdem Q lam g W (P + 1) := by
  classical
  simp only [gapIdem_eq_sum, boxMove_eq_crossList]
  refine (Finset.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun L _ => ?_).trans
    (Finset.mul_sum _ _ _).symm)
  conv_lhs => rw [← foldr_swapAt_insertWord hP (N := Multiset.card g)
    (by simp)]
  rw [idemWord_foldr_mul_crossList]

end Elements

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ}
  {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The middle arrangements below a place are those at its gap. -/
theorem gapIdem_eq_capIdem (x : CapPlace lamPlus j ν) :
    gapIdem Q lamPlus (capContent C w lamPlus j) x.triple.word (x.pos + j) = capIdem C Q w x :=
  (capIdem_eq_sum x).symm

variable (C Q D w lamPlus j) in
/-- The class of the cup at a gap of an arrangement above it. -/
def gapClass (t : StendhalTriple (lamPlus ∘ gapSkip j) ν) (P : ℕ) :
    (cupBimodule C Q D w lamPlus j ν).carrier :=
  capClassOf (D := D) (TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) t ⊗ₜ[k]
    TensorProductAlgebra.flip Q lamPlus
      (gapIdem Q lamPlus (capContent C w lamPlus j) t.word P))

variable (C Q D w lamPlus j) in
/-- The class of the cup at a gap of a word above it, zero if no arrangement has the word. -/
def cupWordClass (ν : Multiset I) (U : List (Option I)) (P : ℕ) :
    (cupBimodule C Q D w lamPlus j ν).carrier :=
  ∑ᶠ u : {u : StendhalTriple (lamPlus ∘ gapSkip j) ν // u.word = U},
    gapClass C Q D w lamPlus j u.1 P

omit [Fintype I] in
/-- The class at the word of an arrangement. -/
theorem cupWordClass_word (u : StendhalTriple (lamPlus ∘ gapSkip j) ν) (P : ℕ) :
    cupWordClass C Q D w lamPlus j ν u.word P = gapClass C Q D w lamPlus j u P := by
  rw [cupWordClass, finsum_eq_single _ ⟨u, rfl⟩]
  intro t ht
  exact absurd (Subtype.ext (word_injective t.2)) ht

omit [Fintype I] in
/-- The class at the word of no arrangement. -/
theorem cupWordClass_eq_zero {U : List (Option I)}
    (h : ∀ u : StendhalTriple (lamPlus ∘ gapSkip j) ν, u.word ≠ U) (P : ℕ) :
    cupWordClass C Q D w lamPlus j ν U P = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun u => absurd u.2 (h u.1)

omit [Fintype I] in
/-- A class is that of the maximum at its gap. -/
theorem gapClass_eq (x : CapPlace lamPlus j ν) :
    gapClass C Q D w lamPlus j x.triple (x.pos + j) =
      capClassOf (D := D) (capTensor C Q w 1 x 1) := by
  rw [gapClass, gapIdem_eq_capIdem, capTensor, one_mul, mul_one]

omit [Fintype I] in
/-- An element below a class stands below its maximum. -/
theorem op_smul_gapClass (x : CapPlace lamPlus j ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    op z • gapClass C Q D w lamPlus j x.triple (x.pos + j) =
      capClassOf (D := D) (capTensor C Q w 1 x z) := by
  rw [gapClass_eq]
  show Submodule.Quotient.mk ((1 ⊗ₜ[k] TensorProductAlgebra.flip Q lamPlus z :
    TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) * capTensor C Q w 1 x 1) = _
  refine congrArg capClassOf ?_
  rw [one_tmul_mul_capTensor, one_mul]

omit [Fintype I] in
/-- An element above a class multiplies it there. -/
theorem smul_gapClass (x : CapPlace lamPlus j ν)
    (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) :
    a • gapClass C Q D w lamPlus j x.triple (x.pos + j) =
      capClassOf (D := D) ((a ⊗ₜ[k] 1) * capTensor C Q w 1 x 1) := by
  rw [gapClass_eq]
  rfl

omit [Fintype I] in
/-- A class lies at its arrangement. -/
theorem idem_smul_gapClass (t : StendhalTriple (lamPlus ∘ gapSkip j) ν) (P : ℕ) :
    TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) t • gapClass C Q D w lamPlus j t P =
      gapClass C Q D w lamPlus j t P := by
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  refine congrArg _ ((pureTensor_mul _ _ _ _).trans ?_)
  rw [one_mul, TensorProductAlgebra.idem_mul_idem Q]

omit [Fintype I] in
/-- The middle arrangements below fix a class. -/
theorem gapIdem_smul_gapClass {t : StendhalTriple (lamPlus ∘ gapSkip j) ν} {P : ℕ}
    (hP : P ≤ t.word.length) :
    op (gapIdem (ν := ν + capContent C w lamPlus j) Q lamPlus (capContent C w lamPlus j) t.word P) •
        gapClass C Q D w lamPlus j t P =
      gapClass C Q D w lamPlus j t P := by
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  refine congrArg _ ((pureTensor_mul _ _ _ _).trans ?_)
  rw [one_mul]
  refine congrArg (_ ⊗ₜ[k] ·) ?_
  show TensorProductAlgebra.flip Q lamPlus _ * TensorProductAlgebra.flip Q lamPlus _ = _
  rw [← TensorProductAlgebra.flip_mul]
  exact congrArg _ (gapIdem_mul_self hP)

omit [Fintype I] in
/-- A dot passes a class. -/
theorem dotPos_smul_gapClass {t : StendhalTriple (lamPlus ∘ gapSkip j) ν} {P : ℕ}
    (hP : P ≤ t.word.length) (hr : redCount (t.word.take P) = j) (p : ℕ) :
    dotPos (ν := ν) Q (lamPlus ∘ gapSkip j) p • gapClass C Q D w lamPlus j t P =
      op (dotPos (ν := ν + capContent C w lamPlus j) Q lamPlus
          (boxShiftPos P (Multiset.card (capContent C w lamPlus j)) p)) •
        gapClass C Q D w lamPlus j t P := by
  obtain ⟨x, rfl, rfl⟩ := exists_capPlace t (by simpa using hP) hr
  have h := dotPos_capTensor_mem (D := D) (C := C) (Q := Q) (w := w) x p
  rw [smul_gapClass, op_smul_gapClass]
  refine ((Submodule.Quotient.eq _).2 h).trans (congrArg capClassOf ?_)
  rw [capTensor, capTensor, one_mul, ← gapIdem_eq_capIdem, ← gapIdem_mul_dotPos, ← mul_assoc,
    gapIdem_mul_self (by simpa using hP)]

omit [Fintype I] in
/-- A crossing away from the gap passes a class. -/
theorem crossPos_smul_gapClass {t : StendhalTriple (lamPlus ∘ gapSkip j) ν} {P p : ℕ}
    (hP : P ≤ t.word.length) (hr : redCount (t.word.take P) = j) (hp : p + 1 ≠ P) :
    crossPos (ν := ν) Q (lamPlus ∘ gapSkip j) p • gapClass C Q D w lamPlus j t P =
      op (crossPos (ν := ν + capContent C w lamPlus j) Q lamPlus
          (boxShiftPos P (Multiset.card (capContent C w lamPlus j)) p)) •
        gapClass C Q D w lamPlus j (t.swapPos p) P := by
  obtain ⟨x, rfl, rfl⟩ := exists_capPlace t (by simpa using hP) hr
  obtain ⟨y, hy, hy'⟩ := exists_capPlace (lamPlus := lamPlus) (j := j) (x.triple.swapPos p)
    (P := x.pos + j) (by simpa using hP) (by rw [word_swapPos, redCount_take_swapAt _ hp, hr])
  have h := crossPos_capTensor_mem (D := D) (C := C) (Q := Q) (w := w) hy (by omega) hp
  conv_rhs => rw [← hy', ← hy, op_smul_gapClass]
  rw [smul_gapClass]
  refine ((Submodule.Quotient.eq _).2 h).trans (congrArg capClassOf ?_)
  rw [capTensor, capTensor, one_mul, ← gapIdem_eq_capIdem x, ← gapIdem_eq_capIdem y, hy', hy,
    word_swapPos, ← gapIdem_swapAt_mul_crossPos hP hp, ← mul_assoc,
    gapIdem_mul_self (by simpa [(Canon.KLR.swapAt_perm _ _).length_eq] using hP)]

omit [Fintype I] in
/-- The gap moves past a strand by the crossings of the positions of the box. -/
theorem gapClass_move {t : StendhalTriple (lamPlus ∘ gapSkip j) ν} {P : ℕ}
    (hP : P + 1 ≤ t.word.length) (hr : redCount (t.word.take P) = j)
    (hr' : redCount (t.word.take (P + 1)) = j) :
    gapClass C Q D w lamPlus j t (P + 1) =
      op (boxMove (ν := ν + capContent C w lamPlus j) Q lamPlus P
          (Multiset.card (capContent C w lamPlus j))) • gapClass C Q D w lamPlus j t P := by
  obtain ⟨x, rfl, rfl⟩ := exists_capPlace t (P := P) (by simp at hP; omega) hr
  obtain ⟨y, hy, hy'⟩ := exists_capPlace (lamPlus := lamPlus) (j := j) x.triple
    (P := x.pos + j + 1) (by simpa using hP) hr'
  have h := capTensor_move_mem (D := D) (C := C) (Q := Q) (w := w) hy (by omega)
  conv_lhs => rw [← hy', ← hy, gapClass_eq]
  rw [op_smul_gapClass]
  refine ((Submodule.Quotient.eq _).2 h).symm.trans (congrArg capClassOf ?_)
  rw [capTensor, capTensor, one_mul, ← gapIdem_eq_capIdem, ← gapIdem_eq_capIdem y, hy', hy,
    ← mul_assoc, gapIdem_mul_boxMove hP, mul_assoc, gapIdem_mul_self hP]

omit [Fintype I] in
/-- The degree of a class is that of the generator of the box. -/
theorem gapClass_mem_deg {t : StendhalTriple (lamPlus ∘ gapSkip j) ν} {P : ℕ}
    (hP : P ≤ t.word.length) (hr : redCount (t.word.take P) = j) :
    gapClass C Q D w lamPlus j t P ∈ (cupBimodule C Q D w lamPlus j ν).deg
      (-(D * boxShift C w (lamPlus j.castSucc) : ℤ)) := by
  obtain ⟨x, rfl, rfl⟩ := exists_capPlace t (by simpa using hP) hr
  rw [gapClass_eq]
  have h := capClassOf_mem_deg (D := D) (capTensor_mem_grading (C := C) (Q := Q) (D := D) (w := w)
    x (i := 0) SetLike.GradedOne.one_mem)
  rwa [zero_sub] at h

section Words

variable {U : List (Option I)} {P : ℕ}

omit [Fintype I] in
/-- The middle arrangements below fix a class at a word. -/
theorem gapIdem_smul_cupWordClass (hP : P ≤ U.length) :
    op (gapIdem (ν := ν + capContent C w lamPlus j) Q lamPlus (capContent C w lamPlus j) U P) •
        cupWordClass C Q D w lamPlus j ν U P = cupWordClass C Q D w lamPlus j ν U P := by
  by_cases h : ∃ u : StendhalTriple (lamPlus ∘ gapSkip j) ν, u.word = U
  · obtain ⟨u, rfl⟩ := h
    rw [cupWordClass_word, gapIdem_smul_gapClass hP]
  · rw [cupWordClass_eq_zero (not_exists.1 h), smul_zero]

omit [Fintype I] in
/-- A class at a word lies at the word. -/
theorem idemWord_smul_cupWordClass :
    idemWord (ν := ν) Q (lamPlus ∘ gapSkip j) U • cupWordClass C Q D w lamPlus j ν U P =
      cupWordClass C Q D w lamPlus j ν U P := by
  by_cases h : ∃ u : StendhalTriple (lamPlus ∘ gapSkip j) ν, u.word = U
  · obtain ⟨u, rfl⟩ := h
    rw [cupWordClass_word, idemWord_word, idem_smul_gapClass]
  · rw [cupWordClass_eq_zero (not_exists.1 h), smul_zero]

omit [Fintype I] in
/-- A class at a word meets no other word. -/
theorem idemWord_smul_cupWordClass_of_ne {V : List (Option I)} (hV : V ≠ U) :
    idemWord (ν := ν) Q (lamPlus ∘ gapSkip j) V • cupWordClass C Q D w lamPlus j ν U P = 0 := by
  rw [← idemWord_smul_cupWordClass, smul_smul, idemWord_mul_idemWord_of_ne hV, zero_smul]

omit [Fintype I] in
/-- A dot passes a class at a word. -/
theorem dotPos_smul_cupWordClass (hP : P ≤ U.length) (hr : redCount (U.take P) = j) (p : ℕ) :
    dotPos (ν := ν) Q (lamPlus ∘ gapSkip j) p • cupWordClass C Q D w lamPlus j ν U P =
      op (dotPos (ν := ν + capContent C w lamPlus j) Q lamPlus
          (boxShiftPos P (Multiset.card (capContent C w lamPlus j)) p)) •
        cupWordClass C Q D w lamPlus j ν U P := by
  by_cases h : ∃ u : StendhalTriple (lamPlus ∘ gapSkip j) ν, u.word = U
  · obtain ⟨u, rfl⟩ := h
    rw [cupWordClass_word, dotPos_smul_gapClass hP hr]
  · rw [cupWordClass_eq_zero (not_exists.1 h), smul_zero, smul_zero]

omit [Fintype I] in
/-- A crossing away from the gap passes a class at a word. -/
theorem crossPos_smul_cupWordClass (hP : P ≤ U.length) (hr : redCount (U.take P) = j) {p : ℕ}
    (hp : p + 1 ≠ P) :
    crossPos (ν := ν) Q (lamPlus ∘ gapSkip j) p • cupWordClass C Q D w lamPlus j ν U P =
      op (crossPos (ν := ν + capContent C w lamPlus j) Q lamPlus
          (boxShiftPos P (Multiset.card (capContent C w lamPlus j)) p)) •
        cupWordClass C Q D w lamPlus j ν (Canon.KLR.swapAt U p) P := by
  by_cases h : ∃ u : StendhalTriple (lamPlus ∘ gapSkip j) ν, u.word = U
  · obtain ⟨u, rfl⟩ := h
    rw [cupWordClass_word, ← word_swapPos, cupWordClass_word, crossPos_smul_gapClass hP hr hp]
  · rw [cupWordClass_eq_zero (not_exists.1 h), cupWordClass_eq_zero fun u hu => h ⟨u.swapPos p, by
      rw [word_swapPos, hu, Canon.KLR.swapAt_swapAt]⟩, smul_zero, smul_zero]

omit [Fintype I] in
/-- Crossings away from the gap pass a class at a word together. -/
theorem crossList_smul_cupWordClass (rs : List ℕ) (hrs : ∀ r ∈ rs, r + 1 ≠ P) :
    ∀ {U : List (Option I)}, P ≤ U.length → redCount (U.take P) = j →
      crossList (ν := ν) Q (lamPlus ∘ gapSkip j) rs • cupWordClass C Q D w lamPlus j ν U P =
        op (crossList (ν := ν + capContent C w lamPlus j) Q lamPlus
            (rs.map (boxShiftPos P (Multiset.card (capContent C w lamPlus j))))) •
          cupWordClass C Q D w lamPlus j ν (rs.foldr (fun r V => Canon.KLR.swapAt V r) U) P := by
  intro U hP hr
  have hlen : ∀ rs : List ℕ, (∀ r ∈ rs, r + 1 ≠ P) →
      (rs.foldr (fun r V => Canon.KLR.swapAt V r) U).length = U.length ∧
        redCount ((rs.foldr (fun r V => Canon.KLR.swapAt V r) U).take P) = j := by
    intro rs
    induction rs with
    | nil => exact fun _ => ⟨rfl, hr⟩
    | cons r rs ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      exact ⟨((Canon.KLR.swapAt_perm _ _).length_eq).trans h1,
        (redCount_take_swapAt _ (h r (List.mem_cons_self ..))).trans h2⟩
  induction rs with
  | nil => simp [crossList]
  | cons r rs ih =>
    obtain ⟨h1, h2⟩ := hlen rs fun x hx => hrs x (List.mem_cons_of_mem _ hx)
    simp only [crossList, List.map_cons, List.prod_cons, List.foldr_cons]
    rw [← smul_smul, ← crossList, ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx)), smul_comm,
      crossPos_smul_cupWordClass (h1 ▸ hP) h2 (hrs r (List.mem_cons_self ..)), smul_smul, ← op_mul,
      ← crossList]

omit [Fintype I] in
/-- The gap of a class at a word moves. -/
theorem cupWordClass_move (hP : P + 1 ≤ U.length) (hr : redCount (U.take P) = j)
    (hr' : redCount (U.take (P + 1)) = j) :
    cupWordClass C Q D w lamPlus j ν U (P + 1) =
      op (boxMove (ν := ν + capContent C w lamPlus j) Q lamPlus P
          (Multiset.card (capContent C w lamPlus j))) •
        cupWordClass C Q D w lamPlus j ν U P := by
  by_cases h : ∃ u : StendhalTriple (lamPlus ∘ gapSkip j) ν, u.word = U
  · obtain ⟨u, rfl⟩ := h
    rw [cupWordClass_word, cupWordClass_word, gapClass_move hP hr hr']
  · rw [cupWordClass_eq_zero (not_exists.1 h), cupWordClass_eq_zero (not_exists.1 h), smul_zero]

end Words

variable (hcap : HasCapModules C Q D w lamPlus j ν)

include hcap

omit [Fintype I] in
/-- Exactly what the box kills goes to zero below a class. -/
theorem op_smul_gapClass_eq_zero_iff (x : CapPlace lamPlus j ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    op z • gapClass C Q D w lamPlus j x.triple (x.pos + j) = 0 ↔ z ∈ boxKilled C Q D w x := by
  rw [op_smul_gapClass, ← (hcap x).1 z]
  exact Submodule.Quotient.mk_eq_zero _

omit [Fintype I] in
/-- The classes span the part at their arrangement. -/
theorem exists_idem_smul_eq {t : StendhalTriple (lamPlus ∘ gapSkip j) ν} {P : ℕ}
    (hP : P ≤ t.word.length) (hr : redCount (t.word.take P) = j)
    (a : (cupBimodule C Q D w lamPlus j ν).carrier) :
    ∃ z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j),
      TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) t • a =
      op z • gapClass C Q D w lamPlus j t P := by
  obtain ⟨x, rfl, rfl⟩ := exists_capPlace t (by simpa using hP) hr
  obtain ⟨z, hz⟩ := exists_smul_eq_capClassOf hcap x
    (show (coevaluationBimodule C Q D w lamPlus j ν).carrier from a)
  refine ⟨z, ?_⟩
  rw [op_smul_gapClass]
  exact hz

end FloerLinks.Webster

end
