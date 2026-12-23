import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.FoamCategories.Webster.Proofs.CapCongr
import Canon.Lemmas.FloerLinks.Webster.CapKilled
import Mathlib.Data.List.ReduceOption

/-!
# The box of a cap in the frames of the strands above it

What the box of a cap kills below a maximum `x` is, read on words in black and red strands, what
is killed in the frame of the box in the gap of `x`. So what is proved about frames applies to
the bimodule of a coevaluation.

## Main definitions

* `FloerLinks.Webster.boxRelations`: what is killed in the box, on words.
* `FloerLinks.Webster.toBelow`: diagrams of words below the cap, as elements of the algebra.

## Main statements

* `FloerLinks.Webster.word_insertTriple`: inserting below a maximum inserts in the word.
* `FloerLinks.Webster.hasBlackEdges_boxRelations`: a black strand at an edge is killed.
* `FloerLinks.Webster.mem_frameKilled_iff`: what is killed in the frame is `boxKilled`.
-/

noncomputable section

universe u v

namespace KLR.StendhalTriple

open Canon.Stendhal (redCount redCount_append)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The letters of a word are black or red. -/
theorem length_reduceOption_add_redCount :
    ∀ L : List (Option I), L.reduceOption.length + redCount L = L.length
  | [] => rfl
  | none :: L => by
    have := length_reduceOption_add_redCount L
    simp only [List.reduceOption_cons_of_none, Canon.Stendhal.redCount_cons_none, List.length_cons]
    omega
  | some i :: L => by
    have := length_reduceOption_add_redCount L
    simp only [List.reduceOption_cons_of_some, Canon.Stendhal.redCount_cons_some, List.length_cons]
    omega

/-- The red strands on the left of a black one. -/
theorem redCount_take_blackPos (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν)) :
    redCount (s.word.take (blackPos s.kappa a)) = kappaCount s.kappa a := by
  rw [redCount_take_word]
  refine congrArg Finset.card (Finset.filter_congr fun m _ => ?_)
  refine ⟨fun h => ?_, redPos_lt_blackPos s.kappa⟩
  by_contra hc
  have := blackPos_lt_redPos s.kappa (not_le.1 hc)
  omega

/-- A black letter with `q` letters on its left, `c` of them red, is the black strand `q - c`. -/
theorem blackPos_eq_of_redCount (s : StendhalTriple lam ν) {q c : ℕ} {i : I}
    {b : Fin (Multiset.card ν)} (h : s.word[q]? = some (some i))
    (hc : redCount (s.word.take q) = c) (hb : (b : ℕ) + c = q) : blackPos s.kappa b = q := by
  obtain ⟨a, rfl, -⟩ := exists_of_getElem?_eq_some h
  rw [redCount_take_blackPos] at hc
  obtain rfl : a = b := Fin.ext (by simp only [blackPos] at hb; omega)
  rfl

/-- The black letters of a word are the sequence. -/
theorem reduceOption_word (s : StendhalTriple lam ν) :
    s.word.reduceOption = List.ofFn s.seq.1 := by
  have hlen : s.word.reduceOption.length = Multiset.card ν := by
    have := length_reduceOption_add_redCount s.word
    rw [s.length_word] at this
    have h := redCount_take_word s (Multiset.card ν + l)
    rw [List.take_of_length_le (by simp), Finset.filter_true_of_mem
      (fun m _ => redPos_lt s.kappa m), Finset.card_univ, Fintype.card_fin] at h
    omega
  refine List.ext_getElem? fun r => ?_
  rcases lt_or_ge r (Multiset.card ν) with hr | hr
  swap
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using hr)]
  set a : Fin (Multiset.card ν) := ⟨r, hr⟩
  have ha := getElem?_blackPos s a
  obtain ⟨hq, hv⟩ := List.getElem?_eq_some_iff.1 ha
  have hcount := length_reduceOption_add_redCount (s.word.take (blackPos s.kappa a))
  rw [redCount_take_blackPos, List.length_take, min_eq_left hq.le] at hcount
  have hr' : (s.word.take (blackPos s.kappa a)).reduceOption.length = r := by
    simp only [blackPos] at hcount ⊢
    exact Nat.add_right_cancel hcount
  conv_lhs =>
    rw [← List.take_append_drop (blackPos s.kappa a) s.word, List.drop_eq_getElem_cons hq, hv,
      List.reduceOption_append, List.reduceOption_cons_of_some]
  rw [List.getElem?_append_right hr'.le, hr', Nat.sub_self, List.getElem?_cons_zero,
    List.getElem?_ofFn, dif_pos hr]

end KLR.StendhalTriple

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open KLRAlgebra (Seq lo hi)
open Canon.Stendhal (redCount redCount_append Placement)
open FloerLinks.Webster.Stendhal (insertBox frame frameKilled violatedPart boxLabels
  HasBlackEdges IsBlackAt placedKilled)

variable {I : Type u}

section Word

variable {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν g : Multiset I}

/-- The sequence of a list has the entries of the list. -/
theorem ofFn_seqOfList (L : List I) (h : (L : Multiset I) = ν) :
    List.ofFn (seqOfList L h).1 = L := by
  subst h
  exact List.ofFn_get L

/-- There are at most all the black strands on the left of a maximum. -/
theorem pos_le_card (x : CapPlace lamPlus j ν) : x.pos ≤ Multiset.card ν :=
  Nat.le_of_lt_succ x.1.2.isLt

/-- The red strands before the gap of a maximum are on its left. -/
theorem kappa_le_pos (x : CapPlace lamPlus j ν) {m : Fin l} (h : (m : ℕ) < j) :
    (x.triple.kappa m : ℕ) ≤ x.pos :=
  (x.2 m).1 h

/-- The red strands after the gap of a maximum are on its right. -/
theorem pos_le_kappa (x : CapPlace lamPlus j ν) {m : Fin l} (h : (j : ℕ) ≤ m) :
    x.pos ≤ (x.triple.kappa m : ℕ) :=
  (x.2 m).2 h

/-- The place of a maximum has `j` red strands on its left. -/
theorem redCount_take_pos_add (x : CapPlace lamPlus j ν) :
    redCount (x.triple.word.take (x.pos + j)) = j := by
  rw [redCount_take_word]
  have hcard : (Finset.univ.filter fun m : Fin l => (m : ℕ) < j).card = j := by
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ j.isLt)]
  refine Eq.trans (congrArg Finset.card (Finset.filter_congr fun m _ => ?_)) hcard
  simp only [redPos]
  rcases lt_or_ge (m : ℕ) j with h | h
  · have := kappa_le_pos x h
    omega
  · have := pos_le_kappa x h
    omega

/-- The black strands on the left of the place of a maximum. -/
theorem reduceOption_take_pos_add (x : CapPlace lamPlus j ν) :
    (x.triple.word.take (x.pos + j)).reduceOption = (List.ofFn x.triple.seq.1).take x.pos ∧
    (x.triple.word.drop (x.pos + j)).reduceOption = (List.ofFn x.triple.seq.1).drop x.pos := by
  have h := length_reduceOption_add_redCount (x.triple.word.take (x.pos + j))
  rw [redCount_take_pos_add, List.length_take, StendhalTriple.length_word,
    min_eq_left (by have := pos_le_card x; have := j.isLt; omega)] at h
  rw [← reduceOption_word, ← List.take_append_drop (x.pos + j) x.triple.word,
    List.reduceOption_append]
  simp only [List.take_append_drop]
  exact ⟨(List.take_left' (Nat.add_right_cancel h)).symm,
    (List.drop_left' (Nat.add_right_cancel h)).symm⟩

/-- The word below a cap is the word above with that of the box inserted at the maximum. -/
theorem word_insertTriple (x : CapPlace lamPlus j ν) (s : StendhalTriple (capPair lamPlus j) g) :
    (insertTriple x s).word = x.triple.word.take (x.pos + j) ++ s.word ++
      x.triple.word.drop (x.pos + j) := by
  set p := x.pos + j with hp
  set W := x.triple.word with hW
  have hpW : p ≤ W.length := by
    have := pos_le_card x
    have := j.isLt
    rw [hW, StendhalTriple.length_word, hp]
    omega
  have hA : (W.take p).length = p := by rw [List.length_take, min_eq_left hpW]
  obtain ⟨t, ht⟩ := exists_word_eq (lam := lamPlus) (ν := ν + g)
    (w := W.take p ++ s.word ++ W.drop p)
    (by
      rw [← Multiset.coe_add, ← Multiset.coe_add, add_right_comm, Multiset.coe_add,
        List.take_append_drop, hW, coe_word, coe_word, Multiset.map_add, Multiset.replicate_add]
      abel)
  rw [← ht]
  congr 1
  refine StendhalTriple.ext (Subtype.ext (List.ofFn_injective ?_)) ?_
  · rw [show (insertTriple x s).seq = seqOfList (insertList x s.seq) (coe_insertList x s.seq)
      from rfl, ofFn_seqOfList, insertList, ← reduceOption_word t, ht, List.reduceOption_append,
      List.reduceOption_append, (reduceOption_take_pos_add x).1, (reduceOption_take_pos_add x).2,
      reduceOption_word]
  refine OrderHom.ext _ _ (funext fun r => Fin.ext ?_)
  show insertKappa x s r = t.kappa r
  suffices h : redPos t.kappa r = insertKappa x s r + r by simp only [redPos] at h; omega
  have hr := r.isLt
  simp only [insertKappa]
  split_ifs with h1 h2
  · set m : Fin l := ⟨r, by omega⟩
    have hm := kappa_le_pos x (m := m) h1
    have hq : redPos x.triple.kappa m < p := by simp only [redPos, hp, m] at hm ⊢; omega
    rw [show (x.triple.kappa m : ℕ) + r = redPos x.triple.kappa m from rfl]
    refine redPos_eq_of_redCount t ?_ ?_
    · rw [ht, List.append_assoc, List.getElem?_append_left (by rw [hA]; exact hq),
        List.getElem?_take_of_lt hq]
      exact getElem?_redPos _ m
    · rw [ht, List.append_assoc, List.take_append_of_le_length (by rw [hA]; exact hq.le),
        List.take_take, min_eq_left hq.le]
      exact redCount_take_redPos _ m
  · set m : Fin 2 := ⟨r - j, by omega⟩
    have hq : redPos s.kappa m < s.word.length := by
      rw [StendhalTriple.length_word]; exact redPos_lt _ m
    rw [show x.pos + (s.kappa m : ℕ) + r = p + redPos s.kappa m by
      simp only [redPos, hp, m]; omega]
    refine redPos_eq_of_redCount t ?_ ?_
    · rw [ht, List.append_assoc, List.getElem?_append_right (by omega), hA,
        Nat.add_sub_cancel_left, List.getElem?_append_left hq]
      exact getElem?_redPos _ m
    · rw [ht, List.append_assoc, List.take_append, hA, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left, List.take_append_of_le_length hq.le, redCount_append,
        redCount_take_redPos, redCount_take_pos_add]
      simp only [m]
      omega
  · set m : Fin l := ⟨r - 2, by omega⟩
    have hm := pos_le_kappa x (m := m) (by simp only [m]; omega)
    obtain ⟨d, hd⟩ : ∃ d, redPos x.triple.kappa m = p + d :=
      ⟨redPos x.triple.kappa m - p, by simp only [redPos, hp, m] at *; omega⟩
    rw [show (x.triple.kappa m : ℕ) + Multiset.card g + r = p + (s.word.length + d) by
      rw [StendhalTriple.length_word]; simp only [redPos, hp, m] at *; omega]
    have hC : redCount (W.take (p + d)) = m := hd ▸ redCount_take_redPos _ m
    rw [List.take_add, redCount_append, redCount_take_pos_add] at hC
    have hs : redCount s.word = 2 := by
      simpa [List.take_of_length_le, Finset.filter_true_of_mem, redPos_lt] using
        redCount_take_word s (Multiset.card g + 2)
    refine redPos_eq_of_redCount t ?_ ?_
    · rw [ht, List.append_assoc, List.getElem?_append_right (by omega), hA,
        Nat.add_sub_cancel_left, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_drop, ← hd]
      exact getElem?_redPos _ m
    · rw [ht, List.append_assoc, List.take_append, hA, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left, List.take_length_add_append, redCount_append, redCount_append,
        redCount_take_pos_add, hs]
      simp only [m] at hC ⊢
      omega

/-- The positions of the strands of the box below a cap. -/
theorem blackPos_insertTriple (x : CapPlace lamPlus j ν)
    (s : StendhalTriple (capPair lamPlus j) g) (a : Fin (Multiset.card g))
    {b : Fin (Multiset.card (ν + g))} (hb : (b : ℕ) = x.pos + a) :
    blackPos (insertTriple x s).kappa b = x.pos + j + blackPos s.kappa a := by
  have hA : (x.triple.word.take (x.pos + j)).length = x.pos + j := by
    rw [List.length_take, min_eq_left]
    have := pos_le_card x
    have := j.isLt
    rw [StendhalTriple.length_word]
    omega
  have hq : blackPos s.kappa a < s.word.length := by
    rw [StendhalTriple.length_word]; exact blackPos_lt _ a
  refine blackPos_eq_of_redCount _ (i := s.seq a) ?_ rfl ?_
  · rw [word_insertTriple, List.append_assoc, List.getElem?_append_right (by omega), hA,
      Nat.add_sub_cancel_left, List.getElem?_append_left hq]
    exact getElem?_blackPos _ a
  · rw [word_insertTriple, List.append_assoc, List.take_append, hA,
      List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.take_append_of_le_length hq.le, redCount_append, redCount_take_pos_add,
      redCount_take_blackPos, hb, blackPos]
    omega

/-- A step in the box is a step below the cap. -/
theorem step_insertTriple (x : CapPlace lamPlus j ν)
    {s t : StendhalTriple (capPair lamPlus j) g} {m : Fin 2} (h : s.Step m t) :
    (insertTriple x s).Step ⟨j + m, by omega⟩ (insertTriple x t) := by
  refine ⟨?_, ?_, fun r hr => Fin.ext ?_⟩
  · refine Subtype.ext (List.ofFn_injective ?_)
    rw [show (insertTriple x t).seq = seqOfList (insertList x t.seq) (coe_insertList x t.seq)
      from rfl, ofFn_seqOfList, show (insertTriple x s).seq =
      seqOfList (insertList x s.seq) (coe_insertList x s.seq) from rfl, ofFn_seqOfList, h.1]
  · show insertKappa x t _ = Nat.succ (insertKappa x s _)
    simp only [insertKappa]
    have := m.isLt
    rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
    simp only [Nat.add_sub_cancel_left, Fin.eta, h.2.1]
    omega
  · show insertKappa x t r = insertKappa x s r
    simp only [insertKappa]
    split_ifs with h1 h2
    · rfl
    · rw [h.2.2 ⟨r - j, by omega⟩ fun e => hr (Fin.ext (by
        have := congrArg Fin.val e; simp at this ⊢; omega))]
    · rfl

end Word

variable [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k}

section Generators

variable {n : ℕ} {lam : Fin n → I → ℕ} {ν : Multiset I} {s t : StendhalTriple lam ν}

omit [Fintype I] [DecidableEq I] in
/-- The dots at one arrangement. -/
theorem dotAt_mul_idem_eq (b : Fin (Multiset.card ν)) :
    dotAt Q lam (b : ℕ) * TensorProductAlgebra.idem Q lam s =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam b s) := by
  classical
  rw [dotAt, dif_pos b.isLt, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans ?_
  rw [Finset.sum_eq_single s]
  · rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.dot_mul_idem]
  · intro u _ hu
    rw [← TensorProductAlgebra.mk_idem, ← map_mul, ← StendhalAlgebra.dot_mul_idem, mul_assoc,
      StendhalAlgebra.idem_mul_idem_of_ne Q lam hu, mul_zero, map_zero]
  · simp

omit [Fintype I] [DecidableEq I] in
/-- The crossings at one arrangement. -/
theorem crossAt_mul_idem_eq {b : Fin (Multiset.card ν - 1)} (h : s.Adjacent b) :
    crossAt Q lam (b : ℕ) * TensorProductAlgebra.idem Q lam s =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam b s h) := by
  classical
  rw [crossAt, dif_pos b.isLt, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans ?_
  rw [Finset.sum_eq_single ⟨s, h⟩]
  · rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.cross_mul_idem]
  · rintro ⟨u, hu'⟩ _ hu
    rw [← TensorProductAlgebra.mk_idem, ← map_mul, ← StendhalAlgebra.cross_mul_idem, mul_assoc,
      StendhalAlgebra.idem_mul_idem_of_ne Q lam (fun e => hu (Subtype.ext e)), mul_zero, map_zero]
  · simp

omit [Fintype I] [DecidableEq I] in
/-- The crossings of a red strand between the two arrangements of a step. -/
theorem idem_mul_redAt_mul_idem_eq {m : Fin n} (h : s.Step m t) :
    TensorProductAlgebra.idem Q lam t * redAt Q lam m * TensorProductAlgebra.idem Q lam s =
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) ∧
      TensorProductAlgebra.idem Q lam s * redAt Q lam m * TensorProductAlgebra.idem Q lam t =
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) := by
  classical
  have hup : ∀ {a b c d : StendhalTriple lam ν} (hab : a.Step m b),
      (c ≠ b ∨ d ≠ a) → StendhalAlgebra.idem Q lam c * StendhalAlgebra.up Q lam hab *
        StendhalAlgebra.idem Q lam d = 0 := by
    intro a b c d hab hcd
    rw [← StendhalAlgebra.idem_mul_up_mul_idem Q lam hab]
    rcases hcd with hc | hd
    · rw [← mul_assoc, ← mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q lam hc, zero_mul,
        zero_mul, zero_mul]
    · rw [mul_assoc, mul_assoc (StendhalAlgebra.idem Q lam b * _),
        StendhalAlgebra.idem_mul_idem_of_ne Q lam (Ne.symm hd), mul_zero, mul_zero]
  have hdown : ∀ {a b c d : StendhalTriple lam ν} (hab : a.Step m b),
      (c ≠ a ∨ d ≠ b) → StendhalAlgebra.idem Q lam c * StendhalAlgebra.down Q lam hab *
        StendhalAlgebra.idem Q lam d = 0 := by
    intro a b c d hab hcd
    rw [← StendhalAlgebra.idem_mul_down_mul_idem Q lam hab]
    rcases hcd with hc | hd
    · rw [← mul_assoc, ← mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q lam hc, zero_mul,
        zero_mul, zero_mul]
    · rw [mul_assoc, mul_assoc (StendhalAlgebra.idem Q lam a * _),
        StendhalAlgebra.idem_mul_idem_of_ne Q lam (Ne.symm hd), mul_zero, mul_zero]
  have hne : ∀ {a b : StendhalTriple lam ν}, a.Step m b → ¬b.Step m a := fun hab hba => by
    have := hab.2.1
    have := hba.2.1
    omega
  have hself : ∀ {a b : StendhalTriple lam ν}, a.Step m b → a ≠ b := fun hab e => by
    subst e
    exact hne hab hab
  have hsum : ∀ c d : StendhalTriple lam ν,
      TensorProductAlgebra.idem Q lam c * redAt Q lam m * TensorProductAlgebra.idem Q lam d =
        ∑ u : {u : StendhalTriple lam ν × StendhalTriple lam ν // u.1.Step m u.2},
          TensorProductAlgebra.mk Q lam
            (StendhalAlgebra.idem Q lam c * StendhalAlgebra.up Q lam u.2 *
                StendhalAlgebra.idem Q lam d +
              StendhalAlgebra.idem Q lam c * StendhalAlgebra.down Q lam u.2 *
                StendhalAlgebra.idem Q lam d) := by
    intro c d
    rw [redAt, finsum_eq_sum_of_fintype]
    refine ((congrArg (· * _) (Finset.mul_sum _ _ _)).trans (Finset.sum_mul _ _ _)).trans
      (Finset.sum_congr rfl fun u _ => ?_)
    rw [← TensorProductAlgebra.mk_idem, ← TensorProductAlgebra.mk_idem, ← map_add, ← map_mul,
      ← map_mul, mul_add, add_mul]
  constructor
  · rw [hsum, Finset.sum_eq_single ⟨(s, t), h⟩]
    · rw [hdown h (.inl (hself h).symm), add_zero, StendhalAlgebra.idem_mul_up_mul_idem]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hx
      rw [hup hab, hdown hab, add_zero, map_zero]
      · by_contra hc
        simp only [ne_eq, not_or, not_not] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact hne h hab
      · by_contra hc
        simp only [ne_eq, not_or, not_not] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact hx rfl
    · simp
  · rw [hsum, Finset.sum_eq_single ⟨(s, t), h⟩]
    · rw [hup h (.inl (hself h)), zero_add, StendhalAlgebra.idem_mul_down_mul_idem]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hx
      rw [hup hab, hdown hab, add_zero, map_zero]
      · by_contra hc
        simp only [ne_eq, not_or, not_not] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact hx rfl
      · by_contra hc
        simp only [ne_eq, not_or, not_not] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact hne h hab
    · simp

end Generators

variable (Q) (D : ℕ) (w : List I) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (hg : Finsupp.toMultiset g = capContent C w lamPlus j)

/-- What is killed in the box of the cap, on diagrams of words. -/
def boxRelations (hQ : IsParameterPolynomials C Q) :
    Set (Canon.StendhalAlgebra hQ.toOther (boxLabels lamPlus j) g) :=
  {r | TensorProductAlgebra.flip Q (capPair lamPlus j)
      ((TensorProductAlgebra.otherEquiv hQ (capPair lamPlus j) hg).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ r)) ∈
    Submodule.span (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
      (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :
        Set (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ)))}

omit [Fact (IsParameterPolynomials C Q)] [DecidableEq I] [Fintype I] in
include hν hg in
/-- The contents below the cap. -/
theorem toMultiset_add_capContent :
    Finsupp.toMultiset (μ + g) = ν + capContent C w lamPlus j := by rw [map_add, hν, hg]

/-- A diagram of words below the cap as an element of the algebra at the bottom. -/
def toBelow (hQ : IsParameterPolynomials C Q) :
    Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g) →ₐ[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
  (TensorProductAlgebra.otherEquiv hQ lamPlus
      (toMultiset_add_capContent C w lamPlus j hν hg)).symm.toAlgHom.comp
    (Canon.TensorProductAlgebra.ofStendhal _ _ _)

variable {C Q D w lamPlus j} (hQ : IsParameterPolynomials C Q)

omit [Fact (IsParameterPolynomials C Q)] [DecidableEq I] [Fintype I] in
/-- The value of a diagram of words. -/
theorem toBelow_apply (y : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)) :
    toBelow C Q w lamPlus j hν hg hQ y = TensorProductAlgebra.mk Q lamPlus
      (StendhalAlgebra.ofOther hQ lamPlus (toMultiset_add_capContent C w lamPlus j hν hg) y) :=
  TensorProductAlgebra.ofOther_ofStendhal hQ _ y

omit [Fact (IsParameterPolynomials C Q)] [DecidableEq I] [Fintype I] in
/-- The diagrams that vanish below the cap. -/
theorem toBelow_eq_zero_iff {y : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)} :
    toBelow C Q w lamPlus j hν hg hQ y = 0 ↔ y ∈ violatedPart hQ.toOther lamPlus :=
  map_eq_zero_iff (TensorProductAlgebra.otherEquiv hQ lamPlus
    (toMultiset_add_capContent C w lamPlus j hν hg)).symm (AlgEquiv.injective _)

omit [Fact (IsParameterPolynomials C Q)] [DecidableEq I] [Fintype I] in
/-- Every element below the cap is a diagram of words. -/
theorem toBelow_surjective : Function.Surjective (toBelow C Q w lamPlus j hν hg hQ) :=
  (TensorProductAlgebra.otherEquiv hQ lamPlus
    (toMultiset_add_capContent C w lamPlus j hν hg)).symm.surjective.comp
    (Canon.TensorProductAlgebra.ofStendhal_surjective _ _)

omit [Fintype I] [DecidableEq I] in
/-- The diagrams of words in the box, and their condition. -/
theorem toOther_mem_boxRelations_iff
    (v : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)) :
    StendhalAlgebra.toOther hQ (capPair lamPlus j) hg v ∈ boxRelations C Q D w lamPlus j hg hQ ↔
      TensorProductAlgebra.flip Q (capPair lamPlus j) (TensorProductAlgebra.mk Q _ v) ∈
        Submodule.span (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
          (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :
            Set (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))) := by
  have key : (TensorProductAlgebra.otherEquiv hQ (capPair lamPlus j) hg).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ (StendhalAlgebra.toOther hQ _ hg v)) =
      TensorProductAlgebra.mk Q _ v := by
    rw [AlgEquiv.symm_apply_eq]
    exact (TensorProductAlgebra.toOther_mk hQ hg v).symm
  exact Iff.of_eq (congrArg (fun z => TensorProductAlgebra.flip Q (capPair lamPlus j) z ∈
    Submodule.span (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
      (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :
        Set (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ)))) key)

omit [Fintype I] [DecidableEq I] in
/-- An arrangement with a black strand on the right of the second red end is killed. -/
theorem idem_mul_mem_span_killed {lam mu : I → ℕ} {s : StendhalTriple ![lam, mu] (content C w lam)}
    (hs : (s.kappa 1 : ℕ) < Multiset.card (content C w lam)) (y : Block C Q w lam mu) :
    TensorProductAlgebra.idem Q ![lam, mu] s * y ∈
      Submodule.span (Block C Q w lam mu) (killed C Q D w lam mu : Set (Block C Q w lam mu)) := by
  set S := Submodule.span (Block C Q w lam mu) (killed C Q D w lam mu : Set (Block C Q w lam mu))
  set E := boxIdem C Q w lam mu
  set e := TensorProductAlgebra.idem Q ![lam, mu] s
  have h1 : e * y * (1 - E) ∈ S := S.smul_mem (e * y) (Submodule.subset_span (Or.inl rfl))
  have h2 : ∀ z, e * z * E ∈ S := fun z => by
    have hz : z ∈ ⨆ n, TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu]
        (content C w lam) n := by
      rw [TensorProductAlgebra.iSup_grading]; trivial
    refine Submodule.iSup_induction (motive := fun z => e * z * E ∈ S) _ hz
      (fun n z hz => Submodule.subset_span (Or.inr ⟨s, hs, n, z, hz, rfl⟩))
      ((congrArg (· ∈ S) (show e * 0 * E = 0 by rw [mul_zero, zero_mul])).mpr (zero_mem S))
      fun z z' hz hz' => ?_
    exact (congrArg (· ∈ S) (show e * (z + z') * E = e * z * E + e * z' * E by
      rw [mul_add, add_mul])).mpr (add_mem hz hz')
  exact (congrArg (· ∈ S) (show e * y * (1 - E) + e * y * E = e * y by
    rw [mul_sub, mul_one, sub_add_cancel])).mp (add_mem h1 (h2 y))

omit [Fintype I] [DecidableEq I] in
/-- An arrangement of the box that is not between the red ends is killed. -/
theorem idem_mul_mem_span_killed_of_not_middle {lam mu : I → ℕ}
    {s : StendhalTriple ![lam, mu] (content C w lam)}
    (hs : ¬((s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (content C w lam)))
    (y : Block C Q w lam mu) :
    TensorProductAlgebra.idem Q ![lam, mu] s * y ∈
      Submodule.span (Block C Q w lam mu) (killed C Q D w lam mu : Set (Block C Q w lam mu)) := by
  by_cases h1 : (s.kappa 1 : ℕ) < Multiset.card (content C w lam)
  · exact idem_mul_mem_span_killed h1 y
  have h1' : (s.kappa 1 : ℕ) = Multiset.card (content C w lam) := by
    have := (s.kappa 1).isLt; omega
  have h0 : 0 < (s.kappa 0 : ℕ) := Nat.pos_of_ne_zero fun h => hs ⟨h, h1'⟩
  rw [TensorProductAlgebra.idem_eq_zero_of_isViolated Q _
    ⟨⟨0, by have := (s.kappa 0).isLt; omega⟩, fun m => by
      refine lt_of_lt_of_le h0 ?_
      exact Fin.le_def.1 (s.kappa.monotone (Fin.zero_le m))⟩, zero_mul]
  exact zero_mem _

omit [Fintype I] [DecidableEq I] in
/-- What factors through a black strand at an edge of the box is killed. -/
theorem hasBlackEdges_boxRelations : HasBlackEdges (boxRelations C Q D w lamPlus j hg hQ) := by
  intro r z hz
  obtain ⟨s, rfl⟩ := (tripleEquiv (lam := capPair lamPlus j) hg).surjective z
  obtain ⟨v, rfl⟩ := (StendhalAlgebra.otherEquiv hQ (capPair lamPlus j) hg).surjective r
  show StendhalAlgebra.toOther hQ _ hg v * Canon.StendhalAlgebra.e _ _ (s.toTriple hg) ∈ _
  rw [← StendhalAlgebra.toOther_idem hQ hg, ← map_mul, toOther_mem_boxRelations_iff, map_mul,
    TensorProductAlgebra.mk_idem, TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_idem]
  refine idem_mul_mem_span_killed_of_not_middle (fun h => ?_) _
  rcases hz with ⟨i, hi⟩ | ⟨i, hi⟩
  · obtain ⟨a, ha, -⟩ := exists_of_getElem?_eq_some (s := s) hi
    have := redPos_lt_blackPos s.kappa (a := a) (m := 0) (by omega)
    omega
  · have hlast : Canon.KLR.size g + 2 - 1 = redPos s.kappa 1 := by
      rw [Canon.KLR.size, hg, redPos, h.2]; simp
    rw [tripleEquiv_apply, toTriple_val, hlast, getElem?_redPos] at hi
    simp at hi

variable (x : CapPlace lamPlus j ν)

omit [DecidableEq I] [Fintype I] in
include hν in
/-- The place of a maximum is a gap. -/
theorem isGap_pos_add : (x.triple.toTriple hν).IsGap j (x.pos + j) := by
  refine ⟨?_, redCount_take_pos_add x⟩
  have := pos_le_card x
  have := j.isLt
  rw [Canon.KLR.size, hν]
  omega

omit [DecidableEq I] [Fintype I] in
/-- The arrangement below a cap on words. -/
theorem toTriple_insertTriple (s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j)) :
    (insertTriple x s).toTriple (toMultiset_add_capContent C w lamPlus j hν hg) =
      insertBox (x.triple.toTriple hν) (x.pos + j) (s.toTriple hg) :=
  Canon.Stendhal.Triple.ext (word_insertTriple x s)

omit [Fact (IsParameterPolynomials C Q)] [DecidableEq I] [Fintype I] in
/-- An arrangement of the box in its frame. -/
theorem toBelow_idem (s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j)) :
    toBelow C Q w lamPlus j hν hg hQ
        ((frame lamPlus g (isGap_pos_add hν x)).idem hQ.toOther (s.toTriple hg)) =
      TensorProductAlgebra.idem Q lamPlus (insertTriple x s) := by
  rw [Stendhal.idem_frame, ← toTriple_insertTriple hν hg, toBelow_apply,
    StendhalAlgebra.ofOther_e, tripleEquiv_symm_toTriple, TensorProductAlgebra.mk_idem]

omit [Fact (IsParameterPolynomials C Q)] [DecidableEq I] [Fintype I] in
/-- The placed generators are the generators inserted below the cap. -/
theorem toBelow_hom_gen
    (e : StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)) :
    toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
        (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k e)))) =
      insertGen x e := by
  rcases e with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · show toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
      (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.idem Q _ s))) = _
    rw [StendhalAlgebra.toOther_idem, Placement.hom_e, toBelow_idem]
    rfl
  · show toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
      (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.dot Q _ a s))) = _
    rw [StendhalAlgebra.toOther_dot, map_mul, Placement.hom_e, Placement.hom_x _ _
      (by rw [Canon.KLR.size, hg]; exact blackPos_lt _ a), mul_assoc, Placement.unit_mul_idem,
      map_mul, toBelow_idem, toBelow_apply, StendhalAlgebra.ofOther_x,
      ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.xPos_mul_idem]
    have hb : x.pos + (a : ℕ) < Multiset.card (ν + capContent C w lamPlus j) := by
      have := pos_le_card x
      rw [Multiset.card_add]
      omega
    rw [StendhalAlgebra.xAt_blackPos Q
      (p := (frame lamPlus g (isGap_pos_add hν x)).offset + blackPos s.kappa a) _
      (blackPos_insertTriple x s a (b := ⟨_, hb⟩) rfl),
      ← dotAt_mul_idem_eq]
    rfl
  · show toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
      (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.cross Q _ a s h))) = _
    have hb : x.pos + (a : ℕ) < Multiset.card (ν + capContent C w lamPlus j) - 1 := by
      have := pos_le_card x
      have := a.isLt
      rw [Multiset.card_add]
      omega
    have hlo := blackPos_insertTriple x s (lo a) (b := lo ⟨_, hb⟩) (by simp)
    have hhi := blackPos_insertTriple x s (hi a) (b := hi ⟨_, hb⟩) (by simp; omega)
    have hadj : (insertTriple x s).Adjacent ⟨_, hb⟩ :=
      (adjacent_iff _ _).2 (by
        rw [hlo, hhi, Adjacent.blackPos_hi (show s.Adjacent a from h)]
        omega)
    have hlt := blackPos_lt s.kappa (hi a)
    rw [Adjacent.blackPos_hi h] at hlt
    rw [StendhalAlgebra.toOther_cross, map_mul, Placement.hom_e, Placement.hom_tau _ _
      (by rw [Canon.KLR.size, hg]; exact hlt), mul_assoc, Placement.unit_mul_idem,
      map_mul, toBelow_idem, toBelow_apply, StendhalAlgebra.ofOther_tau,
      ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.tauPos_mul_idem,
      StendhalAlgebra.tauAt_cross Q
        (p := (frame lamPlus g (isGap_pos_add hν x)).offset + blackPos s.kappa (lo a)) hadj hlo,
      ← crossAt_mul_idem_eq hadj]
    rfl
  · show toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
      (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.up Q _ h))) = _
    have h' := step_insertTriple x h
    have hlt := blackPos_lt s.kappa (StendhalTriple.Step.strand h)
    rw [Step.blackPos_strand h] at hlt
    have hpos : redPos (insertTriple x s).kappa ⟨j + m, by omega⟩ =
        x.pos + j + redPos s.kappa m := by
      show insertKappa x s _ + _ = _
      simp only [insertKappa, redPos]
      have := m.isLt
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp only [Nat.add_sub_cancel_left, Fin.eta]
      omega
    rw [StendhalAlgebra.toOther_up, map_mul, Placement.hom_e, Placement.hom_tau _ _
      (by rw [Canon.KLR.size, hg]; exact hlt), mul_assoc, Placement.unit_mul_idem,
      map_mul, toBelow_idem, toBelow_apply, StendhalAlgebra.ofOther_tau,
      ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.tauPos_mul_idem,
      StendhalAlgebra.tauAt_up Q
        (p := (frame lamPlus g (isGap_pos_add hν x)).offset + redPos s.kappa m) h' hpos,
      ← (idem_mul_redAt_mul_idem_eq h').1]
    rfl
  · show toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
      (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.down Q _ h))) = _
    have h' := step_insertTriple x h
    have hlt := blackPos_lt s.kappa (StendhalTriple.Step.strand h)
    rw [Step.blackPos_strand h] at hlt
    have hpos : redPos (insertTriple x s).kappa ⟨j + m, by omega⟩ =
        x.pos + j + redPos s.kappa m := by
      show insertKappa x s _ + _ = _
      simp only [insertKappa, redPos]
      have := m.isLt
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp only [Nat.add_sub_cancel_left, Fin.eta]
      omega
    rw [StendhalAlgebra.toOther_down, map_mul, Placement.hom_e, Placement.hom_tau _ _
      (by rw [Canon.KLR.size, hg]; exact hlt), mul_assoc, Placement.unit_mul_idem,
      map_mul, toBelow_idem, toBelow_apply, StendhalAlgebra.ofOther_tau,
      ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.tauPos_mul_idem,
      StendhalAlgebra.tauAt_down Q
        (p := (frame lamPlus g (isGap_pos_add hν x)).offset + redPos s.kappa m) h' hpos,
      ← (idem_mul_redAt_mul_idem_eq h').2]
    rfl

omit [Fact (IsParameterPolynomials C Q)] [DecidableEq I] [Fintype I] in
/-- A diagram inserted below the cap is placed in the frame, on the arrangements of the frame. -/
theorem insertDiagram_mul_toBelow_unit
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
    insertDiagram x v * toBelow C Q w lamPlus j hν hg hQ
        ((frame lamPlus g (isGap_pos_add hν x)).unit hQ.toOther) =
      toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
        (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.mk Q _ v))) ∧
    Commute (insertDiagram x v) (toBelow C Q w lamPlus j hν hg hQ
        ((frame lamPlus g (isGap_pos_add hν x)).unit hQ.toOther)) := by
  set π := frame lamPlus g (isGap_pos_add hν x)
  induction v using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨?_, by rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _⟩
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, map_smul, Placement.hom_one, map_smul, smul_one_mul]
  | grade1 e =>
    rw [insertDiagram, FreeAlgebra.lift_ι_apply, ← toBelow_hom_gen hν hg hQ x e, Commute,
      SemiconjBy, ← map_mul, ← map_mul, ← Placement.hom_one π, ← map_mul (π.hom _),
      ← map_mul (π.hom _), one_mul, mul_one]
    exact ⟨rfl, rfl⟩
  | mul a b ha hb =>
    refine ⟨?_, by rw [map_mul]; exact ha.2.mul_left hb.2⟩
    have hU : toBelow C Q w lamPlus j hν hg hQ (π.unit hQ.toOther) *
        toBelow C Q w lamPlus j hν hg hQ
          (π.hom hQ.toOther (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.mk Q _ b))) =
        toBelow C Q w lamPlus j hν hg hQ
          (π.hom hQ.toOther (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.mk Q _ b))) := by
      rw [← map_mul, ← Placement.hom_one π, ← map_mul (π.hom _), one_mul]
    rw [map_mul, mul_assoc, hb.1, ← hU, ← mul_assoc, ha.1, ← map_mul, ← map_mul (π.hom _),
      ← map_mul, ← map_mul]
  | add a b ha hb =>
    exact ⟨by simp only [map_add, add_mul, ha.1, hb.1],
      by rw [map_add]; exact ha.2.add_left hb.2⟩

omit [Fact (IsParameterPolynomials C Q)] [DecidableEq I] [Fintype I] in
/-- The arrangements of the frame contain those between the red ends. -/
theorem capIdem_mul_toBelow_unit :
    capIdem C Q w x * toBelow C Q w lamPlus j hν hg hQ
        ((frame lamPlus g (isGap_pos_add hν x)).unit hQ.toOther) = capIdem C Q w x := by
  classical
  rw [capIdem, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [← toBelow_idem hν hg hQ, ← map_mul, Placement.idem_mul_unit]

omit [DecidableEq I] [Fintype I] in
/-- The complement of the frame and of the middle arrangements. -/
theorem one_sub_toBelow_unit_mem :
    1 - toBelow C Q w lamPlus j hν hg hQ
        ((frame lamPlus g (isGap_pos_add hν x)).unit hQ.toOther) ∈ boxKilled C Q D w x := by
  set U := toBelow C Q w lamPlus j hν hg hQ
    ((frame lamPlus g (isGap_pos_add hν x)).unit hQ.toOther) with hU
  have := (boxKilled C Q D w x).smul_mem (op (1 - U))
    (Submodule.subset_span (Set.mem_insert _ _))
  rwa [op_smul_eq_mul, sub_mul 1 (capIdem C Q w x), one_mul, mul_sub, mul_one, hU,
    capIdem_mul_toBelow_unit, sub_self, sub_zero] at this

omit [DecidableEq I] [Fintype I] in
/-- Diagrams of words that are killed in a frame are killed below the maximum. -/
theorem toBelow_mem_boxKilled {y : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)}
    (hy : y ∈ frameKilled hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ)
      (isGap_pos_add hν x)) :
    toBelow C Q w lamPlus j hν hg hQ y ∈ boxKilled C Q D w x := by
  obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add, (toBelow_eq_zero_iff hν hg hQ).2 h₂, add_zero]
  clear hy h₂
  induction h₁ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl | ⟨r, hr, rfl⟩⟩ := hy
    · rw [map_mul, map_sub, map_one, ← op_smul_eq_mul]
      exact Submodule.smul_mem _ _ (one_sub_toBelow_unit_mem hν hg hQ x)
    · obtain ⟨v', rfl⟩ := (StendhalAlgebra.otherEquiv hQ (capPair lamPlus j) hg).surjective r
      obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q _ v'
      rw [map_mul, ← op_smul_eq_mul]
      refine Submodule.smul_mem _ _ ?_
      show toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
        (StendhalAlgebra.toOther hQ _ hg _)) ∈ _
      rw [← (insertDiagram_mul_toBelow_unit hν hg hQ x v).1, ← op_smul_eq_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ ⟨v, (toOther_mem_boxRelations_iff hg hQ _).1 hr, rfl⟩))
  | zero => rw [map_zero]; exact zero_mem _
  | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c y _ h =>
    rw [map_smul, Algebra.smul_def, Algebra.commutes, ← op_smul_eq_mul]
    exact Submodule.smul_mem _ _ h

omit [DecidableEq I] [Fintype I] in
/-- What is killed below the maximum comes from the frame. -/
theorem exists_toBelow_eq_of_mem_boxKilled
    {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : z ∈ boxKilled C Q D w x) :
    ∃ y ∈ frameKilled hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ)
      (isGap_pos_add hν x), toBelow C Q w lamPlus j hν hg hQ y = z := by
  classical
  set π := frame lamPlus g (isGap_pos_add hν x)
  set K := frameKilled hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ)
    (isGap_pos_add hν x)
  have hunit : 1 - π.unit hQ.toOther ∈ K := Stendhal.one_sub_unit_mem _
  have hhom : ∀ r ∈ boxRelations C Q D w lamPlus j hg hQ, π.hom hQ.toOther r ∈ K := fun r hr =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨1, .inr ⟨r, hr, (mul_one _).symm⟩⟩)
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨v, hv, rfl⟩
    · let S : Finset (StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j)) :=
        Finset.univ.filter fun s => ¬((s.kappa 0 : ℕ) = 0 ∧
          (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus j))
      refine ⟨1 - π.unit hQ.toOther + π.hom hQ.toOther (StendhalAlgebra.toOther hQ _ hg
        (∑ s ∈ S, StendhalAlgebra.idem Q _ s)), add_mem hunit (hhom _ ?_), ?_⟩
      · rw [toOther_mem_boxRelations_iff, map_sum, map_sum]
        refine sum_mem fun s hs => ?_
        rw [TensorProductAlgebra.mk_idem, TensorProductAlgebra.flip_idem, ← mul_one
          (TensorProductAlgebra.idem Q (capPair lamPlus j) s)]
        exact idem_mul_mem_span_killed_of_not_middle (Finset.mem_filter.1 hs).2 1
      · have hM : capIdem C Q w x = ∑ s ∈ Sᶜ,
            TensorProductAlgebra.idem Q lamPlus (insertTriple x s) := by
          rw [capIdem, finsum_eq_sum_of_fintype]
          refine (Finset.sum_subtype _ (fun s => ?_)
            (fun s => TensorProductAlgebra.idem Q lamPlus (insertTriple x s))).symm
          simp [S]
        have hU : toBelow C Q w lamPlus j hν hg hQ (π.unit hQ.toOther) =
            ∑ s, TensorProductAlgebra.idem Q lamPlus (insertTriple x s) := by
          rw [← Placement.sum_idem, map_sum,
            ← (tripleEquiv (lam := capPair lamPlus j) hg).sum_comp]
          exact Finset.sum_congr rfl fun s _ => toBelow_idem hν hg hQ x s
        rw [map_add, map_sub, map_one, map_sum, map_sum, map_sum, hU, hM,
          ← Finset.sum_add_sum_compl S]
        simp only [StendhalAlgebra.toOther_idem, Placement.hom_e, π, toBelow_idem]
        abel
    · obtain ⟨a, ha⟩ := toBelow_surjective hν hg hQ (insertDiagram x v)
      refine ⟨π.hom hQ.toOther (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.mk Q _ v)) +
        (1 - π.unit hQ.toOther) * a, add_mem (hhom _ ((toOther_mem_boxRelations_iff hg hQ _).2 hv))
        (Stendhal.mul_mem_frameKilled_right hunit a), ?_⟩
      rw [map_add, map_mul, map_sub, map_one, ha, sub_mul, one_mul,
        ← (insertDiagram_mul_toBelow_unit hν hg hQ x v).1,
        ← (insertDiagram_mul_toBelow_unit hν hg hQ x v).2.eq]
      abel
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add z z' _ _ h h' =>
    obtain ⟨⟨y, hy, rfl⟩, ⟨y', hy', rfl⟩⟩ := And.intro h h'
    exact ⟨y + y', add_mem hy hy', map_add _ _ _⟩
  | smul c z _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨a, ha⟩ := toBelow_surjective hν hg hQ (unop c)
    exact ⟨y * a, Stendhal.mul_mem_frameKilled_right hy a,
      by rw [map_mul, ha, MulOpposite.smul_eq_mul_unop]⟩

omit [DecidableEq I] [Fintype I] in
/-- What is killed in the frame at the maximum is what the box kills below the maximum. -/
theorem mem_frameKilled_iff (y : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)) :
    y ∈ frameKilled hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ)
        (isGap_pos_add hν x) ↔
      toBelow C Q w lamPlus j hν hg hQ y ∈ boxKilled C Q D w x := by
  refine ⟨toBelow_mem_boxKilled hν hg hQ x, fun h => ?_⟩
  obtain ⟨y', hy', he⟩ := exists_toBelow_eq_of_mem_boxKilled hν hg hQ x h
  have : y - y' ∈ violatedPart hQ.toOther lamPlus :=
    (toBelow_eq_zero_iff hν hg hQ).1 (by rw [map_sub, he, sub_self])
  simpa using add_mem hy' (Submodule.mem_sup_right this)

end FloerLinks.Webster

end
