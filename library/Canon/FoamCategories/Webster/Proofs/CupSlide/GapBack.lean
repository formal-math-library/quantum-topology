/-
The gap of a cup moves back past a black strand.
-/
import Canon.FoamCategories.Webster.Proofs.CupStack.GapClass

/-!
# The gap of a cup moves back

A black strand on the left of the gap of a cup passes under it by the crossings of the positions
of the box, taken in the reversed order, up to the scalar of that strand. The scalar is a unit, so
the class at the gap before the strand is a multiple of the class at the gap after it.

## Main results

* `FloerLinks.Webster.capTensor_moveBack_mem`: the maximum moves back past a black strand.
* `FloerLinks.Webster.gapClass_moveBack`: the same on classes.
* `FloerLinks.Webster.gapClass_eq_moveBack_smul`: the class at the gap before the strand.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open KLRAlgebra (Seq)
open Canon.Stendhal (redCount redCount_append)
open FloerLinks.Webster.Stendhal (slide)
open scoped TensorProduct

variable {I : Type u}

/-- Exchanges of neighbours in a list of positions are undone by those in the reversed list. -/
theorem foldr_swapAt_reverse (rs : List ℕ) (U : List (Option I)) :
    rs.foldr (fun r V => Canon.KLR.swapAt V r)
      (rs.reverse.foldr (fun r V => Canon.KLR.swapAt V r) U) = U := by
  induction rs generalizing U with
  | nil => rfl
  | cons r rs ih =>
    rw [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_cons, List.foldr_nil, ih,
      Canon.KLR.swapAt_swapAt]

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ}
  {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

omit [Fintype I] [DecidableEq I] in
/-- The crossings that take a strand back over a box keep the middle arrangements at the gaps. -/
theorem gapIdem_succ_mul_crossList {g : Multiset I} {n : ℕ} {lam : Fin n → I → ℕ}
    {W : List (Option I)} {P : ℕ} (hP : P + 1 ≤ W.length) :
    gapIdem (ν := ν) Q lam g W (P + 1) *
        crossList Q lam ((List.range (Multiset.card g + 2)).map (P + ·)) =
      crossList Q lam ((List.range (Multiset.card g + 2)).map (P + ·)) *
        gapIdem Q lam g W P := by
  classical
  simp only [gapIdem_eq_sum]
  refine (Finset.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun L _ => ?_).trans
    (Finset.mul_sum _ _ _).symm)
  have h := foldr_swapAt_insertWord hP (N := Multiset.card g) (X := boxWord (List.ofFn L.1))
    (by simp)
  rw [← idemWord_foldr_mul_crossList, ← h, List.map_reverse, foldr_swapAt_reverse]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A slide below a cap is the list of the crossings of its positions. -/
theorem toBelow_slide {μ g : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w lamPlus j) (hQ : IsParameterPolynomials C Q)
    (a n : ℕ) :
    toBelow C Q w lamPlus j hν hg hQ (slide _ lamPlus (μ + g) a n) =
      crossList Q lamPlus ((List.range n).map (a + ·)) := by
  induction n with
  | zero => rw [slide, map_one]; rfl
  | succ n ih =>
    rw [slide, map_mul, ih, toBelow_apply, StendhalAlgebra.ofOther_tau, crossList, crossList,
      List.range_succ, List.map_append, List.map_append, List.prod_append]
    simp [crossPos]

omit [Fintype I] in
/-- The maximum moves back past the black strand on its left. -/
theorem capTensor_moveBack_mem {x y : CapPlace lamPlus j ν} (ht : x.triple = y.triple)
    {b : Fin (Multiset.card ν)} (hp : x.Passes y b) :
    capTensor C Q w 1 y (crossList Q lamPlus
        ((List.range (Multiset.card (capContent C w lamPlus j) + 2)).map (x.pos + j + ·))) -
      capScalar C Q w lamPlus j (y.triple.seq b) • capTensor C Q w 1 x 1 ∈
        capRelations C Q D w lamPlus j ν := by
  classical
  have hQ : IsParameterPolynomials C Q := Fact.out
  set g := Multiset.toFinsupp (capContent C w lamPlus j)
  have hg : Finsupp.toMultiset g = capContent C w lamPlus j := Multiset.toFinsupp_toMultiset _
  set μ := Multiset.toFinsupp ν
  have hν : Finsupp.toMultiset μ = ν := Multiset.toFinsupp_toMultiset _
  have h := mem_capRelations D
    (IsCapRelation.fromLeft (C := C) (Q := Q) (w := w) y x b ht hp 1)
  rw [map_one, map_one, one_mul] at h
  convert h using 1
  suffices e : capIdem C Q w y * crossList Q lamPlus
      ((List.range (Multiset.card (capContent C w lamPlus j) + 2)).map (x.pos + j + ·)) =
        capIdem C Q w y * chainFromLeft C Q w x by
    simp only [capTensor]
    rw [e, chainFromLeft]
  rw [capIdem_mul_chainFromLeft hν hg hQ ht hp, toBelow_slide, Canon.KLR.size, hg,
    ← gapIdem_eq_capIdem, ← gapIdem_eq_capIdem, ← ht,
    show y.pos + j = x.pos + j + 1 by have := hp.1; have := hp.2; omega,
    gapIdem_succ_mul_crossList]
  have := pos_le_card y
  have := hp.1; have := hp.2; have := j.isLt
  rw [StendhalTriple.length_word]
  omega

omit [Fintype I] in
/-- **The gap moves back past a black strand** by the crossings of the positions of the box in the
reversed order, up to the scalar of the strand. -/
theorem gapClass_moveBack {t : StendhalTriple (lamPlus ∘ gapSkip j) ν} {P : ℕ} {i : I}
    (hi : t.word[P]? = some (some i)) (hr : redCount (t.word.take P) = j) :
    op (algebraMap k (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        (capScalar C Q w lamPlus j i)) • gapClass C Q D w lamPlus j t P =
      op (crossList (ν := ν + capContent C w lamPlus j) Q lamPlus
          ((List.range (Multiset.card (capContent C w lamPlus j) + 2)).map (P + ·))) •
        gapClass C Q D w lamPlus j t (P + 1) := by
  have hlt : P < t.word.length := (List.getElem?_eq_some_iff.1 hi).1
  have hr' : redCount (t.word.take (P + 1)) = j := by
    rw [List.take_add_one, hi, redCount_append, hr]
    simp
  obtain ⟨x, rfl, rfl⟩ := exists_capPlace t (P := P) (by simp at hlt; omega) hr
  obtain ⟨y, hy, hy'⟩ := exists_capPlace (lamPlus := lamPlus) (j := j) x.triple
    (P := x.pos + j + 1) (by simpa using hlt) hr'
  have hypos : y.pos = x.pos + 1 := by omega
  have hlt' : x.pos < Multiset.card ν := by have := pos_le_card y; omega
  obtain rfl : y.triple.seq ⟨x.pos, hlt'⟩ = i := by
    have hb : blackPos x.triple.kappa ⟨x.pos, hlt'⟩ = x.pos + j :=
      blackPos_eq_add (c := j) _ (Nat.le_of_lt_succ j.isLt) (fun r hr => kappa_le_pos x hr)
        fun r hr => by
          have := pos_le_kappa y hr
          rw [hy] at this
          simp only
          omega
    rw [← hb, getElem?_blackPos, Option.some.injEq, Option.some.injEq] at hi
    rw [hy, hi]
  conv_rhs => rw [← hy', ← hy, op_smul_gapClass]
  rw [op_smul_gapClass]
  refine (congrArg capClassOf ?_).trans ((Submodule.Quotient.eq _).2
    (capTensor_moveBack_mem (D := D) (C := C) (Q := Q) (w := w) hy.symm
      (b := ⟨x.pos, hlt'⟩) ⟨rfl, hypos⟩)).symm
  rw [Algebra.algebraMap_eq_smul_one, capTensor_smul]

omit [Fintype I] in
/-- The class at the gap before a black strand is a multiple of the class at the gap after it. -/
theorem gapClass_eq_moveBack_smul {t : StendhalTriple (lamPlus ∘ gapSkip j) ν} {P : ℕ} {i : I}
    (hi : t.word[P]? = some (some i)) (hr : redCount (t.word.take P) = j) :
    gapClass C Q D w lamPlus j t P =
      op ((capScalar C Q w lamPlus j i)⁻¹ •
          crossList (ν := ν + capContent C w lamPlus j) Q lamPlus
            ((List.range (Multiset.card (capContent C w lamPlus j) + 2)).map (P + ·))) •
        gapClass C Q D w lamPlus j t (P + 1) := by
  rw [Algebra.smul_def, Algebra.commutes, op_mul, mul_smul, ← gapClass_moveBack hi hr, smul_smul,
    ← op_mul, ← map_mul, mul_inv_cancel₀ (capScalar_ne_zero i), map_one, op_one, one_smul]

end FloerLinks.Webster

end
