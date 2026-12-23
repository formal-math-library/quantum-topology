import Canon.KLR.StrandAddition
import Canon.Lemmas.KLR.StrandAddition

/-!
# Tests for the homomorphism that adds a black strand

Tests for `KLR.TensorProductAlgebra.addStrand`: the triple of a diagram with the new strand,
the values on the idempotents, the dots, the crossings and the unit, the degrees, and the case
of one red strand, where the map is unital on the block without black strands (the unit map
`k → k[y]/(y²)` for a red strand of weight two) and is not unital on the block of one black
strand with another label.
-/

namespace KLR.StrandAdditionTest

open KLRAlgebra (Seq lo hi posLeft crossLeft)

universe u v

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-! ### The triple with the new strand -/

/-- In the triple `s.addStrand j` the old black strands keep their labels, the last black strand
has the label `j`, and each red strand has as many black strands on its left as in `s`: the new
strand is on the right of all strands. -/
theorem addStrand_seq_and_kappa (j : I) (s : StendhalTriple lam ν) :
    (∀ a, (s.addStrand j).seq (posLeft ν {j} a) = s.seq a) ∧
      (∀ a : Fin (Multiset.card (ν + {j})), (a : ℕ) = Multiset.card ν →
        (s.addStrand j).seq a = j) ∧
      ∀ m, ((s.addStrand j).kappa m : ℕ) = s.kappa m :=
  ⟨StendhalTriple.addStrand_seq_posLeft j s, StendhalTriple.addStrand_seq_last j s,
    StendhalTriple.addStrand_kappa j s⟩

/-- Different triples stay different. -/
theorem addStrand_injective (j : I) :
    Function.Injective
      (StendhalTriple.addStrand j : StendhalTriple lam ν → StendhalTriple lam (ν + {j})) :=
  StendhalTriple.addStrand_injective j

/-- With at least one red strand, the triple with the new strand is violated exactly when the
old one is. -/
theorem addStrand_isViolated_iff {lam : Fin (l + 1) → I → ℕ} (j : I)
    (s : StendhalTriple lam ν) :
    (s.addStrand j).IsViolated ↔ s.IsViolated :=
  StendhalTriple.addStrand_isViolated_iff j s

/-- Without red strands this fails: the triple without strands is not violated, but the new
strand is then the leftmost strand. -/
theorem addStrand_isViolated_of_no_strands {lam : Fin 0 → I → ℕ} (j : I)
    (s : StendhalTriple lam (0 : Multiset I)) :
    ¬ s.IsViolated ∧ (s.addStrand j).IsViolated :=
  ⟨StendhalTriple.not_isViolated_zero s, ⟨⟨0, Nat.zero_lt_one⟩, fun m => m.elim0⟩⟩

/-- A triple in which some red strand has all black strands on its left, the last one
included, is not of the form `s.addStrand j`. -/
theorem addStrand_ne_of_kappa (j : I) (s : StendhalTriple lam ν) (t : StendhalTriple lam (ν + {j}))
    (m : Fin l) (h : (t.kappa m : ℕ) = Multiset.card ν + 1) : s.addStrand j ≠ t := by
  rintro rfl
  have h1 := (s.kappa m).isLt
  rw [StendhalTriple.addStrand_kappa] at h
  omega

/-! ### Values on the generators and on the unit -/

section Values

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin l → I → ℕ) (j : I)

/-- The idempotent `e(i, κ)` goes to `e(ij, κ)`. -/
theorem addStrand_idem (s : StendhalTriple lam ν) :
    TensorProductAlgebra.addStrand Q lam ν j (TensorProductAlgebra.idem Q lam s) =
      TensorProductAlgebra.idem Q lam (s.addStrand j) :=
  TensorProductAlgebra.addStrand_idem Q lam j s

/-- The image of `e(i, κ)` is the idempotent of a triple in which the old strands keep their
labels, the last strand has the label `j`, and the red strands have the same black strands on
their left. -/
theorem exists_addStrand_idem (s : StendhalTriple lam ν) :
    ∃ t : StendhalTriple lam (ν + {j}),
      TensorProductAlgebra.addStrand Q lam ν j (TensorProductAlgebra.idem Q lam s) =
        TensorProductAlgebra.idem Q lam t ∧
      (∀ a, t.seq (posLeft ν {j} a) = s.seq a) ∧
      (∀ a : Fin (Multiset.card (ν + {j})), (a : ℕ) = Multiset.card ν → t.seq a = j) ∧
      ∀ m, (t.kappa m : ℕ) = s.kappa m :=
  ⟨s.addStrand j, TensorProductAlgebra.addStrand_idem Q lam j s,
    StendhalTriple.addStrand_seq_posLeft j s, StendhalTriple.addStrand_seq_last j s,
    StendhalTriple.addStrand_kappa j s⟩

/-- A dot on the black strand `a` goes to the dot on the same strand. -/
theorem addStrand_mk_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    TensorProductAlgebra.addStrand Q lam ν j
        (TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s)) =
      TensorProductAlgebra.mk Q lam
        (StendhalAlgebra.dot Q lam (posLeft ν {j} a) (s.addStrand j)) :=
  TensorProductAlgebra.addStrand_mk_dot Q lam j a s

/-- A crossing of two neighbouring black strands goes to the crossing of the same strands. -/
theorem addStrand_mk_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    TensorProductAlgebra.addStrand Q lam ν j
        (TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a s h)) =
      TensorProductAlgebra.mk Q lam
        (StendhalAlgebra.cross Q lam (crossLeft ν {j} a) (s.addStrand j) (h.addStrand j)) :=
  TensorProductAlgebra.addStrand_mk_cross Q lam j a s h

/-- The two crossings of a black strand with a red strand go to the crossings of the same
strands. -/
theorem addStrand_mk_up_and_down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    TensorProductAlgebra.addStrand Q lam ν j
        (TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h)) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam (h.addStrand j)) ∧
    TensorProductAlgebra.addStrand Q lam ν j
        (TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h)) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam (h.addStrand j)) :=
  ⟨TensorProductAlgebra.addStrand_mk_up Q lam j h,
    TensorProductAlgebra.addStrand_mk_down Q lam j h⟩

/-- The strand that crosses the red strand is the same strand as before. -/
theorem addStrand_step_strand {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    (h.addStrand j).strand = posLeft ν {j} h.strand :=
  h.addStrand_strand j

/-- The unit goes to the sum of the idempotents `e(ij, κ)` over all triples `(i, κ)`. -/
theorem addStrand_one :
    TensorProductAlgebra.addStrand Q lam ν j 1 =
      ∑ s : StendhalTriple lam ν, TensorProductAlgebra.idem Q lam (s.addStrand j) :=
  TensorProductAlgebra.addStrand_one Q lam j

/-- Adding a strand keeps the degrees. -/
theorem addStrand_mem_grading (c : I → I → ℤ) (d : I → ℤ)
    {x : TensorProductAlgebra Q lam ν} {n : ℤ}
    (hx : x ∈ TensorProductAlgebra.grading c d Q lam ν n) :
    TensorProductAlgebra.addStrand Q lam ν j x ∈
      TensorProductAlgebra.grading c d Q lam (ν + {j}) n :=
  TensorProductAlgebra.addStrand_mem_grading Q lam j c d hx

end Values

/-! ### One red strand -/

section OneRed

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 1 → I → ℕ) (j : I)

/-- For one red strand and no black strands the map is unital: in the only triple with one
black strand that is not violated, the black strand is on the right of the red strand. -/
theorem addStrand_zero_one :
    TensorProductAlgebra.addStrand Q lam (0 : Multiset I) j 1 = 1 :=
  TensorProductAlgebra.addStrand_zero_one Q j lam

/-- For a red strand of weight two, the map from the block without black strands, which is
`k`, to the block of one black strand, which maps to the dual numbers `k[y]/(y²)` with the dot
going to `y`, is the unit map: a scalar goes to the same scalar. -/
theorem dualRep_addStrand_algebraMap (hlam : lam 0 j = 2) (r : k) :
    TensorProductAlgebra.dualRep Q lam j hlam
        (TensorProductAlgebra.addStrand Q lam (0 : Multiset I) j
          (algebraMap k (TensorProductAlgebra Q lam (0 : Multiset I)) r)) =
      algebraMap k (DualNumber k) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul,
    TensorProductAlgebra.addStrand_zero_one Q j lam]
  refine (map_smul _ r 1).trans ?_
  change r • TensorProductAlgebra.dualRep Q lam j hlam
    (1 : TensorProductAlgebra Q lam ({j} : Multiset I)) = _
  rw [map_one, Algebra.algebraMap_eq_smul_one]

/-- The map is not unital in general: for one red strand whose weight is not zero on two
different labels `i`, `j`, and `Q = 1` off the diagonal, the unit of the block of one black
strand with label `i` does not go to the unit, since the idempotent of the sequence `ji` is
not zero. -/
theorem addStrand_one_ne_one [Nontrivial k] {i : I} (hij : i ≠ j)
    (hQ : ∀ a b, a ≠ b → Q a b = 1) (hlami : lam 0 i ≠ 0) (hlamj : lam 0 j ≠ 0) :
    TensorProductAlgebra.addStrand Q lam ({i} : Multiset I) j 1 ≠ 1 :=
  TensorProductAlgebra.addStrand_one_ne_one Q j lam hij hQ hlami hlamj

end OneRed

end KLR.StrandAdditionTest
