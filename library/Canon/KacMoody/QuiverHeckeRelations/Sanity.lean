/-
Tests for the `R(ν)`-relations of Khovanov and Lauda.
-/
import Canon.KacMoody.QuiverHeckeRelations
import Canon.KacMoody.Grading
import Canon.Lemmas.Bicategory.PresentedMonomial
import Canon.Lemmas.KacMoody.Half
import Canon.Lemmas.KacMoody.StandardDatum
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests for the `R(ν)`-relations

* The common relations: every `R(ν)`-relation is one of the relations `KacMoody.coreRel` for the
  matrix `KacMoody.standardDatum` of the Cartan datum, and conversely every common relation that
  starts at two strands of different colours, or at three strands not all of one colour, is an
  `R(ν)`-relation. So the 2-categories `KacMoody.U` and `KacMoody.A` for this matrix satisfy
  them.
* Degrees: the relations are homogeneous when a dot on `E_i` has degree `i · i` and a crossing
  of `E_i` and `E_j` has degree `-(i · j)`, and the double-crossing relation on `E_i E_j` has
  degree `-2 (i · j)`.
* Values in the types `A₃` and `B₂`: the double crossing is the identity for orthogonal colours,
  a dot on each strand for adjacent colours of type `A`, and two dots on the short strand plus
  one on the long strand in type `B₂`; the correction of the triple crossing is the identity in
  type `A` and a dot on the first or on the third strand in type `B₂`.
* What is not a relation: nothing on two strands of one colour; for adjacent colours the double
  crossing is not set equal to the identity; in type `B₂` the exponents are not exchanged; a dot
  does not keep its position through a crossing; for adjacent colours of type `A` the two triple
  crossings are not set equal, nor do they differ by minus the identity; in type `B₂` they do
  not differ by the identity.
* Rouquier's category `B` of quiver Hecke algebras (`KacMoody.B`): rewritten in its dots and
  crossings the relations hold in `B` for the matrix of the Cartan datum, whereas the
  double-crossing relation of orthogonal colours fails in `B` of type `A₂`.
-/

namespace KacMoody

universe u v w w'

open PresentedBicategory CategoryTheory QuantumGroup

variable {I : Type u} {X : Type v} [AddCommGroup X] {Ex : Type w'} (k : Type w) [CommRing k]

section Common

variable (α : I → X) (C : CartanDatum I)

/-- Every `R(ν)`-relation is one of the common relations of the Kac–Moody 2-categories for the
matrix `Q` of Khovanov and Lauda. -/
theorem klrRel_subset_coreRel (lam : X) (x y : List (Letter I)) :
    (klrRel k α C lam x y : Set (PreCell k (Letter I) (Gen I X Ex))) ⊆
      coreRel k α (standardDatum k C) lam x y := by
  rintro ρ (⟨i, j, hij, h0, rfl, rfl, rfl⟩ | ⟨i, j, hij, h0, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, h0, rfl, rfl, rfl⟩)
  · refine Or.inl ⟨i, j, rfl, rfl, ?_⟩
    rw [standardDatum_of_pairing_eq_zero C k hij.symm ((C.symm j i).trans h0),
      KLRAlgebra.evalTwo_one]
  · refine Or.inl ⟨i, j, rfl, rfl, ?_⟩
    rw [standardDatum_of_pairing_ne_zero C k hij.symm fun e => h0 ((C.symm i j).trans e),
      evalTwo_pow_add_pow]
    exact congrArg _ (add_comm _ _)
  · exact Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))
  · rcases hil with hil | ⟨rfl, h0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, hil, rfl, rfl, rfl⟩)))))
    · have hij : i ≠ j := by
        rintro rfl
        rw [pairing_eq_zero_iff_cartan, C.cartan_diag] at h0
        exact absurd h0 (by decide)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, ?_⟩))))))
      rw [standardDatum_of_pairing_eq_zero C k hij h0, KLRAlgebra.divDiff_one, sub_zero]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, ?_⟩))))))
    rw [standardDatum_of_pairing_ne_zero C k hij h0, divDiff_pow_add_pow]

/-- Conversely, a common relation for the matrix `Q` of Khovanov and Lauda that starts at two
strands of different colours is an `R(ν)`-relation. -/
theorem coreRel_two_strands_subset_klrRel {i j : I} (hij : i ≠ j) (lam : X)
    (y : List (Letter I)) :
    (coreRel k α (standardDatum k C) lam [(1, i), (1, j)] y :
        Set (PreCell k (Letter I) (Gen I X Ex))) ⊆
      klrRel k α C lam [(1, i), (1, j)] y := by
  rintro ρ (⟨i', j', hx, rfl, rfl⟩ | ⟨i', j', hij', hx, rfl, rfl⟩ | ⟨i', j', hij', hx, rfl, rfl⟩ |
    ⟨i', hx, -, -⟩ | ⟨i', hx, -, -⟩ | ⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, hx, -, -⟩ | ⟨_, hx, -, -⟩ |
    ⟨_, hx, -, -⟩)
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by simpa using hx
    by_cases h0 : C.pairing i j = 0
    · refine Or.inl ⟨i, j, hij, h0, rfl, rfl, ?_⟩
      rw [standardDatum_of_pairing_eq_zero C k hij.symm ((C.symm j i).trans h0),
        KLRAlgebra.evalTwo_one]
    · refine Or.inr (Or.inl ⟨i, j, hij, h0, rfl, rfl, ?_⟩)
      rw [standardDatum_of_pairing_ne_zero C k hij.symm fun e => h0 ((C.symm i j).trans e),
        evalTwo_pow_add_pow]
      exact congrArg _ (add_comm _ _)
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by simpa using hx
    exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by simpa using hx
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = i' := by simpa using hx
    exact absurd rfl hij
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = i' := by simpa using hx
    exact absurd rfl hij
  · simp at hx
  · simp at hx
  · simp at hx
  · simp at hx

/-- Conversely, a common relation for the matrix `Q` of Khovanov and Lauda that starts at three
strands not all of one colour is an `R(ν)`-relation. -/
theorem coreRel_three_strands_subset_klrRel {i j l : I} (hijl : ¬(i = j ∧ j = l)) (lam : X)
    (y : List (Letter I)) :
    (coreRel k α (standardDatum k C) lam [(1, i), (1, j), (1, l)] y :
        Set (PreCell k (Letter I) (Gen I X Ex))) ⊆
      klrRel k α C lam [(1, i), (1, j), (1, l)] y := by
  rintro ρ (⟨_, _, hx, -, -⟩ | ⟨_, _, _, hx, -, -⟩ | ⟨_, _, _, hx, -, -⟩ | ⟨_, hx, -, -⟩ |
    ⟨_, hx, -, -⟩ | ⟨i', j', l', hil, hx, rfl, rfl⟩ | ⟨i', j', hx, rfl, rfl⟩ | ⟨_, hx, -, -⟩ |
    ⟨_, hx, -, -⟩)
  · simp at hx
  · simp at hx
  · simp at hx
  · simp at hx
  · simp at hx
  · obtain ⟨rfl, rfl, rfl⟩ : i = i' ∧ j = j' ∧ l = l' := by simpa using hx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, Or.inl hil, rfl, rfl, rfl⟩))))
  · obtain ⟨rfl, rfl, rfl⟩ : i = i' ∧ j = j' ∧ i' = l := by
      simpa [and_assoc, eq_comm] using hx
    have hij : i ≠ j := fun e => hijl ⟨e, e.symm⟩
    by_cases h0 : C.pairing i j = 0
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, j, i, Or.inr ⟨rfl, h0⟩, rfl, rfl, ?_⟩))))
      rw [standardDatum_of_pairing_eq_zero C k hij h0, KLRAlgebra.divDiff_one, sub_zero]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, h0, rfl, rfl, ?_⟩))))
      rw [standardDatum_of_pairing_ne_zero C k hij h0, divDiff_pow_add_pow]
  · simp at hx
  · simp at hx

/-- The `R(ν)`-relations hold in the 2-category `U` of Khovanov and Lauda for the matrix `Q` of
the Cartan datum, for all simple coroots and bubble parameters: every relator between the words
of two 1-morphisms is a span of diagrams between them, and its class, a 2-morphism of `U`, is
zero. -/
theorem klrRel_eq_zero_in_U (h : I → X →+ ℤ) (c : X → I → kˣ)
    [Fact (IsBubbleCompatible α h (standardDatum k C) c)]
    {a b : U k α h (standardDatum k C) c} (f g : a ⟶ b)
    (ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))) (hρ : ρ ∈ klrRel k α C a.as f.1 g.1) :
    ∃ hm : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        a.as f.1 g.1, cell f g ρ hm = (0 : f ⟶ g) := by
  have hc := klrRel_subset_coreRel k α C a.as f.1 g.1 hρ
  have hm := coreRel_subset_cells (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
    (standardDatum k C) a.as f.1 g.1 hc
  exact ⟨hm, cell_eq_zero_iff.2 (mem_ideal_of_mem (Or.inl hc) hm)⟩

/-- The `R(ν)`-relations hold in Rouquier's 2-Kac–Moody algebra `A` for the matrix `Q` of the
Cartan datum: the class of every relator between the words of two 1-morphisms is zero. -/
theorem klrRel_eq_zero_in_A (h : I → X →+ ℤ)
    {a b : A k α h (standardDatum k C)} (f g : a ⟶ b)
    (ρ : PreCell k (Letter I) (Gen I X (InvGen h))) (hρ : ρ ∈ klrRel k α C a.as f.1 g.1) :
    ∃ hm : ρ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as f.1 g.1, cell f g ρ hm = (0 : f ⟶ g) := by
  have hc := klrRel_subset_coreRel k α C a.as f.1 g.1 hρ
  have hm := coreRel_subset_cells (regEx := invReg h) (domEx := invDom h) (codEx := invCod h)
    (standardDatum k C) a.as f.1 g.1 hc
  exact ⟨hm, cell_eq_zero_iff.2 (mem_ideal_of_mem (Or.inl hc) hm)⟩

end Common

section Degrees

variable (α : I → X) (C : CartanDatum I)

/-- The double-crossing relations on `E_i E_j` are homogeneous of degree `-2 (i · j)`, when a dot
on `E_i` has degree `i · i` and a crossing of `E_i` and `E_j` has degree `-(i · j)`. -/
theorem klrRel_double_crossing_mem_homogeneousPart (h : I → X →+ ℤ) (exDeg : Ex → ℤ) (lam : X)
    (i j : I) {ρ : PreCell k (Letter I) (Gen I X Ex)}
    (hρ : ρ ∈ klrRel k α C lam [(1, i), (1, j)] [(1, i), (1, j)]) :
    ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) (-(2 * C.pairing i j)) := by
  have hcc : ∀ i j : I, gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] ∈
      PreCell.homogeneousPart k (Gen.deg C h exDeg) (-(2 * C.pairing i j)) := fun i j =>
    mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (gen_cross_mem_homogeneousPart C h exDeg lam [] i j [])
      (gen_cross_mem_homogeneousPart C h exDeg lam [] j i []))
      (by have := C.symm i j; simp only [CartanDatum.pairing]; linarith)
  rcases hρ with ⟨i', j', hij, h0, hx, -, rfl⟩ | ⟨i', j', hij, h0, hx, -, rfl⟩ |
    ⟨i', j', hij, hx, hy, -⟩ | ⟨i', j', hij, hx, hy, -⟩ | ⟨_, _, _, _, hx, -, -⟩ |
    ⟨_, _, _, _, hx, -, -⟩
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by simpa using hx
    refine sub_mem (hcc i j) ?_
    rw [h0, mul_zero, neg_zero]
    exact one_mem_homogeneousPart
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by simpa using hx
    refine sub_mem (hcc i j) (add_mem ?_ ?_)
    · refine mem_homogeneousPart_of_eq (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h exDeg lam [] i [(1, j)]) _) ?_
      rw [natCast_toNat_neg_cartan C hij, CartanDatum.pairing]
      ring
    · refine mem_homogeneousPart_of_eq (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h exDeg lam [(1, i)] j []) _) ?_
      rw [natCast_toNat_neg_cartan C (Ne.symm hij), CartanDatum.pairing]
      have := C.symm i j
      linarith
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by simpa using hx
    exact absurd (by simpa using hy : i = j ∧ j = i).1 hij
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by simpa using hx
    exact absurd (by simpa using hy : i = j ∧ j = i).1 hij
  · simp at hx
  · simp at hx

/-- Every `R(ν)`-relation is homogeneous for the degrees of Khovanov and Lauda: a dot on `E_i`
has degree `i · i` and a crossing of `E_i` and `E_j` has degree `-(i · j)`. -/
theorem klrRel_homogeneous (h : I → X →+ ℤ) (exDeg : Ex → ℤ) (lam : X) (x y : List (Letter I))
    {ρ : PreCell k (Letter I) (Gen I X Ex)} (hρ : ρ ∈ klrRel k α C lam x y) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n := by
  rcases hρ with ⟨i, j, hij, h0, rfl, rfl, rfl⟩ | ⟨i, j, hij, h0, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, h0, rfl, rfl, rfl⟩
  · exact ⟨_, klrRel_double_crossing_mem_homogeneousPart k α C h exDeg lam i j
      (Or.inl ⟨i, j, hij, h0, rfl, rfl, rfl⟩)⟩
  · exact ⟨_, klrRel_double_crossing_mem_homogeneousPart k α C h exDeg lam i j
      (Or.inr (Or.inl ⟨i, j, hij, h0, rfl, rfl, rfl⟩))⟩
  · exact ⟨_, sub_mem (mul_mem_homogeneousPart
      (gen_dot_mem_homogeneousPart C h exDeg lam [] i [(1, j)])
      (gen_cross_mem_homogeneousPart C h exDeg lam [] i j []))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i j [])
        (gen_dot_mem_homogeneousPart C h exDeg lam [(1, j)] i [])) (add_comm _ _))⟩
  · exact ⟨_, sub_mem (mul_mem_homogeneousPart
      (gen_dot_mem_homogeneousPart C h exDeg lam [(1, i)] j [])
      (gen_cross_mem_homogeneousPart C h exDeg lam [] i j []))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i j [])
        (gen_dot_mem_homogeneousPart C h exDeg lam [] j [(1, i)])) (add_comm _ _))⟩
  · exact ⟨_, sub_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (gen_cross_mem_homogeneousPart C h exDeg lam [] i j [(1, l)])
      (gen_cross_mem_homogeneousPart C h exDeg lam [(1, j)] i l []))
      (gen_cross_mem_homogeneousPart C h exDeg lam [] j l [(1, i)]))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (gen_cross_mem_homogeneousPart C h exDeg lam [(1, i)] j l [])
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i l [(1, j)]))
        (gen_cross_mem_homogeneousPart C h exDeg lam [(1, l)] i j [])) (by ring))⟩
  · refine ⟨_, sub_mem (sub_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (gen_cross_mem_homogeneousPart C h exDeg lam [] i j [(1, i)])
      (gen_cross_mem_homogeneousPart C h exDeg lam [(1, j)] i i []))
      (gen_cross_mem_homogeneousPart C h exDeg lam [] j i [(1, i)]))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (gen_cross_mem_homogeneousPart C h exDeg lam [(1, i)] j i [])
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i i [(1, j)]))
        (gen_cross_mem_homogeneousPart C h exDeg lam [(1, i)] i j [])) (by ring)))
      (Submodule.sum_mem _ fun a ha => ?_)⟩
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (pow_mem_homogeneousPart (gen_dot_mem_homogeneousPart C h exDeg lam [] i [(1, j), (1, i)]) a)
      (pow_mem_homogeneousPart (gen_dot_mem_homogeneousPart C h exDeg lam [(1, i), (1, j)] i [])
        ((-C.cartan i j).toNat - 1 - a))) ?_
    have ha' : a < (-C.cartan i j).toNat := Finset.mem_range.1 ha
    have h1 : (((-C.cartan i j).toNat - 1 - a : ℕ) : ℤ) = -C.cartan i j - 1 - a := by
      have := natCast_toNat_neg_cartan C hij
      omega
    have hs := C.symm i j
    rw [h1, C.cartan_diag]
    linarith

end Degrees

section Values

/-- Type `B₂`, with the short root `0` and the long root `1`, so `a_01 = -2` and `a_10 = -1`:
two strands coloured `0, 1` that cross twice give two dots on the strand `0` plus one dot on the
strand `1`. -/
theorem klrRel_typeB2_double_crossing (α : Fin 2 → X) (lam : X) :
    gen k α lam [] (Gen.cross 0 1) [] * gen k α lam [] (Gen.cross 1 0) [] -
        (gen k α lam [] (Gen.dot 0) [(1, 1)] ^ 2 + gen k α lam [(1, 0)] (Gen.dot 1) []) ∈
      (klrRel k α CartanDatum.typeB2 lam [(1, 0), (1, 1)] [(1, 0), (1, 1)] :
        Set (PreCell k (Letter (Fin 2)) (Gen (Fin 2) X Ex))) := by
  refine Or.inr (Or.inl ⟨0, 1, by decide, by decide, rfl, rfl, ?_⟩)
  rw [show (-CartanDatum.typeB2.cartan 0 1).toNat = 2 by decide,
    show (-CartanDatum.typeB2.cartan 1 0).toNat = 1 by decide, pow_one]

/-- Type `B₂`: two strands coloured `1, 0` that cross twice give one dot on the strand `1` plus
two dots on the strand `0`. -/
theorem klrRel_typeB2_double_crossing_swap (α : Fin 2 → X) (lam : X) :
    gen k α lam [] (Gen.cross 1 0) [] * gen k α lam [] (Gen.cross 0 1) [] -
        (gen k α lam [] (Gen.dot 1) [(1, 0)] + gen k α lam [(1, 1)] (Gen.dot 0) [] ^ 2) ∈
      (klrRel k α CartanDatum.typeB2 lam [(1, 1), (1, 0)] [(1, 1), (1, 0)] :
        Set (PreCell k (Letter (Fin 2)) (Gen (Fin 2) X Ex))) := by
  refine Or.inr (Or.inl ⟨1, 0, by decide, by decide, rfl, rfl, ?_⟩)
  rw [show (-CartanDatum.typeB2.cartan 0 1).toNat = 2 by decide,
    show (-CartanDatum.typeB2.cartan 1 0).toNat = 1 by decide, pow_one]

/-- Type `A₃`: the colours `0` and `2` are orthogonal, and two strands coloured `0, 2` that cross
twice give the identity. -/
theorem klrRel_typeA_double_crossing_orthogonal (α : Fin 3 → X) (lam : X) :
    gen k α lam [] (Gen.cross 0 2) [] * gen k α lam [] (Gen.cross 2 0) [] - 1 ∈
      (klrRel k α (CartanDatum.typeA 3) lam [(1, 0), (1, 2)] [(1, 0), (1, 2)] :
        Set (PreCell k (Letter (Fin 3)) (Gen (Fin 3) X Ex))) :=
  Or.inl ⟨0, 2, by decide, by decide, rfl, rfl, rfl⟩

/-- Type `A₃`: two strands coloured `0, 1` that cross twice give one dot on the first strand
plus one dot on the second. -/
theorem klrRel_typeA_double_crossing_adjacent (α : Fin 3 → X) (lam : X) :
    gen k α lam [] (Gen.cross 0 1) [] * gen k α lam [] (Gen.cross 1 0) [] -
        (gen k α lam [] (Gen.dot 0) [(1, 1)] + gen k α lam [(1, 0)] (Gen.dot 1) []) ∈
      (klrRel k α (CartanDatum.typeA 3) lam [(1, 0), (1, 1)] [(1, 0), (1, 1)] :
        Set (PreCell k (Letter (Fin 3)) (Gen (Fin 3) X Ex))) := by
  refine Or.inr (Or.inl ⟨0, 1, by decide, by decide, rfl, rfl, ?_⟩)
  rw [show (-(CartanDatum.typeA 3).cartan 0 1).toNat = 1 by decide,
    show (-(CartanDatum.typeA 3).cartan 1 0).toNat = 1 by decide, pow_one, pow_one]

/-- Type `A₃`: on three strands coloured `0, 1, 0` the two ways of crossing all the strands
differ by the identity. -/
theorem klrRel_typeA_braid (α : Fin 3 → X) (lam : X) :
    gen k α lam [] (Gen.cross 0 1) [(1, 0)] * gen k α lam [(1, 1)] (Gen.cross 0 0) [] *
          gen k α lam [] (Gen.cross 1 0) [(1, 0)] -
        gen k α lam [(1, 0)] (Gen.cross 1 0) [] * gen k α lam [] (Gen.cross 0 0) [(1, 1)] *
          gen k α lam [(1, 0)] (Gen.cross 0 1) [] - 1 ∈
      (klrRel k α (CartanDatum.typeA 3) lam [(1, 0), (1, 1), (1, 0)] [(1, 0), (1, 1), (1, 0)] :
        Set (PreCell k (Letter (Fin 3)) (Gen (Fin 3) X Ex))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, 1, by decide, by decide, rfl, rfl, ?_⟩))))
  rw [show (-(CartanDatum.typeA 3).cartan 0 1).toNat = 1 by decide]
  simp

/-- Type `A₃`: on three strands coloured `0, 2, 0`, with orthogonal colours, the two ways of
crossing all the strands agree. -/
theorem klrRel_typeA_braid_orthogonal (α : Fin 3 → X) (lam : X) :
    gen k α lam [] (Gen.cross 0 2) [(1, 0)] * gen k α lam [(1, 2)] (Gen.cross 0 0) [] *
          gen k α lam [] (Gen.cross 2 0) [(1, 0)] -
        gen k α lam [(1, 0)] (Gen.cross 2 0) [] * gen k α lam [] (Gen.cross 0 0) [(1, 2)] *
          gen k α lam [(1, 0)] (Gen.cross 0 2) [] ∈
      (klrRel k α (CartanDatum.typeA 3) lam [(1, 0), (1, 2), (1, 0)] [(1, 0), (1, 2), (1, 0)] :
        Set (PreCell k (Letter (Fin 3)) (Gen (Fin 3) X Ex))) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨0, 2, 0, Or.inr ⟨rfl, by decide⟩, rfl, rfl, rfl⟩))))

/-- Type `B₂`: on three strands coloured `0, 1, 0` the two ways of crossing all the strands
differ by a dot on the third strand plus a dot on the first. -/
theorem klrRel_typeB2_braid (α : Fin 2 → X) (lam : X) :
    gen k α lam [] (Gen.cross 0 1) [(1, 0)] * gen k α lam [(1, 1)] (Gen.cross 0 0) [] *
          gen k α lam [] (Gen.cross 1 0) [(1, 0)] -
        gen k α lam [(1, 0)] (Gen.cross 1 0) [] * gen k α lam [] (Gen.cross 0 0) [(1, 1)] *
          gen k α lam [(1, 0)] (Gen.cross 0 1) [] -
        (gen k α lam [(1, 0), (1, 1)] (Gen.dot 0) [] +
          gen k α lam [] (Gen.dot 0) [(1, 1), (1, 0)]) ∈
      (klrRel k α CartanDatum.typeB2 lam [(1, 0), (1, 1), (1, 0)] [(1, 0), (1, 1), (1, 0)] :
        Set (PreCell k (Letter (Fin 2)) (Gen (Fin 2) X Ex))) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, 1, by decide, by decide, rfl, rfl, ?_⟩))))
  rw [show (-CartanDatum.typeB2.cartan 0 1).toNat = 2 by decide]
  simp [Finset.sum_range_succ]

end Values

section NotRelations

/-- There is no `R(ν)`-relation on two strands of one colour: the relations of the nil Hecke
algebra on such strands are not among them. -/
theorem klrRel_same_colour_eq_empty (α : I → X) (C : CartanDatum I) (lam : X) (i : I)
    (y : List (Letter I)) :
    (klrRel k α C lam [(1, i), (1, i)] y : Set (PreCell k (Letter I) (Gen I X Ex))) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun ρ hρ => ?_
  rcases hρ with ⟨i', j', hij, -, hx, -, -⟩ | ⟨i', j', hij, -, hx, -, -⟩ |
    ⟨i', j', hij, hx, -, -⟩ | ⟨i', j', hij, hx, -, -⟩ | ⟨_, _, _, _, hx, -, -⟩ |
    ⟨_, _, _, _, hx, -, -⟩
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ i = j' := by simpa using hx
    exact hij rfl
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ i = j' := by simpa using hx
    exact hij rfl
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ i = j' := by simpa using hx
    exact hij rfl
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ i = j' := by simpa using hx
    exact hij rfl
  · simp at hx
  · simp at hx

/-- Type `A₃` over a non-trivial ring: for the adjacent colours `0, 1` the double crossing is not
set equal to the identity. -/
theorem typeA_double_crossing_sub_one_notMem_klrRel [Nontrivial k] (α : Fin 3 → X) (lam : X) :
    gen k α lam [] (Gen.cross 0 1) [] * gen k α lam [] (Gen.cross 1 0) [] - 1 ∉
      (klrRel k α (CartanDatum.typeA 3) lam [(1, 0), (1, 1)] [(1, 0), (1, 1)] :
        Set (PreCell k (Letter (Fin 3)) (Gen (Fin 3) X Ex))) := by
  rintro (⟨i, j, hij, h0, hx, -, -⟩ | ⟨i, j, hij, h0, hx, -, hρ⟩ | ⟨i, j, hij, hx, hy, -⟩ |
    ⟨i, j, hij, hx, hy, -⟩ | ⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, _, _, hx, -, -⟩)
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    exact absurd h0 (by decide)
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    have h1 := congrArg (monomialCoeff k []) (sub_right_injective hρ)
    rw [show (-(CartanDatum.typeA 3).cartan 0 1).toNat = 1 by decide,
      show (-(CartanDatum.typeA 3).cartan 1 0).toNat = 1 by decide, pow_one, pow_one,
      map_add, monomialCoeff_one] at h1
    simp [gen, monomialCoeff_ι] at h1
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    simp at hy
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    simp at hy
  · simp at hx
  · simp at hx

/-- Type `B₂` over a non-trivial ring: on strands coloured `0, 1` the double crossing is not set
equal to one dot on the strand `0` plus two dots on the strand `1`, the exponents `d_01 = 2` and
`d_10 = 1` exchanged. -/
theorem typeB2_double_crossing_exchanged_notMem_klrRel [Nontrivial k] (α : Fin 2 → X)
    (lam : X) :
    gen k α lam [] (Gen.cross 0 1) [] * gen k α lam [] (Gen.cross 1 0) [] -
        (gen k α lam [] (Gen.dot 0) [(1, 1)] + gen k α lam [(1, 0)] (Gen.dot 1) [] ^ 2) ∉
      (klrRel k α CartanDatum.typeB2 lam [(1, 0), (1, 1)] [(1, 0), (1, 1)] :
        Set (PreCell k (Letter (Fin 2)) (Gen (Fin 2) X Ex))) := by
  rintro (⟨i, j, hij, h0, hx, -, -⟩ | ⟨i, j, hij, h0, hx, -, hρ⟩ | ⟨i, j, hij, hx, hy, -⟩ |
    ⟨i, j, hij, hx, hy, -⟩ | ⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, _, _, hx, -, -⟩)
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    exact absurd h0 (by decide)
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    have h1 := congrArg (monomialCoeff k [([], Gen.dot 0 (wordAct (act α) [(1, 1)] lam),
      [(1, 1)])]) (sub_right_injective hρ)
    rw [show (-CartanDatum.typeB2.cartan 0 1).toNat = 2 by decide,
      show (-CartanDatum.typeB2.cartan 1 0).toNat = 1 by decide, pow_one,
      map_add, map_add] at h1
    simp [gen, monomialCoeff_ι, monomialCoeff_ι_pow, List.replicate] at h1
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    simp at hy
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    simp at hy
  · simp at hx
  · simp at hx

/-- Type `A₃` over a non-trivial ring: a dot does not keep its position through a crossing of
the strands coloured `0, 1`; the dot on the first strand below the crossing is not set equal to
the dot on the first strand above it, which is the other strand. -/
theorem typeA_dot_slide_same_position_notMem_klrRel [Nontrivial k] (α : Fin 3 → X) (lam : X) :
    gen k α lam [] (Gen.dot 0) [(1, 1)] * gen k α lam [] (Gen.cross 0 1) [] -
        gen k α lam [] (Gen.cross 0 1) [] * gen k α lam [] (Gen.dot 1) [(1, 0)] ∉
      (klrRel k α (CartanDatum.typeA 3) lam [(1, 0), (1, 1)] [(1, 1), (1, 0)] :
        Set (PreCell k (Letter (Fin 3)) (Gen (Fin 3) X Ex))) := by
  rintro (⟨i, j, hij, h0, hx, hy, -⟩ | ⟨i, j, hij, h0, hx, hy, -⟩ | ⟨i, j, hij, hx, -, hρ⟩ |
    ⟨i, j, hij, hx, -, hρ⟩ | ⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, _, _, hx, -, -⟩)
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    simp at hy
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    simp at hy
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    have h1 := congrArg (monomialCoeff k [([], Gen.cross 0 1 (wordAct (act α) [] lam), []),
      ([], Gen.dot 1 (wordAct (act α) [(1, 0)] lam), [(1, 0)])]) (sub_right_injective hρ)
    simp [gen, monomialCoeff_ι_mul_ι] at h1
  · obtain ⟨rfl, rfl⟩ : 0 = i ∧ 1 = j := by simpa using hx
    have h1 := congrArg (monomialCoeff k [([], Gen.dot 0 (wordAct (act α) [(1, 1)] lam),
      [(1, 1)]), ([], Gen.cross 0 1 (wordAct (act α) [] lam), [])]) (sub_left_injective hρ)
    simp [gen, monomialCoeff_ι_mul_ι] at h1
  · simp at hx
  · simp at hx

/-- Type `A₃` over a non-trivial ring: on three strands coloured `0, 1, 0`, with adjacent
colours, the two ways of crossing all the strands are not set equal. -/
theorem typeA_braid_uncorrected_notMem_klrRel [Nontrivial k] (α : Fin 3 → X) (lam : X) :
    gen k α lam [] (Gen.cross 0 1) [(1, 0)] * gen k α lam [(1, 1)] (Gen.cross 0 0) [] *
          gen k α lam [] (Gen.cross 1 0) [(1, 0)] -
        gen k α lam [(1, 0)] (Gen.cross 1 0) [] * gen k α lam [] (Gen.cross 0 0) [(1, 1)] *
          gen k α lam [(1, 0)] (Gen.cross 0 1) [] ∉
      (klrRel k α (CartanDatum.typeA 3) lam [(1, 0), (1, 1), (1, 0)] [(1, 0), (1, 1), (1, 0)] :
        Set (PreCell k (Letter (Fin 3)) (Gen (Fin 3) X Ex))) := by
  rintro (⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, _, hx, -, -⟩ |
    ⟨_, _, _, hx, -, -⟩ | ⟨i, j, l, hil, hx, -, -⟩ | ⟨i, j, hij, h0, hx, -, hρ⟩)
  · simp at hx
  · simp at hx
  · simp at hx
  · simp at hx
  · obtain ⟨rfl, rfl, rfl⟩ : 0 = i ∧ 1 = j ∧ 0 = l := by simpa using hx
    rcases hil with hil | ⟨-, h0⟩
    · exact hil rfl
    · exact absurd h0 (by decide)
  · obtain ⟨rfl, rfl, -⟩ : 0 = i ∧ 1 = j ∧ 0 = i := by simpa using hx
    rw [show (-(CartanDatum.typeA 3).cartan 0 1).toNat = 1 by decide] at hρ
    have h1 := congrArg (monomialCoeff k []) (sub_right_injective
      ((sub_zero _).trans hρ))
    simp [monomialCoeff_one] at h1

/-- Type `B₂` over a non-trivial ring: on three strands coloured `0, 1, 0` the two ways of
crossing all the strands do not differ by the identity, the correction for `d_10 = 1` in place
of `d_01 = 2`. -/
theorem typeB2_braid_sub_one_notMem_klrRel [Nontrivial k] (α : Fin 2 → X) (lam : X) :
    gen k α lam [] (Gen.cross 0 1) [(1, 0)] * gen k α lam [(1, 1)] (Gen.cross 0 0) [] *
          gen k α lam [] (Gen.cross 1 0) [(1, 0)] -
        gen k α lam [(1, 0)] (Gen.cross 1 0) [] * gen k α lam [] (Gen.cross 0 0) [(1, 1)] *
          gen k α lam [(1, 0)] (Gen.cross 0 1) [] - 1 ∉
      (klrRel k α CartanDatum.typeB2 lam [(1, 0), (1, 1), (1, 0)] [(1, 0), (1, 1), (1, 0)] :
        Set (PreCell k (Letter (Fin 2)) (Gen (Fin 2) X Ex))) := by
  rintro (⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, _, hx, -, -⟩ |
    ⟨_, _, _, hx, -, -⟩ | ⟨i, j, l, hil, hx, -, hρ⟩ | ⟨i, j, hij, h0, hx, -, hρ⟩)
  · simp at hx
  · simp at hx
  · simp at hx
  · simp at hx
  · obtain ⟨rfl, rfl, rfl⟩ : 0 = i ∧ 1 = j ∧ 0 = l := by simpa using hx
    rcases hil with hil | ⟨-, h0⟩
    · exact hil rfl
    · exact absurd h0 (by decide)
  · obtain ⟨rfl, rfl, -⟩ : 0 = i ∧ 1 = j ∧ 0 = i := by simpa using hx
    rw [show (-CartanDatum.typeB2.cartan 0 1).toNat = 2 by decide] at hρ
    have h1 := congrArg (monomialCoeff k []) (sub_right_injective hρ)
    simp [gen, Finset.sum_range_succ, monomialCoeff_one, monomialCoeff_ι] at h1

/-- Type `A₃` over a ring in which `2 ≠ 0`: on three strands coloured `0, 1, 0` the two ways of
crossing all the strands do not differ by minus the identity; the sign of the correction
matters. -/
theorem typeA_braid_add_one_notMem_klrRel (h2 : (2 : k) ≠ 0) (α : Fin 3 → X) (lam : X) :
    gen k α lam [] (Gen.cross 0 1) [(1, 0)] * gen k α lam [(1, 1)] (Gen.cross 0 0) [] *
          gen k α lam [] (Gen.cross 1 0) [(1, 0)] -
        gen k α lam [(1, 0)] (Gen.cross 1 0) [] * gen k α lam [] (Gen.cross 0 0) [(1, 1)] *
          gen k α lam [(1, 0)] (Gen.cross 0 1) [] + 1 ∉
      (klrRel k α (CartanDatum.typeA 3) lam [(1, 0), (1, 1), (1, 0)] [(1, 0), (1, 1), (1, 0)] :
        Set (PreCell k (Letter (Fin 3)) (Gen (Fin 3) X Ex))) := by
  rintro (⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, _, hx, -, -⟩ |
    ⟨_, _, _, hx, -, -⟩ | ⟨i, j, l, hil, hx, -, hρ⟩ | ⟨i, j, hij, h0, hx, -, hρ⟩)
  · simp at hx
  · simp at hx
  · simp at hx
  · simp at hx
  · obtain ⟨rfl, rfl, rfl⟩ : 0 = i ∧ 1 = j ∧ 0 = l := by simpa using hx
    rcases hil with hil | ⟨-, h0⟩
    · exact hil rfl
    · exact absurd h0 (by decide)
  · obtain ⟨rfl, rfl, -⟩ : 0 = i ∧ 1 = j ∧ 0 = i := by simpa using hx
    rw [show (-(CartanDatum.typeA 3).cartan 0 1).toNat = 1 by decide, sub_eq_add_neg _
      (∑ a ∈ Finset.range 1, _)] at hρ
    have h1 := congrArg (monomialCoeff k []) (add_right_injective _ hρ)
    simp [monomialCoeff_one] at h1
    exact h2 (by linear_combination h1)

end NotRelations

section Half

/-- Rewritten in the dots and crossings of Rouquier's category `B`, every `R(ν)`-relation is one
of the quiver Hecke relations of `B` for the matrix `Q` of Khovanov and Lauda. -/
theorem toHalf_mem_halfRel_of_mem_klrRel (α : I → X) (C : CartanDatum I) (lam : X)
    (x y : List (Letter I)) {ρ : PreCell k (Letter I) (Gen I X Ex)}
    (hρ : ρ ∈ klrRel k α C lam x y) :
    toHalf k ρ ∈ halfRel k (standardDatum k C) (x.map Prod.snd) (y.map Prod.snd) := by
  rcases hρ with ⟨i, j, hij, h0, rfl, rfl, rfl⟩ | ⟨i, j, hij, h0, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, h0, rfl, rfl, rfl⟩
  · refine Or.inl ⟨i, j, hij, rfl, rfl, ?_⟩
    rw [map_sub, map_mul, map_one, toHalf_cross, toHalf_cross,
      standardDatum_of_pairing_eq_zero C k hij h0, KLRAlgebra.evalTwo_one]
    rfl
  · refine Or.inl ⟨i, j, hij, rfl, rfl, ?_⟩
    rw [map_sub, map_mul, map_add, map_pow, map_pow, toHalf_cross, toHalf_cross, toHalf_dot,
      toHalf_dot, standardDatum_of_pairing_ne_zero C k hij h0, evalTwo_pow_add_pow]
    rfl
  · refine Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, ?_⟩))
    rw [map_sub, map_mul, map_mul, toHalf_cross, toHalf_dot, toHalf_dot]
    rfl
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, ?_⟩)))
    rw [map_sub, map_mul, map_mul, toHalf_cross, toHalf_dot, toHalf_dot]
    rfl
  · have e : toHalf k (gen k α lam [] (Gen.cross i j) [(1, l)] *
          gen k α lam [(1, j)] (Gen.cross i l) [] * gen k α lam [] (Gen.cross j l) [(1, i)] -
        gen k α lam [(1, i)] (Gen.cross j l) [] * gen k α lam [] (Gen.cross i l) [(1, j)] *
          gen k α lam [(1, l)] (Gen.cross i j) [] : PreCell k (Letter I) (Gen I X Ex)) =
        halfCross k [] i j [l] * halfCross k [j] i l [] * halfCross k [] j l [i] -
          halfCross k [i] j l [] * halfCross k [] i l [j] * halfCross k [l] i j [] := by
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, toHalf_cross, toHalf_cross,
        toHalf_cross, toHalf_cross, toHalf_cross, toHalf_cross]
      rfl
    rcases hil with hil | ⟨rfl, h0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, j, l, Or.inl hil, rfl, rfl, e⟩))))))
    · have hij : i ≠ j := by
        rintro rfl
        rw [pairing_eq_zero_iff_cartan, C.cartan_diag] at h0
        exact absurd h0 (by decide)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, j, hij, rfl, rfl, ?_⟩))))))
      rw [e, standardDatum_of_pairing_eq_zero C k hij h0, KLRAlgebra.divDiff_one, sub_zero]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, j, hij, rfl, rfl, ?_⟩))))))
    rw [standardDatum_of_pairing_ne_zero C k hij h0, divDiff_pow_add_pow]
    simp only [map_sub, map_mul, map_sum, map_pow, toHalf_cross, toHalf_dot]
    rfl

/-- The `R(ν)`-relations hold in Rouquier's category `B` of quiver Hecke algebras for the matrix
`Q` of Khovanov and Lauda. There is an algebra map `φ` from the diagrams of the 2-category to the
diagrams of `B` that sends a dot, and a crossing, standing between words of `E`'s to the dot, and
the crossing, of `B` between the words of their colours; under it every `R(ν)`-relator from `x`
to `y` becomes a span of diagrams of `B` between the words of the colours of `x` and `y`, and
its class, an arrow of `B`, is zero. -/
theorem klrRel_eq_zero_in_B (α : I → X) (C : CartanDatum I) :
    ∃ φ : PreCell k (Letter I) (Gen I X Ex) →ₐ[k] PreCell k I (HalfGen I),
      (∀ (lam : X) (u : List I) (s : I) (v : List I),
        φ (gen k α lam (u.map (Prod.mk 1)) (Gen.dot s) (v.map (Prod.mk 1))) =
          halfDot k u s v) ∧
      (∀ (lam : X) (u : List I) (s t : I) (v : List I),
        φ (gen k α lam (u.map (Prod.mk 1)) (Gen.cross s t) (v.map (Prod.mk 1))) =
          halfCross k u s t v) ∧
      ∀ (lam : X) (x y : List (Letter I)) (ρ : PreCell k (Letter I) (Gen I X Ex)),
        ρ ∈ klrRel k α C lam x y →
          ∃ hm : φ ρ ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
              HalfGen.dom HalfGen.cod () (x.map Prod.snd) (y.map Prod.snd),
            cell (B.word k (standardDatum k C) (x.map Prod.snd))
              (B.word k (standardDatum k C) (y.map Prod.snd)) (φ ρ) hm =
              (0 : B.word k (standardDatum k C) (x.map Prod.snd) ⟶
                B.word k (standardDatum k C) (y.map Prod.snd)) := by
  have hmap : ∀ u : List I, (u.map (Prod.mk (1 : ℤˣ))).map Prod.snd = u := fun u => by
    simp [List.map_map, Function.comp_def]
  refine ⟨toHalf k, fun lam u s v => ?_, fun lam u s t v => ?_, fun lam x y ρ hρ => ?_⟩
  · rw [toHalf_dot, hmap, hmap]
  · rw [toHalf_cross, hmap, hmap]
  · have h := toHalf_mem_halfRel_of_mem_klrRel k α C lam x y hρ
    exact ⟨halfRel_subset_cells _ _ _ h,
      cell_eq_zero_iff.2 (halfRel_mem_ideal (fun _ _ => subset_rfl) h)⟩

/-- The relations depend on the Cartan datum, and the two cases of the double crossing are not
interchangeable: over a non-trivial ring, for a datum in which the colours `0` and `1` are
orthogonal, the double-crossing relation on `E_0 E_1`, rewritten by any algebra map `φ` that
sends the crossings of two strands to the crossings of `B`, does not hold in Rouquier's category
`B` of type `A₂`. -/
theorem klrRel_orthogonal_ne_zero_in_B_typeA [Nontrivial k] (α : Fin 2 → X)
    (C : CartanDatum (Fin 2)) (h0 : C.pairing 0 1 = 0) (lam : X)
    (φ : PreCell k (Letter (Fin 2)) (Gen (Fin 2) X Ex) →ₐ[k] PreCell k (Fin 2) (HalfGen (Fin 2)))
    (hφ : ∀ s t, φ (gen k α lam [] (Gen.cross s t) []) = halfCross k [] s t []) :
    ∃ ρ ∈ (klrRel k α C lam [(1, 0), (1, 1)] [(1, 0), (1, 1)] :
        Set (PreCell k (Letter (Fin 2)) (Gen (Fin 2) X Ex))),
      ∃ hm : φ ρ ∈ cells k (fun (_ : Fin 2) (a : Unit) => a) (fun _ : HalfGen (Fin 2) => ())
          HalfGen.dom HalfGen.cod () [0, 1] [0, 1],
        cell (B.word k (standardDatum k (CartanDatum.typeA 2)) [0, 1])
          (B.word k (standardDatum k (CartanDatum.typeA 2)) [0, 1]) (φ ρ) hm ≠
          (0 : B.word k (standardDatum k (CartanDatum.typeA 2)) [0, 1] ⟶
            B.word k (standardDatum k (CartanDatum.typeA 2)) [0, 1]) := by
  refine ⟨_, Or.inl ⟨0, 1, by decide, h0, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rw [map_sub, map_mul, map_one, hφ, hφ]
    exact sub_mem (mul_mem_cells (halfCross_mem_cells [] 0 1 []) (halfCross_mem_cells [] 1 0 []))
      (one_mem_cells _ _)
  · intro h
    have h := cell_eq_zero_iff.1 h
    have hQ : (standardDatum k (CartanDatum.typeA 2) 0 1).coeff 0 = 0 := by
      rw [standardDatum_of_pairing_ne_zero (CartanDatum.typeA 2) k (by decide) (by decide),
        show (-(CartanDatum.typeA 2).cartan 0 1).toNat = 1 by decide,
        show (-(CartanDatum.typeA 2).cartan 1 0).toNat = 1 by decide]
      simp
    have h1 := constForm_eq_zero_of_mem_ideal_zero_one _ hQ h
    rw [map_sub, map_mul, map_one, hφ, hφ] at h1
    simp [halfCross, constForm_ι] at h1

end Half

end KacMoody
