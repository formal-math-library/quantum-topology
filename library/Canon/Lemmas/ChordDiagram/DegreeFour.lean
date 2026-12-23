/-
The space of chord diagrams with four chords on one circle has dimension six.
-/
import Canon.Lemmas.ChordDiagram.OrderFour
import Canon.Lemmas.ChordDiagram.Functional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# The space of chord diagrams of order four on one circle

Modulo the four-term relations the classes of the eighteen chord diagrams with four chords on one
circle span a free module of rank six: `dim A₄ᶠʳ = 6` (`ChordDiagram.Space.finrank_degree_four`),
over any nontrivial commutative ring. The classes of the six diagrams
`ChordDiagram.fourDiagram (ChordDiagram.fourBasisIndex j)`, with the Gauss codes
`0 0 1 1 2 2 3 3`, `0 0 1 1 2 3 2 3`, `0 0 1 2 1 3 2 3`, `0 1 0 2 1 3 2 3`, `0 1 0 2 3 1 2 3` and
`0 1 2 0 3 1 2 3`, are linearly independent and span the part of degree four
(`ChordDiagram.Space.linearIndependent_fourDiagram`, `ChordDiagram.Space.degree_four_eq_span`).

Twelve four-term relations express the classes of the twelve other diagrams through these six
(`ChordDiagram.Space.of_fourDiagram_two` and the eleven theorems after it). In the other
direction the coordinates `ChordDiagram.fourCoord` are compatible with every four-term
combination (`ChordDiagram.fourTerm_fourCoord`), so that every choice of six values on the
diagrams of the basis extends to a linear functional on the space of chord diagrams
(`ChordDiagram.Space.weightFour`).
-/

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-! ### The functionals -/

/-- The function on the chord diagrams on the circle that takes the values `p j` on the six
diagrams of the basis, the combination of these values with the coordinates of the diagram on
each of the eighteen diagrams with four chords, and zero on the diagrams of the other orders. -/
def weightFour (p : Fin 6 → R) (D : OnCircles 1) : R :=
  ∑ i : Fin 18, if D = fourDiagram i then ∑ j, (fourCoord i j : R) * p j else 0

/-- The value of the function on one of the eighteen diagrams. -/
theorem weightFour_fourDiagram (p : Fin 6 → R) (i : Fin 18) :
    weightFour R p (fourDiagram i) = ∑ j, (fourCoord i j : R) * p j := by
  unfold weightFour
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro i' _ hi'
    rw [if_neg fun h => hi' (fourDiagram_injective h).symm]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The value of the function on a diagram of the basis. -/
theorem weightFour_fourBasisIndex (p : Fin 6 → R) (j : Fin 6) :
    weightFour R p (fourDiagram (fourBasisIndex j)) = p j := by
  rw [weightFour_fourDiagram]
  simp [fourCoord_fourBasisIndex]

/-- The function vanishes on the diagrams whose order is not four. -/
theorem weightFour_of_order_ne (p : Fin 6 → R) {D : OnCircles 1} (hD : D.order ≠ 4) :
    weightFour R p D = 0 := by
  unfold weightFour
  refine Finset.sum_eq_zero fun i _ => if_neg ?_
  rintro rfl
  exact hD (order_fourDiagram i)

/-- The functions `weightFour p` vanish on the four-term relations. -/
theorem linearCombination_weightFour_eq_zero (p : Fin 6 → R) {x : OnCircles 1 →₀ R}
    (hx : x ∈ fourTerm R 1) : Finsupp.linearCombination R (weightFour R p) x = 0 := by
  have hle : fourTerm R 1 ≤ LinearMap.ker (Finsupp.linearCombination R (weightFour R p)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
    rcases fourTerm_fourCoord w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne with
      ⟨n₁, n₂, n₃, n₄⟩ | ⟨k₁, k₂, k₃, k₄, e₁, e₂, e₃, e₄, hk⟩
    · rw [weightFour_of_order_ne R p n₁, weightFour_of_order_ne R p n₂,
        weightFour_of_order_ne R p n₃, weightFour_of_order_ne R p n₄]
      simp
    · rw [e₁, e₂, e₃, e₄, weightFour_fourDiagram, weightFour_fourDiagram, weightFour_fourDiagram,
        weightFour_fourDiagram, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := congrArg (Int.cast : ℤ → R) (hk j)
      push_cast at h
      linear_combination p j * h
  exact LinearMap.mem_ker.mp (hle hx)

/-- The linear functional on the space of chord diagrams that takes the value of `weightFour p`
on the class of every diagram. -/
noncomputable def Space.weightFour (p : Fin 6 → R) : Space R 1 →ₗ[R] R :=
  (fourTerm R 1).liftQ (Finsupp.linearCombination R (ChordDiagram.weightFour R p)) fun _ hx =>
    LinearMap.mem_ker.mpr (linearCombination_weightFour_eq_zero R p hx)

/-- The value of the functional on the class of a diagram. -/
theorem Space.weightFour_of (p : Fin 6 → R) (D : OnCircles 1) :
    Space.weightFour R p (Space.of R D) = ChordDiagram.weightFour R p D := by
  show (fourTerm R 1).liftQ _ _ (Submodule.Quotient.mk (Finsupp.single D 1)) = _
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- The classes of the six diagrams of the basis are linearly independent. -/
theorem Space.linearIndependent_fourDiagram :
    LinearIndependent R fun j : Fin 6 => Space.of R (fourDiagram (fourBasisIndex j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (Space.weightFour R (Pi.single j 1)) hg
  simpa [Space.weightFour_of, weightFour_fourBasisIndex, Pi.single_apply] using h

/-! ### The relations -/

/-- A four-term relation among the classes of four of the eighteen diagrams: a foot of the chord
`b`, named once in the word `l`, moves across the two feet of the chord `a`, which stand at the
places `i₁` and `i₂` of `l`. -/
theorem Space.fourDiagram_relation (l : List ℕ) (a b i₁ i₂ : ℕ) (k₁ k₂ k₃ k₄ : Fin 18)
    (hb : ∀ x ∈ b :: l, (b :: l).count x = 2) (hi₁ : l[i₁]? = some a) (hi₂ : l[i₂]? = some a)
    (hne : i₁ ≠ i₂) (e₁ : fourIndex (l.insertIdx i₁ b) = some k₁)
    (e₂ : fourIndex (l.insertIdx (i₁ + 1) b) = some k₂)
    (e₃ : fourIndex (l.insertIdx i₂ b) = some k₃)
    (e₄ : fourIndex (l.insertIdx (i₂ + 1) b) = some k₄) :
    Space.of R (fourDiagram k₁) - Space.of R (fourDiagram k₂) + Space.of R (fourDiagram k₃)
      - Space.of R (fourDiagram k₄) = 0 := by
  have hl₁ : i₁ < l.length := (List.getElem?_eq_some_iff.mp hi₁).1
  have hl₂ : i₂ < l.length := (List.getElem?_eq_some_iff.mp hi₂).1
  have hins : ∀ i, insertAt (fun _ : Fin 1 => l) 0 i b = fun _ => l.insertIdx i b := fun i =>
    insertAt_one _ 0 i b
  have h₁ : IsCode (insertAt (fun _ : Fin 1 => l) 0 i₁ b) := hins i₁ ▸ isCode_insertIdx hl₁.le hb
  have h₂ : IsCode (insertAt (fun _ : Fin 1 => l) 0 (i₁ + 1) b) :=
    hins (i₁ + 1) ▸ isCode_insertIdx hl₁ hb
  have h₃ : IsCode (insertAt (fun _ : Fin 1 => l) 0 i₂ b) := hins i₂ ▸ isCode_insertIdx hl₂.le hb
  have h₄ : IsCode (insertAt (fun _ : Fin 1 => l) 0 (i₂ + 1) b) :=
    hins (i₂ + 1) ▸ isCode_insertIdx hl₂ hb
  have h := Space.of_sub_of_add_of_sub_of R (fun _ : Fin 1 => l) a b 0 0 i₁ i₂ h₁ h₂ h₃ h₄ hi₁ hi₂
    (fun h => hne (congrArg Prod.snd h))
  rw [OnCircles.mk_eq_fourDiagram h₁ (i := k₁) (by rw [hins]; exact e₁),
    OnCircles.mk_eq_fourDiagram h₂ (i := k₂) (by rw [hins]; exact e₂),
    OnCircles.mk_eq_fourDiagram h₃ (i := k₃) (by rw [hins]; exact e₃),
    OnCircles.mk_eq_fourDiagram h₄ (i := k₄) (by rw [hins]; exact e₄)] at h
  exact h

/-- The class of the diagram `0 0 1 1 2 3 3 2` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `6` moves across the feet of the
chord `0` in the word `0 0 2 2 4 4 6`. -/
theorem Space.of_fourDiagram_two :
    Space.of R (fourDiagram 2) = Space.of R (fourDiagram 0) := by
  have h := Space.fourDiagram_relation R [0, 0, 2, 2, 4, 4, 6] 0 6 0 1 0 1 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-- The class of the diagram `0 0 1 2 1 3 3 2` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `5` moves across the feet of the
chord `0` in the word `0 0 2 2 4 5 4`. -/
theorem Space.of_fourDiagram_four :
    Space.of R (fourDiagram 4) = Space.of R (fourDiagram 1) := by
  have h := Space.fourDiagram_relation R [0, 0, 2, 2, 4, 5, 4] 0 5 0 1 1 3 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-- The class of the diagram `0 0 1 2 3 1 3 2` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `3` moves across the feet of the
chord `0` in the word `0 0 2 3 4 2 4`. -/
theorem Space.of_fourDiagram_six :
    Space.of R (fourDiagram 6) = Space.of R (fourDiagram 3) := by
  have h := Space.fourDiagram_relation R [0, 0, 2, 3, 4, 2, 4] 0 3 0 1 6 12 12 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← sub_eq_zero, ← h]
  abel

/-- The class of the diagram `0 0 1 2 3 2 1 3` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `5` moves across the feet of the
chord `0` in the word `0 0 2 3 2 5 3`. -/
theorem Space.of_fourDiagram_seven :
    Space.of R (fourDiagram 7) = Space.of R (fourDiagram 3) := by
  have h := Space.fourDiagram_relation R [0, 0, 2, 3, 2, 5, 3] 0 5 0 1 3 12 12 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-- The class of the diagram `0 0 1 2 3 2 3 1` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `6` moves across the feet of the
chord `0` in the word `0 0 2 3 2 3 6`. -/
theorem Space.of_fourDiagram_eight :
    Space.of R (fourDiagram 8) = Space.of R (fourDiagram 1) := by
  have h := Space.fourDiagram_relation R [0, 0, 2, 3, 2, 3, 6] 0 6 0 1 1 11 11 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-- The class of the diagram `0 0 1 2 3 3 1 2` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `6` moves across the feet of the
chord `3` in the word `0 0 2 3 3 2 6`. -/
theorem Space.of_fourDiagram_nine :
    Space.of R (fourDiagram 9) = Space.of R (fourDiagram 1) := by
  have h := Space.fourDiagram_relation R [0, 0, 2, 3, 3, 2, 6] 3 6 3 4 9 7 7 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Space.of_fourDiagram_four] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- The class of the diagram `0 0 1 2 3 3 2 1` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `6` moves across the feet of the
chord `0` in the word `0 0 2 3 3 2 6`. -/
theorem Space.of_fourDiagram_ten :
    Space.of R (fourDiagram 10) = Space.of R (fourDiagram 0) := by
  have h := Space.fourDiagram_relation R [0, 0, 2, 3, 3, 2, 6] 0 6 0 1 2 8 8 10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Space.of_fourDiagram_two] at h
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-- The class of the diagram `0 1 0 1 2 3 2 3` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `5` moves across the feet of the
chord `0` in the word `0 1 0 1 4 5 4`. -/
theorem Space.of_fourDiagram_eleven :
    Space.of R (fourDiagram 11) =
      (2 : ℤ) • Space.of R (fourDiagram 12) - Space.of R (fourDiagram 13) := by
  have h := Space.fourDiagram_relation R [0, 1, 0, 1, 4, 5, 4] 0 5 0 2 11 12 13 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← sub_eq_zero, ← h]
  abel

/-- The class of the diagram `0 0 1 2 3 1 2 3` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `6` moves across the feet of the
chord `2` in the word `0 0 2 3 2 3 6`. -/
theorem Space.of_fourDiagram_five :
    Space.of R (fourDiagram 5) =
      -Space.of R (fourDiagram 1) + (2 : ℤ) • Space.of R (fourDiagram 3) := by
  have h := Space.fourDiagram_relation R [0, 0, 2, 3, 2, 3, 6] 2 6 2 4 8 6 5 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Space.of_fourDiagram_six, Space.of_fourDiagram_eight] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- The class of the diagram `0 1 0 2 3 1 3 2` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `6` moves across the feet of the
chord `0` in the word `0 1 0 3 1 3 6`. -/
theorem Space.of_fourDiagram_fourteen :
    Space.of R (fourDiagram 14) =
      Space.of R (fourDiagram 3) - Space.of R (fourDiagram 12) + Space.of R (fourDiagram 13) := by
  have h := Space.fourDiagram_relation R [0, 1, 0, 3, 1, 3, 6] 0 6 0 2 3 12 13 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-- The class of the diagram `0 1 2 0 3 2 1 3` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `5` moves across the feet of the
chord `0` in the word `0 1 0 3 1 5 3`. -/
theorem Space.of_fourDiagram_sixteen :
    Space.of R (fourDiagram 16) =
      Space.of R (fourDiagram 12) - Space.of R (fourDiagram 13) + Space.of R (fourDiagram 15) := by
  have h := Space.fourDiagram_relation R [0, 1, 0, 3, 1, 5, 3] 0 5 0 2 12 16 15 13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-- The class of the diagram `0 1 2 3 0 1 2 3` in terms of the classes of the six diagrams of the
basis, by the four-term relation in which a foot of the chord `6` moves across the feet of the
chord `0` in the word `0 1 2 0 1 2 6`. -/
theorem Space.of_fourDiagram_seventeen :
    Space.of R (fourDiagram 17) =
      Space.of R (fourDiagram 1) - (2 : ℤ) • Space.of R (fourDiagram 3)
        + Space.of R (fourDiagram 13) + Space.of R (fourDiagram 15) := by
  have h := Space.fourDiagram_relation R [0, 1, 2, 0, 1, 2, 6] 0 6 0 3 5 13 17 15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Space.of_fourDiagram_five] at h
  rw [← sub_eq_zero, ← h]
  abel

/-! ### The dimension -/

/-- The part of degree four of the space of chord diagrams on the circle is spanned by the
classes of the six diagrams of the basis. -/
theorem Space.degree_four_eq_span : Space.degree R 1 4 =
    Submodule.span R (Set.range fun j : Fin 6 => Space.of R (fourDiagram (fourBasisIndex j))) := by
  have hB : ∀ j : Fin 6, Space.of R (fourDiagram (fourBasisIndex j)) ∈
      Submodule.span R (Set.range fun j : Fin 6 => Space.of R (fourDiagram (fourBasisIndex j))) :=
    fun j => Submodule.subset_span ⟨j, rfl⟩
  unfold Space.degree
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨i, rfl⟩ := (OnCircles.order_eq_four_iff D).mp hD
    show Space.of R (fourDiagram i) ∈ _
    fin_cases i
    · exact hB 0
    · exact hB 1
    · show Space.of R (fourDiagram 2) ∈ _
      rw [Space.of_fourDiagram_two]
      exact (hB 0)
    · exact hB 2
    · show Space.of R (fourDiagram 4) ∈ _
      rw [Space.of_fourDiagram_four]
      exact (hB 1)
    · show Space.of R (fourDiagram 5) ∈ _
      rw [Space.of_fourDiagram_five]
      exact (add_mem (neg_mem (hB 1)) (zsmul_mem (hB 2) 2))
    · show Space.of R (fourDiagram 6) ∈ _
      rw [Space.of_fourDiagram_six]
      exact (hB 2)
    · show Space.of R (fourDiagram 7) ∈ _
      rw [Space.of_fourDiagram_seven]
      exact (hB 2)
    · show Space.of R (fourDiagram 8) ∈ _
      rw [Space.of_fourDiagram_eight]
      exact (hB 1)
    · show Space.of R (fourDiagram 9) ∈ _
      rw [Space.of_fourDiagram_nine]
      exact (hB 1)
    · show Space.of R (fourDiagram 10) ∈ _
      rw [Space.of_fourDiagram_ten]
      exact (hB 0)
    · show Space.of R (fourDiagram 11) ∈ _
      rw [Space.of_fourDiagram_eleven]
      exact (sub_mem (zsmul_mem (hB 3) 2) (hB 4))
    · exact hB 3
    · exact hB 4
    · show Space.of R (fourDiagram 14) ∈ _
      rw [Space.of_fourDiagram_fourteen]
      exact (add_mem (sub_mem (hB 2) (hB 3)) (hB 4))
    · exact hB 5
    · show Space.of R (fourDiagram 16) ∈ _
      rw [Space.of_fourDiagram_sixteen]
      exact (add_mem (sub_mem (hB 3) (hB 4)) (hB 5))
    · show Space.of R (fourDiagram 17) ∈ _
      rw [Space.of_fourDiagram_seventeen]
      exact (add_mem (add_mem (sub_mem (hB 1) (zsmul_mem (hB 2) 2)) (hB 4)) (hB 5))
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨_, order_fourDiagram _, rfl⟩

/-- The space of chord diagrams of order four on the circle is free of rank six: `dim A₄ᶠʳ = 6`
(CDM p.106). -/
theorem Space.finrank_degree_four [Nontrivial R] : Module.finrank R (Space.degree R 1 4) = 6 := by
  rw [Space.degree_four_eq_span, finrank_span_eq_card (Space.linearIndependent_fourDiagram R)]
  rfl

end ChordDiagram
