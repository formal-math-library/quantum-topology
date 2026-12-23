/-
The space of unframed chord diagrams of order four on the circle is free of rank three.
-/
import Canon.Lemmas.ChordDiagram.DegreeFour
import Canon.Lemmas.ChordDiagram.Splice

/-!
# The space of unframed chord diagrams of order four

Of the eighteen chord diagrams with four chords on one circle, the first eleven have an isolated
chord and the other seven have none (`ChordDiagram.OnCircles.hasIsolatedChord_fourDiagram_iff`).
The classes of three of the seven, `0 1 0 2 1 3 2 3`, `0 1 0 2 3 1 2 3` and `0 1 2 0 3 1 2 3`,
form a basis of the part of degree four of the space of unframed chord diagrams on the circle,
over any nontrivial commutative ring: `dim A₄ = 3`
(`ChordDiagram.ReducedSpace.finrank_degree_four`). The classes of the other four are given in
this basis.
-/

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-! ### Isolated chords -/

/-- The first eleven codes begin with the two feet of one chord. -/
theorem fourCode_eq_cons_cons :
    ∀ i : Fin 18, i.val ≤ 10 → fourCode i = 0 :: ([] ++ 0 :: (fourCode i).drop 2) := by
  decide

/-- In the last seven codes, rotated in any way and put in standard form, no chord is isolated. -/
theorem fourCode_rotate_not_isolated : ∀ i : Fin 18, 11 ≤ i.val → ∀ r ∈ List.range 8,
    ¬ ∃ a ∈ stdWord ((fourCode i).rotate r),
      ∃ u ∈ (stdWord ((fourCode i).rotate r)).tail.inits,
      ∃ v ∈ (stdWord ((fourCode i).rotate r)).tails,
        stdWord ((fourCode i).rotate r) = a :: (u ++ a :: v) ∧ ∀ x ∈ u, u.count x = 2 := by
  decide +kernel

/-- Among the eighteen diagrams with four chords, those with an isolated chord are the first
eleven. -/
theorem OnCircles.hasIsolatedChord_fourDiagram_iff (i : Fin 18) :
    (fourDiagram i).HasIsolatedChord ↔ i.val ≤ 10 := by
  constructor
  · rintro ⟨w, hw, c, h⟩
    by_contra hi
    obtain ⟨v, hv, rfl⟩ := mem_codes.mp hw
    obtain ⟨n, hn⟩ := hv 0
    rw [standardize_one, ← hn, ← List.rotate_mod, length_fourCode] at h
    exact fourCode_rotate_not_isolated i (by omega) (n % 8)
      (List.mem_range.mpr (Nat.mod_lt _ (by norm_num))) h
  · intro hi
    exact OnCircles.hasIsolatedChord_mk (isCode_fourCode i) (c := 0) (fourCode_eq_cons_cons i hi)
      (by simp)

/-! ### The functionals -/

/-- The numbers of the three diagrams whose classes form a basis of the unframed space. -/
def reducedFourBasisIndex : Fin 3 → Fin 18 :=
  ![12, 13, 15]

/-- The three diagrams of the basis are the last three of the six diagrams of the basis of the
framed space. -/
theorem fourBasisIndex_natAdd (j : Fin 3) :
    fourBasisIndex (Fin.natAdd 3 j) = reducedFourBasisIndex j := by
  fin_cases j <;> rfl

/-- The first three coordinates are the only ones of a diagram with an isolated chord that do
not vanish. -/
theorem fourCoord_natAdd_eq_zero :
    ∀ i : Fin 18, i.val ≤ 10 → ∀ j : Fin 3, fourCoord i (Fin.natAdd 3 j) = 0 := by
  decide

/-- The functions `weightFour` whose values on the first three diagrams of the basis vanish,
vanish on the diagrams with an isolated chord. -/
theorem weightFour_append_zero_eq_zero (p : Fin 3 → R) {D : OnCircles 1}
    (hD : D.HasIsolatedChord) : weightFour R (Fin.append (0 : Fin 3 → R) p) D = 0 := by
  by_cases hord : D.order = 4
  · obtain ⟨i, rfl⟩ := (OnCircles.order_eq_four_iff D).mp hord
    have hi := (OnCircles.hasIsolatedChord_fourDiagram_iff i).mp hD
    rw [weightFour_fourDiagram, Fin.sum_univ_add (a := 3) (b := 3),
      Finset.sum_eq_zero fun j _ => by rw [Fin.append_left, Pi.zero_apply, mul_zero],
      Finset.sum_eq_zero fun j _ => by rw [fourCoord_natAdd_eq_zero i hi j, Int.cast_zero, zero_mul],
      add_zero]
  · exact weightFour_of_order_ne R _ hord

/-- The linear functional on the space of unframed chord diagrams on the circle that takes the
values `p j` on the classes of the three diagrams of the basis and vanishes on the classes of the
diagrams whose order is not four. -/
noncomputable def ReducedSpace.weightFour (p : Fin 3 → R) : ReducedSpace R 1 →ₗ[R] R :=
  (fourTerm R 1 ⊔ oneTerm R 1).liftQ
    (Finsupp.linearCombination R (ChordDiagram.weightFour R (Fin.append (0 : Fin 3 → R) p)))
    (sup_le (fun _ hx => LinearMap.mem_ker.mpr (linearCombination_weightFour_eq_zero R _ hx))
      (Submodule.span_le.mpr (by
        rintro _ ⟨D, hD, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
        exact weightFour_append_zero_eq_zero R p hD)))

/-- The value of the functional on the class of a diagram. -/
theorem ReducedSpace.weightFour_of (p : Fin 3 → R) (D : OnCircles 1) :
    ReducedSpace.weightFour R p (ReducedSpace.of R D)
      = ChordDiagram.weightFour R (Fin.append (0 : Fin 3 → R) p) D := by
  show (fourTerm R 1 ⊔ oneTerm R 1).liftQ _ _ (Submodule.Quotient.mk (Finsupp.single D 1)) = _
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- The value of the functional on the class of a diagram of the basis. -/
theorem ReducedSpace.weightFour_of_reducedFourBasisIndex (p : Fin 3 → R) (j : Fin 3) :
    ReducedSpace.weightFour R p (ReducedSpace.of R (fourDiagram (reducedFourBasisIndex j)))
      = p j := by
  rw [ReducedSpace.weightFour_of, ← fourBasisIndex_natAdd, weightFour_fourBasisIndex,
    Fin.append_right]

/-- The classes of the three diagrams of the basis are linearly independent in the space of
unframed chord diagrams. -/
theorem ReducedSpace.linearIndependent_fourDiagram :
    LinearIndependent R fun j : Fin 3 =>
      ReducedSpace.of R (fourDiagram (reducedFourBasisIndex j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (ReducedSpace.weightFour R (Pi.single j 1)) hg
  simpa [ReducedSpace.weightFour_of_reducedFourBasisIndex, Pi.single_apply] using h

/-! ### The classes of the other diagrams -/

/-- The first eleven of the eighteen diagrams have class zero in the space of unframed chord
diagrams. -/
theorem ReducedSpace.of_fourDiagram_eq_zero {i : Fin 18} (hi : i.val ≤ 10) :
    ReducedSpace.of R (fourDiagram i) = 0 :=
  ReducedSpace.of_eq_zero_of_hasIsolatedChord R
    ((OnCircles.hasIsolatedChord_fourDiagram_iff i).mpr hi)

/-- The class of the diagram `0 1 0 1 2 3 2 3`, two pairs of crossing chords side by side, in the
basis of the space of unframed chord diagrams. -/
theorem ReducedSpace.of_fourDiagram_eleven :
    ReducedSpace.of R (fourDiagram 11) =
      (2 : ℤ) • ReducedSpace.of R (fourDiagram 12) - ReducedSpace.of R (fourDiagram 13) := by
  have h := congrArg (Space.toReduced R 1) (Space.of_fourDiagram_eleven R)
  simpa only [map_sub, map_zsmul, Space.toReduced_of] using h

/-- The class of the diagram `0 1 0 2 3 1 3 2` in the basis of the space of unframed chord
diagrams. -/
theorem ReducedSpace.of_fourDiagram_fourteen :
    ReducedSpace.of R (fourDiagram 14) =
      -ReducedSpace.of R (fourDiagram 12) + ReducedSpace.of R (fourDiagram 13) := by
  have h := congrArg (Space.toReduced R 1) (Space.of_fourDiagram_fourteen R)
  simpa only [map_add, map_sub, Space.toReduced_of,
    ReducedSpace.of_fourDiagram_eq_zero R (i := 3) (by decide), zero_sub] using h

/-- The class of the diagram `0 1 2 0 3 2 1 3` in the basis of the space of unframed chord
diagrams. -/
theorem ReducedSpace.of_fourDiagram_sixteen :
    ReducedSpace.of R (fourDiagram 16) =
      ReducedSpace.of R (fourDiagram 12) - ReducedSpace.of R (fourDiagram 13)
        + ReducedSpace.of R (fourDiagram 15) := by
  have h := congrArg (Space.toReduced R 1) (Space.of_fourDiagram_sixteen R)
  simpa only [map_add, map_sub, Space.toReduced_of] using h

/-- The class of the diagram `0 1 2 3 0 1 2 3`, in which every two chords cross, in the basis of
the space of unframed chord diagrams. -/
theorem ReducedSpace.of_fourDiagram_seventeen :
    ReducedSpace.of R (fourDiagram 17) =
      ReducedSpace.of R (fourDiagram 13) + ReducedSpace.of R (fourDiagram 15) := by
  have h := congrArg (Space.toReduced R 1) (Space.of_fourDiagram_seventeen R)
  simpa only [map_add, map_sub, map_zsmul, Space.toReduced_of,
    ReducedSpace.of_fourDiagram_eq_zero R (i := 1) (by decide),
    ReducedSpace.of_fourDiagram_eq_zero R (i := 3) (by decide), smul_zero, sub_zero,
    zero_add] using h

/-! ### The dimension -/

/-- The part of degree four of the space of unframed chord diagrams on the circle is spanned by
the classes of the three diagrams of the basis. -/
theorem ReducedSpace.degree_four_eq_span : ReducedSpace.degree R 1 4 =
    Submodule.span R
      (Set.range fun j : Fin 3 => ReducedSpace.of R (fourDiagram (reducedFourBasisIndex j))) := by
  have hmap : ReducedSpace.degree R 1 4 = (Space.degree R 1 4).map (Space.toReduced R 1) := by
    unfold ReducedSpace.degree Space.degree
    rw [Submodule.map_span, Set.image_image]
    rfl
  rw [hmap, Space.degree_four_eq_span, Submodule.map_span, ← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    show ReducedSpace.of R (fourDiagram (fourBasisIndex j)) ∈ _
    refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) j
    · rw [ReducedSpace.of_fourDiagram_eq_zero R (by fin_cases j <;> decide)]
      exact zero_mem _
    · rw [fourBasisIndex_natAdd]
      exact Submodule.subset_span ⟨j, rfl⟩
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨Fin.natAdd 3 j, congrArg (fun i => ReducedSpace.of R (fourDiagram i))
      (fourBasisIndex_natAdd j)⟩

/-- The space of unframed chord diagrams of order four on the circle is free of rank three:
`dim A₄ = 3`. -/
theorem ReducedSpace.finrank_degree_four [Nontrivial R] :
    Module.finrank R (ReducedSpace.degree R 1 4) = 3 := by
  rw [ReducedSpace.degree_four_eq_span,
    finrank_span_eq_card (ReducedSpace.linearIndependent_fourDiagram R)]
  rfl

end ChordDiagram
