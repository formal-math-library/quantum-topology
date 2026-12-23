/-
Tests of `Knot.IsGoussarovRelated`: the relation is an equivalence relation that contains the
isotopies, the moves and the inverse moves; the move `M_0` takes a clasp of two strands away;
the Borromean move `M_1` unknots a non-trivial knot, which the moves `M_2` do not unknot; the
moves `M_n` with `n ≥ 2` do not unknot the trefoil, since they keep the Vassiliev invariants of
order at most `n`.
-/
import Canon.Knot.GoussarovRelated
import Canon.Knot.GoussarovMove.Sanity
import Canon.Lemmas.Braid.CommutatorClosureJones
import Canon.Lemmas.Braid.ShortCircuitStabilise
import Canon.Lemmas.Knot.StandardSymmetries

namespace Knot.GoussarovRelatedSanity

open scoped Manifold

open Braid IsGoussarovMove

/-! ### The relation -/

/-- Every knot is related to itself: the empty sequence of moves. -/
theorem isGoussarovRelated_refl (n : ℕ)
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsGoussarovRelated n K K :=
  Relation.EqvGen.refl K

/-- The relation is symmetric: the sequence is read backwards, and the inverse of a move counts
as a move. -/
theorem isGoussarovRelated_symm {n : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGoussarovRelated n K₁ K₂) : IsGoussarovRelated n K₂ K₁ :=
  Relation.EqvGen.symm _ _ h

/-- The relation is transitive: two sequences are put one after the other. -/
theorem isGoussarovRelated_trans {n : ℕ}
    {K₁ K₂ K₃ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGoussarovRelated n K₁ K₂) (h' : IsGoussarovRelated n K₂ K₃) :
    IsGoussarovRelated n K₁ K₃ :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Isotopic knots are related by the moves `M_n`, for every `n`. -/
theorem isGoussarovRelated_of_isotopic (n : ℕ)
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K₁.IsotopicB K₂) : IsGoussarovRelated n K₁ K₂ :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- A single move `M_n` relates the two knots, in both orders. -/
theorem isGoussarovRelated_of_isGoussarovMove {n : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGoussarovMove n K₁ K₂) : IsGoussarovRelated n K₁ K₂ ∧ IsGoussarovRelated n K₂ K₁ :=
  ⟨Relation.EqvGen.rel _ _ (Or.inr h),
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr h))⟩

/-- The relation is the least equivalence relation on knots that contains the isotopies and the
moves `M_n`. -/
theorem isGoussarovRelated_le_of_equivalence {n : ℕ}
    {r : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Prop}
    (hr : Equivalence r) (hiso : ∀ K K', K.IsotopicB K' → r K K')
    (hmove : ∀ K K', IsGoussarovMove n K K' → r K K')
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGoussarovRelated n K₁ K₂) : r K₁ K₂ := by
  induction h with
  | rel K K' h => exact h.elim (hiso K K') (hmove K K')
  | refl K => exact hr.refl K
  | symm K K' _ ih => exact hr.symm ih
  | trans K K' K'' _ _ ih₁ ih₂ => exact hr.trans ih₁ ih₂

/-- Reversing both knots keeps them related. -/
theorem isGoussarovRelated_reverse {n : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGoussarovRelated n K₁ K₂) : IsGoussarovRelated n K₁.reverse K₂.reverse := by
  induction h with
  | rel K K' h =>
    exact h.elim (fun h => isGoussarovRelated_of_isotopic n (Link.IsotopicB.reverse h))
      fun h => (isGoussarovRelated_of_isGoussarovMove
        (GoussarovMoveSanity.isGoussarovMove_reverse h)).1
  | refl K => exact Relation.EqvGen.refl _
  | symm K K' _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans K K' K'' _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ### The move `M_0` -/

/-- The move `M_0` takes a clasp away: if a knot meets the box of the braids on two strands
exactly in the clasp of the two strands, the geometric braid of the square of the generator, and
a second knot meets the box in two vertical segments and is at the same point as the first at
every parameter at which one of them is outside the box, then the two knots are related by the
moves `M_0`. -/
theorem isGoussarovRelated_zero_of_clasp
    {k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : k₁.carrier ∩ braidBox 2 =
      geometricBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)))
    (h₂ : k₂.carrier ∩ braidBox 2 = geometricBraid ([] : List (Fin (2 - 1) × Bool)))
    (hout : ∀ t : ℝ, k₁ 0 t ∉ braidBox 2 ∨ k₂ 0 t ∉ braidBox 2 → k₁ 0 t = k₂ 0 t) :
    IsGoussarovRelated 0 k₁ k₂ :=
  (isGoussarovRelated_of_isGoussarovMove
    (GoussarovMoveSanity.isGoussarovMove_of_inPosition ⟨h₁, h₂, hout⟩)).1

/-- The clasp of the first two of three strands does not permute the strands. -/
theorem strandPerm_clasp :
    strandPerm ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool)) = 1 := by
  decide

/-- A point with first coordinate between `-1 / 2` and `3 / 2` is in the box of the braids on two
strands as soon as it is in the box of the braids on three strands. -/
theorem mem_braidBox_two {x y z : ℝ} :
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) ∈ braidBox (0 + 2) ↔
      -1 / 2 ≤ x ∧ x ≤ 3 / 2 ∧ -1 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 := by
  show (-1 / 2 ≤ x ∧ x ≤ ((0 + 2 : ℕ) : ℝ) - 1 / 2 ∧ -1 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1) ↔ _
  norm_num

/-- **The move `M_0` in a real knot.**  The serpentine closure of the clasp of the first two of
three strands meets the box of the braids on two strands exactly in the tangle `B_0`, the third
strand being outside this box; the serpentine closure of the empty word has two vertical
segments there and is the same curve elsewhere.  So the two knots are in position for the move
`M_0` and are related by the moves `M_0`.  Both are trivial knots: the clasp sits next to a
closing arc. -/
theorem isGoussarovRelated_zero_serpentine :
    InPosition 0 (Serpentine.serpentine [(0, true), (0, true)] strandPerm_clasp)
        (Serpentine.serpentine [] strandPerm_nil) ∧
      IsGoussarovRelated 0 (Serpentine.serpentine [(0, true), (0, true)] strandPerm_clasp)
        (Serpentine.serpentine [] strandPerm_nil) := by
  have h : 0 + 2 - 1 ≤ 3 - 1 := by norm_num
  have hW : ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool)) =
      (brunnianWord 0).map (Prod.map (Fin.castLE h) id) := rfl
  have hsub : braidBox (0 + 2) ⊆ braidBox 3 := by
    intro p hp
    refine ⟨hp.1, ?_, hp.2.2⟩
    have h2 : p 0 ≤ ((0 + 2 : ℕ) : ℝ) - 1 / 2 := hp.2.1
    show p 0 ≤ ((3 : ℕ) : ℝ) - 1 / 2
    norm_num at h2 ⊢
    linarith
  have hpos : InPosition 0 (Serpentine.serpentine [(0, true), (0, true)] strandPerm_clasp)
      (Serpentine.serpentine [] strandPerm_nil) := by
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · rw [← Set.inter_eq_self_of_subset_right hsub, ← Set.inter_assoc,
        Serpentine.serpentine_carrier_inter_braidBox, hW,
        geometricBraid_map_castLE_inter h (by norm_num) (brunnianWord 0)]
    · rw [← Set.inter_eq_self_of_subset_right hsub, ← Set.inter_assoc,
        Serpentine.serpentine_carrier_inter_braidBox]
      exact geometricBraid_map_castLE_inter h (by norm_num)
        ([] : List (Fin (0 + 2 - 1) × Bool))
    · rw [Serpentine.serpentine_apply, Serpentine.serpentine_apply] at ht ⊢
      by_cases hout : Serpentine.height (Real.sin t) ≤ 0 ∨ 1 ≤ Serpentine.height (Real.sin t)
      · rw [Serpentine.curve_of_height strandPerm_clasp hout, Serpentine.curve_nil]
      · rw [not_or, not_le, not_le] at hout
        rcases Serpentine.xi_cases' (Real.cos_sq_add_sin_sq t) hout.1.le hout.2.le with
          ⟨j, hj⟩ | hj
        · rw [Serpentine.curve_of_xi_eq _ j hj, Serpentine.curve_of_xi_eq [] j hj] at ht ⊢
          rcases Nat.lt_or_ge j.val (0 + 2) with hj2 | hj2
          · exfalso
            rw [hW, strand_map_castLE_of_lt h _ j hj2, strand_nil, mem_braidBox_two,
              mem_braidBox_two] at ht
            have hre : ∀ τ : ℝ, 0 ≤ (strand (brunnianWord 0) ⟨j.val, hj2⟩ τ).re ∧
                (strand (brunnianWord 0) ⟨j.val, hj2⟩ τ).re ≤ 1 := fun τ => by
              have := strand_re_mem (brunnianWord 0) ⟨j.val, hj2⟩ τ
              norm_num at this
              exact this
            have him := fun τ : ℝ =>
              abs_le.1 (strand_abs_im_le (brunnianWord 0) ⟨j.val, hj2⟩ τ)
            have hjr : (j.val : ℝ) ≤ 1 := by
              have : j.val ≤ 1 := by omega
              exact_mod_cast this
            have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
            rcases ht with ht | ht
            · generalize (((brunnianWord 0).map (Prod.map (Fin.castLE h) id)).length : ℝ) *
                (1 - Serpentine.height (Real.sin t)) = τ at ht
              exact ht ⟨by linarith [(hre τ).1], by linarith [(hre τ).2],
                by linarith [(him τ).1], by linarith [(him τ).2], hout.1.le, hout.2.le⟩
            · refine ht ⟨?_, ?_, ?_, ?_, hout.1.le, hout.2.le⟩ <;> simp <;> linarith
          · rw [hW, strand_map_castLE_of_le h _ j hj2, strand_nil]
        · rw [Serpentine.curve_of_xi_eq_three _ hj, Serpentine.curve_of_xi_eq_three [] hj]
  exact ⟨hpos, (isGoussarovRelated_of_isGoussarovMove
    (GoussarovMoveSanity.isGoussarovMove_of_inPosition hpos)).1⟩

/-! ### The Borromean move -/

/-- **A real instance.**  The serpentine closure of the word of `B_1`, a non-trivial knot that
contains the Borromean tangle, is related to the unknot by the moves `M_1`, although the two
knots are not isotopic: one Borromean move unknots it. -/
theorem isGoussarovRelated_serpentine_unknot :
    IsGoussarovRelated 1
        (Serpentine.serpentine (brunnianWord 1) GoussarovMoveSanity.strandPerm_brunnianWord_one)
        unknot ∧
      ¬ (Serpentine.serpentine (brunnianWord 1)
        GoussarovMoveSanity.strandPerm_brunnianWord_one).IsotopicB unknot :=
  ⟨(isGoussarovRelated_of_isGoussarovMove
    GoussarovMoveSanity.isGoussarovMove_serpentine_unknot).1,
    GoussarovMoveSanity.not_isotopic_serpentine_unknot⟩

/-- The inverse move counts: the unknot is related to the serpentine closure of the word of
`B_1` by the moves `M_1`. -/
theorem isGoussarovRelated_unknot_serpentine :
    IsGoussarovRelated 1 unknot
      (Serpentine.serpentine (brunnianWord 1) GoussarovMoveSanity.strandPerm_brunnianWord_one) :=
  isGoussarovRelated_symm isGoussarovRelated_serpentine_unknot.1

/-- A sequence of two moves with an isotopy between them: the serpentine closure of the word of
`B_1` is related to its reverse, through the unknot and the reversed unknot. -/
theorem isGoussarovRelated_serpentine_reverse :
    IsGoussarovRelated 1
      (Serpentine.serpentine (brunnianWord 1) GoussarovMoveSanity.strandPerm_brunnianWord_one)
      (Serpentine.serpentine (brunnianWord 1)
        GoussarovMoveSanity.strandPerm_brunnianWord_one).reverse :=
  isGoussarovRelated_trans isGoussarovRelated_serpentine_unknot.1
    (isGoussarovRelated_trans (isGoussarovRelated_of_isotopic 1 unknot_isotopic_reverse)
      (isGoussarovRelated_symm
        (isGoussarovRelated_reverse isGoussarovRelated_serpentine_unknot.1)))

/-! ### The moves and the Vassiliev invariants -/

/-- Knots related by the moves `M_n` have the same Vassiliev invariants of order at most `n`. -/
theorem eq_of_isGoussarovRelated {A : Type*} [AddCommGroup A] {n : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE n v)
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGoussarovRelated n K₁ K₂) : v K₁ = v K₂ :=
  GoussarovMoveSanity.eq_of_eqvGen_isGoussarovMove hv h

open LaurentPolynomial in
/-- **The index matters.**  The serpentine closure of the word of `B_1`, which one move `M_1`
takes to the unknot, is not related to the unknot by the moves `M_2`: the coefficient of `h ^ 2`
in the Jones polynomial at `t = e ^ h`, a Vassiliev invariant of order at most `2`, is `-3` on
this knot, whose diagram with eight crossings has the Jones polynomial of the knot `6_3`, and
`0` on the unknot. -/
theorem not_isGoussarovRelated_two_serpentine_unknot :
    ¬ IsGoussarovRelated 2
      (Serpentine.serpentine (brunnianWord 1) GoussarovMoveSanity.strandPerm_brunnianWord_one)
      unknot := by
  intro h
  obtain ⟨v, hv, hval, h0, -, -⟩ := Link.Sanity.exists_isVassilievOfOrderLE_two_jones
  have e := eq_of_isGoussarovRelated hv h
  have hw := GoussarovMoveSanity.strandPerm_brunnianWord_one
  have hD : CommutatorClosure.diagram.IsDiagramOf CommutatorClosure.orientation
      (Serpentine.serpentine (brunnianWord 1) hw) :=
    (CommutatorClosure.isDiagramOf (k := 1) le_rfl
      (Serpentine.serpentine_carrier_inter_braidBox _ hw)
      (fun p hp hbox => by
        obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hp
        exact Serpentine.curve_apply_one_of_notMem hw hbox)
      (fun j hj => by
        obtain rfl : j = 0 := by omega
        simpa using Serpentine.serpentine_arc_top _ hw)
      (fun j hj => by
        obtain rfl : j = 0 := by omega
        simpa using Serpentine.serpentine_arc_bottom _ hw)
      (by simpa using Serpentine.serpentine_arc_back _ hw)).of_isotopic
      (Link.isotopic_mapEquiv_rotX _ _).symm
  have e3 : (3 : ℤ[T;T⁻¹]) = 1 + 1 + 1 := by norm_num
  rw [h0, hval _ _ _ hD, CommutatorClosure.jones_diagram, e3] at e
  simp only [two_mul, map_add, map_sub, map_neg, map_one,
    LaurentPolynomial.coeff_expExpansion_T, PowerSeries.coeff_one] at e
  norm_num [Nat.factorial] at e

/-- **Knots that are not related.**  For `n ≥ 2` the left-handed trefoil is not related to the
unknot by the moves `M_n`: the coefficient of `h ^ 2` in the Jones polynomial at `t = e ^ h` is
a Vassiliev invariant of order at most `2` that tells them apart. -/
theorem not_isGoussarovRelated_leftTrefoil_unknot {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsGoussarovRelated n leftTrefoil unknot :=
  GoussarovMoveSanity.not_eqvGen_isGoussarovMove_leftTrefoil_unknot hn

/-- For `n ≥ 2` the two trefoils are not related by the moves `M_n` to the unknot, and no single
move `M_n` or isotopy leads from the left-handed trefoil to the unknot. -/
theorem not_isGoussarovMove_leftTrefoil_unknot {n : ℕ} (hn : 2 ≤ n) :
    ¬ leftTrefoil.IsotopicB unknot ∧ ¬ IsGoussarovMove n leftTrefoil unknot :=
  ⟨fun h => not_isGoussarovRelated_leftTrefoil_unknot hn (isGoussarovRelated_of_isotopic n h),
    fun h => not_isGoussarovRelated_leftTrefoil_unknot hn
      (isGoussarovRelated_of_isGoussarovMove h).1⟩

end Knot.GoussarovRelatedSanity
