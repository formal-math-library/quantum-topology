import Canon.Jacobi.Encircling
import Canon.Jacobi.Product
import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Jacobi.TripodOrderings
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.SymmetrizationValue
import Canon.Lemmas.Jacobi.Wheeling.Bijective
import Canon.Lemmas.Jacobi.Wheeling.LegGrading
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the encircling map

* The value on a diagram with `n` legs is the sum of the `n!` diagrams with the legs on the
  circle in all orders, on the formal combinations and on the space of open diagrams; the second
  map is the first one read on the quotient, and the first one kills the relations: it respects
  the identification of diagrams, the antisymmetry relation and the IHX relation.
* The total coefficient of the diagrams without trivalent vertices in the value on such a
  diagram with `n` legs is `n!`: a sum is taken, not an average.
* In characteristic zero the value on a diagram with `n` legs is `n!` times its symmetrization,
  and the map is a linear bijection from the open diagrams onto the diagrams on the circle.
* The empty diagram goes to the circle with nothing attached, which is not zero; the strut goes
  to twice the circle with one chord; two struts go to sixteen times the two chords side by
  side plus eight times the two crossing chords; the wheel with two spokes goes to four times
  the difference of these two chord diagrams.
* The tripod goes to three times the tripod on the circle plus three times the tripod with the
  cyclic order at its vertex reversed, which is zero by the antisymmetry relation, although the
  tripod on the circle is not zero.
-/

noncomputable section

namespace Jacobi

namespace EncirclingSanity

open TangleSpace TangleDiagram

section general

variable (k : Type*) [Field k]

/-- The value of `χ` on a diagram with `n` legs: the sum of the `n!` diagrams with these legs
on the circle in all orders. -/
theorem encircling_single (C : TangleDiagram Unit) :
    encircling k (Finsupp.single C 1) =
      ((C.legs ()).permutations.map fun l =>
        of k (fun _ : Unit => SiteKind.circle) (C.setLegs () l)).sum := by
  simp only [encircling, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
  rfl

/-- The value of `χ̄` on the class of a diagram with `n` legs: the sum of the `n!` diagrams
with these legs on the circle in all orders. -/
theorem encirclingBar_of (C : TangleDiagram Unit) :
    encirclingBar k (of k _ C) =
      ((C.legs ()).permutations.map fun l =>
        of k (fun _ : Unit => SiteKind.circle) (C.setLegs () l)).sum :=
  lift_of _ _ _ _ _ _ C

/-- The map `χ̄` is the map `χ` read on the quotient: `χ` is `χ̄` after the quotient map. -/
theorem encirclingBar_mk (x : TangleDiagram Unit →₀ k) :
    encirclingBar k (OpenSpace.mk k x) = encircling k x :=
  rfl

/-- The map `χ` kills the relations of the space of open diagrams. -/
theorem encircling_eq_zero_of_mem_span_relators (x : TangleDiagram Unit →₀ k)
    (hx : x ∈ Submodule.span k (TangleSpace.relators k (fun _ : Unit => SiteKind.asterisk))) :
    encircling k x = 0 := by
  rw [← encirclingBar_mk]
  have h : OpenSpace.mk k x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [h, map_zero]

/-- The map `χ` takes the same value on two presentations of one diagram. -/
theorem encircling_single_of_iso {C E : TangleDiagram Unit}
    (h : Iso (fun _ : Unit => SiteKind.asterisk) C E) :
    encircling k (Finsupp.single E 1) = encircling k (Finsupp.single C 1) :=
  congrArg (encirclingBar k) (of_iso h)

/-- The map `χ` respects the antisymmetry relation: exchanging two half-edges at a trivalent
vertex changes the sign of the value. -/
theorem encircling_single_swapSlots (C : TangleDiagram Unit) (v : C.V) {i j : Fin 3}
    (hij : i ≠ j) :
    encircling k (Finsupp.single (C.swapSlots v i j) 1) = - encircling k (Finsupp.single C 1) :=
  (congrArg (encirclingBar k) (of_swapSlots C v hij)).trans (map_neg _ _)

/-- The map `χ` respects the IHX relation. -/
theorem encircling_single_ihx (C : TangleDiagram Unit) {v w : C.V}
    (hC : C.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    encircling k (Finsupp.single C 1) =
      encircling k (Finsupp.single (C.ihxSwap v w 1 hC (by decide)) 1) +
        encircling k (Finsupp.single (C.ihxSwap v w 2 hC (by decide)) 1) :=
  (congrArg (encirclingBar k) (of_ihx C hC hvw)).trans (map_add _ _ _)

/-- The value on a diagram, as a sum over the orders of its legs with the coefficient one. -/
theorem encirclingBar_of_eq_orderingSum (C : TangleDiagram Unit) :
    encirclingBar k (of k _ C) =
      orderingSum (fun _ : Unit => SiteKind.circle) () (fun _ => (1 : k)) C := by
  rw [encirclingBar_of, orderingSum, one_smul]

/-- The total coefficient of the diagrams without trivalent vertices in the value on such a
diagram with `n` legs is `n!`: the value is a sum of `n!` diagrams, not their average. -/
theorem vertexFree_encirclingBar_of (C : TangleDiagram Unit) (hC : Fintype.card C.V = 0) :
    vertexFree k (fun _ : Unit => SiteKind.circle) (Fintype.card C.L)
      (encirclingBar k (of k _ C)) = ((C.numLegs ()).factorial : k) := by
  rw [encirclingBar_of_eq_orderingSum, vertexFree_orderingSum _ C hC, one_mul]

/-- A diagram with at most two legs goes to the diagram with its legs on the circle, once for
each of the orders of the legs: two points on a circle have one cyclic order. -/
theorem encirclingBar_of_numLegs_le_two (C : TangleDiagram Unit) (hn : C.numLegs () ≤ 2) :
    encirclingBar k (of k _ C) =
      ((C.numLegs ()).factorial : k) • of k (fun _ : Unit => SiteKind.circle) C := by
  rw [encirclingBar_of_eq_orderingSum, orderingSum_of_numLegs_le_two _ rfl C hn, one_mul]

/-- The map keeps the degree: the part of degree `n` goes into the part of degree `n`. -/
theorem encirclingBar_mem_degreePart (n : ℕ) (x : OpenSpace k)
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) n) :
    encirclingBar k x ∈ degreePart k (fun _ : Unit => SiteKind.circle) n := by
  have key : degreePart k (fun _ : Unit => SiteKind.asterisk) n ≤
      (degreePart k (fun _ : Unit => SiteKind.circle) n).comap (encirclingBar k) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨C, hC, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, encirclingBar_of]
    refine list_sum_mem fun y hy => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
    exact Submodule.subset_span ⟨C.setLegs () l, hC, rfl⟩
  exact key hx

variable [CharZero k]

/-- In characteristic zero the value on a diagram with `n` legs is `n!` times the symmetrization
of the diagram, the average over the orders of its legs on the circle. -/
theorem encirclingBar_of_eq_smul_symmetrizationAt (C : TangleDiagram Unit) :
    encirclingBar k (of k _ C) =
      ((C.numLegs ()).factorial : k) •
        symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (of k _ C) := by
  have h : symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) (of k _ C) =
        ((C.numLegs ()).factorial : k)⁻¹ • ((C.legs ()).permutations.map fun l =>
          of k (fun _ : Unit => SiteKind.circle) (C.setLegs () l)).sum :=
    lift_of _ _ _ _ _ _ C
  rw [h, encirclingBar_of, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]

/-- In characteristic zero the map `χ̄` is the symmetrization map after the operator that
multiplies the diagrams with `n` legs by `n!`. -/
theorem encirclingBar_eq_comp_legWeight :
    encirclingBar k =
      symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) ∘ₗ
        legWeight k (fun _ : Unit => SiteKind.asterisk) () rfl fun n => (n.factorial : k) :=
  hom_ext fun C => by
    rw [LinearMap.comp_apply, legWeight_of, map_smul, encirclingBar_of_eq_smul_symmetrizationAt]

/-- In characteristic zero the map `χ̄` is a linear bijection from the space of open diagrams
onto the space of diagrams on the circle. -/
theorem encirclingBar_bijective : Function.Bijective (encirclingBar k) := by
  have h1 : legWeight k (fun _ : Unit => SiteKind.asterisk) () rfl (fun n => (n.factorial : k)) ∘ₗ
      legWeight k (fun _ : Unit => SiteKind.asterisk) () rfl (fun n => (n.factorial : k)⁻¹) =
        LinearMap.id :=
    hom_ext fun C => by
      rw [LinearMap.comp_apply, legWeight_of, map_smul, legWeight_of, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul,
        LinearMap.id_apply]
  have h2 : legWeight k (fun _ : Unit => SiteKind.asterisk) () rfl
      (fun n => (n.factorial : k)⁻¹) ∘ₗ
      legWeight k (fun _ : Unit => SiteKind.asterisk) () rfl (fun n => (n.factorial : k)) =
        LinearMap.id :=
    hom_ext fun C => by
      rw [LinearMap.comp_apply, legWeight_of, map_smul, legWeight_of, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul,
        LinearMap.id_apply]
  have h3 : Function.Bijective
      (legWeight k (fun _ : Unit => SiteKind.asterisk) () rfl fun n => (n.factorial : k)) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨_, fun x => LinearMap.congr_fun h2 x, fun x => LinearMap.congr_fun h1 x⟩
  rw [encirclingBar_eq_comp_legWeight, LinearMap.coe_comp]
  exact (symmetrizationAt_bijective_of_circle ⟨Or.inl rfl, rfl⟩
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)).comp h3

end general

section examples

open SmallDiagram

/-- The empty diagram goes to the circle with nothing attached: it has one order of its legs,
the empty one. -/
theorem encircling_single_empty :
    encircling ℚ (Finsupp.single (TangleDiagram.empty Unit) 1) =
      of ℚ (fun _ : Unit => SiteKind.circle) (TangleDiagram.empty Unit) := by
  rw [encircling_single]
  have h : (TangleDiagram.empty Unit).legs () = [] := rfl
  rw [h, List.permutations_nil, List.map_singleton, List.sum_singleton, ← h, setLegs_self]

/-- The class of the empty diagram goes to the circle with nothing attached. -/
theorem encirclingBar_empty :
    encirclingBar ℚ (of ℚ _ (TangleDiagram.empty Unit)) =
      of ℚ (fun _ : Unit => SiteKind.circle) (TangleDiagram.empty Unit) :=
  encircling_single_empty

/-- The value on the empty diagram is not zero. -/
theorem encirclingBar_empty_ne_zero :
    encirclingBar ℚ (of ℚ _ (TangleDiagram.empty Unit)) ≠ 0 := by
  rw [encirclingBar_empty]
  exact of_ne_zero_of_card_eq_zero ℚ _ (TangleDiagram.empty Unit) rfl

/-- The strut has two legs, hence two orders, and both give the circle with one chord: the
value is twice this chord diagram. -/
theorem encirclingBar_strut :
    encirclingBar ℚ (of ℚ _ strut) = (2 : ℚ) • of ℚ (fun _ : Unit => SiteKind.circle) strut := by
  have h : strut.numLegs () = 2 := rfl
  rw [encirclingBar_of_numLegs_le_two ℚ strut (by decide), h]
  norm_num [Nat.factorial]

/-- The value on the strut is not the circle with one chord: the orders of the legs are summed
over, they are neither averaged nor is one of them chosen. -/
theorem encirclingBar_strut_ne :
    encirclingBar ℚ (of ℚ _ strut) ≠ of ℚ (fun _ : Unit => SiteKind.circle) strut := by
  rw [encirclingBar_strut, two_smul]
  exact fun h => of_ne_zero_of_card_eq_zero ℚ _ strut rfl (add_eq_left.mp h)

/-- Two struts have four legs, hence twenty-four orders: sixteen give two chords side by side
and eight give two crossing chords. -/
theorem encirclingBar_parallelChords :
    encirclingBar ℚ (of ℚ _ parallelChords) =
      (16 : ℚ) • of ℚ (fun _ : Unit => SiteKind.circle) parallelChords +
        (8 : ℚ) • of ℚ (fun _ : Unit => SiteKind.circle) crossedChords := by
  rw [encirclingBar_of_eq_orderingSum, orderingSum_parallelChords, one_smul,
    ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ]
  norm_num

/-- The wheel with two spokes goes to four times the difference of the two chord diagrams with
two chords. -/
theorem encirclingBar_wheelDiagram_two :
    encirclingBar ℚ (of ℚ _ (wheelDiagram 2)) =
      (4 : ℚ) • (of ℚ (fun _ : Unit => SiteKind.circle) parallelChords -
        of ℚ (fun _ : Unit => SiteKind.circle) crossedChords) := by
  have h : (wheelDiagram 2).numLegs () = 2 := rfl
  rw [encirclingBar_of_numLegs_le_two ℚ (wheelDiagram 2) (by decide), of_wheelDiagram_two,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, h]
  norm_num [Nat.factorial]

/-- The tripod has three legs, hence six orders: three give the tripod on the circle, and three
give the tripod with two half-edges at its vertex exchanged, that is, with the other cyclic
order at the vertex. -/
theorem encircling_single_tripod_eq :
    encircling ℚ (Finsupp.single tripod 1) =
      (3 : ℚ) • of ℚ (fun _ : Unit => SiteKind.circle) tripod +
        (3 : ℚ) • of ℚ (fun _ : Unit => SiteKind.circle) (tripod.swapSlots () 0 1) := by
  rw [encircling_single]
  refine sum_of_setLegs_tripod.trans ?_
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ]
  norm_num

/-- The tripod goes to zero: its six orders cancel in pairs by the antisymmetry relation. The
tripod on the circle itself is not zero, so the map `χ` does not vanish on it term by term. -/
theorem encircling_single_tripod :
    encircling ℚ (Finsupp.single tripod 1) = 0 ∧
      of ℚ (fun _ : Unit => SiteKind.circle) tripod ≠ 0 := by
  refine ⟨(encircling_single ℚ tripod).trans sum_of_setLegs_tripod_eq_zero, ?_⟩
  rw [of_tripod_eq_sub]
  exact of_parallelChords_sub_of_crossedChords_ne_zero ℚ

/-- Over the rationals the map `χ̄` is a bijection, and it is not the symmetrization map: the
two differ on the strut. -/
theorem encirclingBar_ne_symmetrizationAt :
    encirclingBar ℚ ≠
      symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) := by
  intro h
  have h1 := encirclingBar_of_eq_smul_symmetrizationAt ℚ strut
  rw [← h, encirclingBar_strut] at h1
  have h2 : ((strut.numLegs ()).factorial : ℚ) = 2 := by
    have h : strut.numLegs () = 2 := rfl
    rw [h]
    norm_num [Nat.factorial]
  rw [h2, smul_smul] at h1
  have h3 : ((2 : ℚ) - 2 * 2) • of ℚ (fun _ : Unit => SiteKind.circle) strut = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h1
  rcases smul_eq_zero.mp h3 with h4 | h4
  · norm_num at h4
  · exact of_ne_zero_of_card_eq_zero ℚ _ strut rfl h4

end examples

end EncirclingSanity

end Jacobi

end
