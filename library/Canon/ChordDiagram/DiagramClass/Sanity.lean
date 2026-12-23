/-
Tests for the class of a chord diagram in the space of unframed chord diagrams.
-/
import Canon.ChordDiagram.DiagramClass
import Canon.ChordDiagram.WeightFunctional
import Canon.Lemmas.ChordDiagram.CrossWeight
import Canon.Lemmas.ChordDiagram.ChainWeight

/-!
# Tests for the class of a chord diagram

The relations. A linear functional on the space `A_n` of unframed chord diagrams of order `n`,
evaluated at the classes of the chord diagrams with `n` chords, is an unframed weight system: it
satisfies the four-term relations and vanishes on the diagrams with an isolated chord. The
classes span `A_n`, and the class of a diagram with an isolated chord is zero.

Small orders. In order one every class is zero. In order two the class of two chords that do not
cross is zero, and the class of two crossing chords spans `A_2`. In order three the four-term
relation makes the class of three chords that cross one another twice the class of a chord
crossing two others; the three other diagrams have an isolated chord, so the class of a chord
crossing two others spans `A_3`.

The duality. The functional of an unframed weight system takes at the class of a diagram the
value of the weight system at the diagram, and a linear map on `A_n` is known from its values
at the classes. The weight systems of order two and three with the values one at two crossing
chords, and one and two at the two diagrams of order three without isolated chord, show that
the classes that span `A_2` and `A_3` are not zero.

The class of a diagram is the class `ReducedSpace.of` of the diagram in the space of all orders.
-/

namespace ChordDiagram
namespace DiagramClassSanity

open Finsupp

/-! ### The relations -/

section Relations

variable (R : Type*) [CommRing R] (n : ℕ)

/-- Every linear functional on the space of unframed chord diagrams of order `n`, evaluated at
the classes of the chord diagrams with `n` chords, is an unframed weight system: its values
satisfy the four-term relations and vanish on the diagrams with an isolated chord. -/
theorem apply_unframedClass_mem_unframedWeightSystem
    (φ : Module.Dual R (ReducedSpace.degree R 1 n)) :
    (fun D => φ (unframedClass R n D)) ∈ unframedWeightSystem R n :=
  apply_class_mem_unframedWeightSystem R n φ

/-- The classes of the chord diagrams with `n` chords span the space of unframed chord diagrams
of order `n`. -/
theorem span_range_unframedClass :
    Submodule.span R (Set.range (unframedClass R n)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨x, hx⟩ -
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    exact Submodule.subset_span ⟨⟨D, hD⟩, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add y z hy hz ihy ihz =>
    have e : (⟨y + z, Submodule.add_mem _ hy hz⟩ : ReducedSpace.degree R 1 n)
        = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    rw [e]
    exact Submodule.add_mem _ ihy ihz
  | smul c y hy ihy =>
    have e : (⟨c • y, Submodule.smul_mem _ c hy⟩ : ReducedSpace.degree R 1 n)
        = c • ⟨y, hy⟩ := rfl
    rw [e]
    exact Submodule.smul_mem _ c ihy

/-- The one-term relation: the class of a chord diagram with an isolated chord is zero. -/
theorem unframedClass_eq_zero_of_hasIsolatedChord (D : {D : OnCircles 1 // D.order = n})
    (h : D.1.HasIsolatedChord) : unframedClass R n D = 0 :=
  Subtype.ext ((Submodule.Quotient.mk_eq_zero (fourTerm R 1 ⊔ oneTerm R 1)).mpr
    (Submodule.mem_sup_right (Submodule.subset_span ⟨D.1, h, rfl⟩)))

end Relations

/-! ### Order one, two and three -/

/-- In order one every class is zero: the only chord diagram with one chord has an isolated
chord. -/
theorem unframedClass_order_one (R : Type*) [CommRing R]
    (D : {D : OnCircles 1 // D.order = 1}) :
    unframedClass R 1 D = 0 := by
  refine unframedClass_eq_zero_of_hasIsolatedChord R 1 D ?_
  obtain ⟨D, hD⟩ := D
  have hD' : D = OnCircles.mk ![[0, 0]] (by decide) := by
    rw [← OnCircles.mem_ofOrder,
      show OnCircles.ofOrder 1 1 = {OnCircles.mk ![[0, 0]] (by decide)} by decide] at hD
    exact Finset.mem_singleton.mp hD
  subst hD'
  exact (show (OnCircles.mk (k := 1) ![[0, 0]] (by decide)).HasIsolatedChord by decide)

/-- The class of the diagram of two chords that do not cross is zero. -/
theorem unframedClass_parallel_eq_zero (R : Type*) [CommRing R] :
    unframedClass R 2 ⟨OnCircles.mk ![[0, 0, 1, 1]] (by decide), by decide⟩ = 0 :=
  unframedClass_eq_zero_of_hasIsolatedChord R 2 _ (by decide)

/-- In order two every class is zero or the class of the diagram of two crossing chords: the
space of unframed chord diagrams of order two is spanned by that class. -/
theorem unframedClass_order_two (R : Type*) [CommRing R]
    (D : {D : OnCircles 1 // D.order = 2}) :
    unframedClass R 2 D = 0 ∨
      unframedClass R 2 D
        = unframedClass R 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩ := by
  obtain ⟨D, hD⟩ := D
  have hD' : D = OnCircles.mk ![[0, 1, 0, 1]] (by decide)
      ∨ D = OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
    have h2 := hD
    rw [← OnCircles.mem_ofOrder,
      show OnCircles.ofOrder 1 2 = {OnCircles.mk ![[0, 1, 0, 1]] (by decide),
        OnCircles.mk ![[0, 0, 1, 1]] (by decide)} by decide] at h2
    simpa using h2
  rcases hD' with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (unframedClass_parallel_eq_zero R)

/-- The class of the diagram of two crossing chords spans the space of unframed chord diagrams
of order two. -/
theorem span_unframedClass_cross (R : Type*) [CommRing R] :
    Submodule.span R {unframedClass R 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩}
      = ⊤ := by
  rw [← span_range_unframedClass R 2]
  refine le_antisymm (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨_, rfl⟩))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨D, rfl⟩
  rcases unframedClass_order_two R D with h | h
  · rw [h]
    exact Submodule.zero_mem _
  · rw [h]
    exact Submodule.subset_span rfl

/-- The four-term relation in order three, with the one-term relation: the class of the diagram
of three chords that cross one another is twice the class of the diagram in which one chord
crosses the two others, which do not cross. -/
theorem unframedClass_triangle_eq_two_smul_chain (R : Type*) [CommRing R] :
    (unframedClass R 3 ⟨OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide), by decide⟩ :
        ReducedSpace.degree R 1 3)
      = (2 : R) •
        unframedClass R 3 ⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩ := by
  have h₁ : IsCode (insertAt ![[1, 0, 1, 0, 2]] 0 0 2) := by decide
  have h₂ : IsCode (insertAfter ![[1, 0, 1, 0, 2]] 0 0 2) := by decide
  have h₃ : IsCode (insertAt ![[1, 0, 1, 0, 2]] 0 2 2) := by decide
  have h₄ : IsCode (insertAfter ![[1, 0, 1, 0, 2]] 0 2 2) := by decide
  have hmem : single (OnCircles.mk _ h₁) (1 : R) - single (OnCircles.mk _ h₂) 1
      + single (OnCircles.mk _ h₃) 1 - single (OnCircles.mk _ h₄) 1 ∈ fourTerm R 1 :=
    Submodule.subset_span
      ⟨_, 1, 2, 0, 0, 0, 2, h₁, h₂, h₃, h₄, by decide, by decide, by decide, rfl⟩
  have e0 : OnCircles.mk _ h₁ = OnCircles.mk ![[0, 0, 1, 2, 1, 2]] (by decide) :=
    Subtype.ext (show codes _ = codes _ by decide)
  have e1 : OnCircles.mk _ h₂ = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) :=
    Subtype.ext (show codes _ = codes _ by decide)
  have e2 : OnCircles.mk _ h₃ = OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide) :=
    Subtype.ext (show codes _ = codes _ by decide)
  have e3 : OnCircles.mk _ h₄ = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) :=
    Subtype.ext (show codes _ = codes _ by decide)
  rw [e0, e1, e2, e3] at hmem
  have h1 : single (OnCircles.mk (k := 1) ![[0, 0, 1, 2, 1, 2]] (by decide)) (1 : R)
      ∈ oneTerm R 1 := Submodule.subset_span ⟨_, by decide, rfl⟩
  have h := (Submodule.Quotient.mk_eq_zero (fourTerm R 1 ⊔ oneTerm R 1)).mpr
    (Submodule.add_mem _ (Submodule.mem_sup_left hmem)
      (Submodule.neg_mem _ (Submodule.mem_sup_right h1)))
  apply Subtype.ext
  rw [Submodule.coe_smul]
  change (Submodule.Quotient.mk (single (OnCircles.mk (k := 1) ![[0, 1, 2, 0, 1, 2]] (by decide))
      (1 : R)) : ReducedSpace R 1)
    = (2 : R) • (Submodule.Quotient.mk (single (OnCircles.mk (k := 1) ![[0, 1, 0, 2, 1, 2]]
      (by decide)) (1 : R)) : ReducedSpace R 1)
  rw [← sub_eq_zero, ← h, two_smul]
  simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_neg]
  abel

/-- In order three every class is zero, the class of the diagram in which one chord crosses the
two others, or twice that class: of the five chord diagrams with three chords, three have an
isolated chord, so the space of unframed chord diagrams of order three is spanned by that
class. -/
theorem unframedClass_order_three (R : Type*) [CommRing R]
    (D : {D : OnCircles 1 // D.order = 3}) :
    unframedClass R 3 D = 0 ∨
      unframedClass R 3 D
        = unframedClass R 3 ⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩ ∨
      unframedClass R 3 D
        = (2 : R) •
          unframedClass R 3 ⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩ := by
  obtain ⟨D, hD⟩ := D
  have h3 := hD
  rw [← OnCircles.mem_ofOrder,
    show OnCircles.ofOrder 1 3 = {OnCircles.mk ![[0, 0, 1, 1, 2, 2]] (by decide),
      OnCircles.mk ![[0, 0, 1, 2, 2, 1]] (by decide),
      OnCircles.mk ![[0, 0, 1, 2, 1, 2]] (by decide),
      OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide),
      OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide)} by decide +kernel] at h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  rcases h3 with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (unframedClass_eq_zero_of_hasIsolatedChord R 3 _
      (show (OnCircles.mk (k := 1) ![[0, 0, 1, 1, 2, 2]] (by decide)).HasIsolatedChord by decide))
  · exact Or.inl (unframedClass_eq_zero_of_hasIsolatedChord R 3 _
      (show (OnCircles.mk (k := 1) ![[0, 0, 1, 2, 2, 1]] (by decide)).HasIsolatedChord by decide))
  · exact Or.inl (unframedClass_eq_zero_of_hasIsolatedChord R 3 _
      (show (OnCircles.mk (k := 1) ![[0, 0, 1, 2, 1, 2]] (by decide)).HasIsolatedChord by decide))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (unframedClass_triangle_eq_two_smul_chain R))

/-- The class of the diagram in which one chord crosses the two others spans the space of
unframed chord diagrams of order three. -/
theorem span_unframedClass_chain (R : Type*) [CommRing R] :
    Submodule.span R
        {unframedClass R 3 ⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩}
      = (⊤ : Submodule R (ReducedSpace.degree R 1 3)) := by
  rw [← span_range_unframedClass R 3]
  refine le_antisymm (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨_, rfl⟩))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨D, rfl⟩
  rcases unframedClass_order_three R D with h | h | h
  · rw [h]
    exact Submodule.zero_mem _
  · rw [h]
    exact Submodule.subset_span rfl
  · rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-! ### The duality with the weight systems -/

section Duality

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The functional of an unframed weight system `w` of order `n` takes at the class of a diagram
`D` with `n` chords the value of `w` at `D`. -/
theorem weightFunctional_unframedClass (w : unframedWeightSystem R n)
    (D : {D : OnCircles 1 // D.order = n}) :
    weightFunctional R n w (unframedClass R n D) = w.1 D := by
  change Finsupp.linearCombination R (extendByZero R n w.1) (single D.1 1) = _
  rw [Finsupp.linearCombination_single, one_smul, extendByZero, dif_pos D.2]

/-- Two linear maps on the space of unframed chord diagrams of order `n` that agree on the
classes of the chord diagrams with `n` chords are equal. -/
theorem hom_ext_unframedClass {M : Type*} [AddCommGroup M] [Module R M]
    {φ ψ : ReducedSpace.degree R 1 n →ₗ[R] M}
    (h : ∀ D : {D : OnCircles 1 // D.order = n},
      φ (unframedClass R n D) = ψ (unframedClass R n D)) :
    φ = ψ := by
  refine LinearMap.ext_on_range (span_range_unframedClass R n) ?_
  exact h

/-- An unframed weight system that does not vanish at a diagram shows that the class of the
diagram is not zero. -/
theorem unframedClass_ne_zero_of_apply_ne_zero (w : unframedWeightSystem R n)
    (D : {D : OnCircles 1 // D.order = n}) (h : w.1 D ≠ 0) : unframedClass R n D ≠ 0 := by
  intro h0
  apply h
  rw [← weightFunctional_unframedClass R n w D, h0, map_zero]

end Duality

/-- The functional of the weight system of order two that is one on the diagram of two crossing
chords, and zero on the other diagram, takes the value one at the class of the diagram of two
crossing chords. -/
theorem weightFunctional_unframedClass_cross :
    weightFunctional ℚ 2
        ⟨fun D => if D.1 = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then 1 else 0,
          crossIndicator_mem_unframedWeightSystem ℚ⟩
        (unframedClass ℚ 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩)
      = (1 : ℚ) := by
  rw [weightFunctional_unframedClass]
  show (if OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide)
    = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then (1 : ℚ) else 0) = 1
  rw [if_pos rfl]

/-- The class of the diagram of two crossing chords is not zero. -/
theorem unframedClass_cross_ne_zero :
    unframedClass ℚ 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩ ≠ 0 := by
  refine unframedClass_ne_zero_of_apply_ne_zero ℚ 2
    ⟨fun D => if D.1 = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then 1 else 0,
      crossIndicator_mem_unframedWeightSystem ℚ⟩ _ ?_
  show (if OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide)
    = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then (1 : ℚ) else 0) ≠ 0
  rw [if_pos rfl]
  exact one_ne_zero

/-- The two chord diagrams with two chords have different classes. -/
theorem unframedClass_cross_ne_parallel :
    unframedClass ℚ 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩
      ≠ unframedClass ℚ 2 ⟨OnCircles.mk ![[0, 0, 1, 1]] (by decide), by decide⟩ := by
  rw [unframedClass_parallel_eq_zero ℚ]
  exact unframedClass_cross_ne_zero

/-- The functional of the unframed weight system of order three that is one on the diagram in
which one chord crosses the two others, two on the diagram of three chords that cross one
another, and zero on the three diagrams with an isolated chord, takes the value one at the class
of the first of these diagrams. -/
theorem weightFunctional_unframedClass_chain :
    weightFunctional ℚ 3
        ⟨fun D => if D.1 = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) then 1
          else if D.1 = OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide) then 2 else 0,
          chainIndicator_mem_unframedWeightSystem ℚ⟩
        (unframedClass ℚ 3 ⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩)
      = (1 : ℚ) := by
  rw [weightFunctional_unframedClass]
  show (if OnCircles.mk (k := 1) ![[0, 1, 0, 2, 1, 2]] (by decide)
      = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) then (1 : ℚ)
    else if OnCircles.mk (k := 1) ![[0, 1, 0, 2, 1, 2]] (by decide)
      = OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide) then 2 else 0) = 1
  rw [if_pos rfl]

/-- The same functional takes the value two at the class of the diagram of three chords that
cross one another. -/
theorem weightFunctional_unframedClass_triangle :
    weightFunctional ℚ 3
        ⟨fun D => if D.1 = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) then 1
          else if D.1 = OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide) then 2 else 0,
          chainIndicator_mem_unframedWeightSystem ℚ⟩
        (unframedClass ℚ 3 ⟨OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide), by decide⟩)
      = (2 : ℚ) := by
  rw [unframedClass_triangle_eq_two_smul_chain, map_smul, weightFunctional_unframedClass_chain]
  norm_num

/-- In order three the class of the diagram in which one chord crosses the two others is not
zero, so the space of unframed chord diagrams of order three is not zero. -/
theorem unframedClass_chain_ne_zero :
    unframedClass ℚ 3 ⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩ ≠ 0 := by
  intro h0
  have h := weightFunctional_unframedClass_chain
  rw [h0, map_zero] at h
  exact zero_ne_one h

/-! ### The space of all orders -/

/-- The class of a diagram of order `n`, read in the space of unframed chord diagrams of all
orders, is the class `ReducedSpace.of` of the diagram there. -/
theorem coe_unframedClass (R : Type*) [CommRing R] (n : ℕ)
    (D : {D : OnCircles 1 // D.order = n}) :
    (unframedClass R n D : ReducedSpace R 1) = ReducedSpace.of R D.1 :=
  rfl

end DiagramClassSanity
end ChordDiagram
