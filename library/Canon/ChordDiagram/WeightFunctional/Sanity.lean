/-
Tests for the linear functional defined by an unframed weight system.
-/
import Canon.ChordDiagram.WeightFunctional
import Canon.Lemmas.ChordDiagram.CrossWeight
import Canon.Lemmas.ChordDiagram.ChainWeight
import Canon.Lemmas.ChordDiagram.FramedFunctional
import Canon.Lemmas.ChordDiagram.DegreeSmall
import Canon.Lemmas.ChordDiagram.DegreeFour

/-!
# Tests for the functional of a weight system

The one-term relation comes first: the functional of an unframed weight system vanishes at the
class of a diagram with an isolated chord, so there is no unframed weight system of order one but
zero. Then the values: the identification `W_n = Hom(A_n, R)` sends an unframed weight system `w`
of order `n` to the linear functional that takes the class of a chord diagram with `n` chords to
the value of `w` on the diagram, and this determines the functional; the inverse reads off the
values of a functional at these classes; the four-term relation holds for these values. The
example is the weight system of order two that is one on the diagram of two crossing chords:
every unframed weight system of order two is a multiple of it, so that `W_2` and the dual of
`A_2` have dimension one; the function that is one on the diagram of two chords that do not cross
is not of this kind. In order three the four-term relation is not trivial: the functional of
every unframed weight system takes at the class of three chords that cross pairwise twice its
value at the class of a chord crossing two others, the weight system with the values two and one
there exists, and every unframed weight system of order three is a multiple of it, so that `W_3`
and the dual of `A_3` have dimension one. Last, the other duality of the source: all the weight
systems of order `n` are the linear functionals on the part of degree `n` of the space of framed
chord diagrams, by the same values, and the identification is its restriction to the unframed
weight systems; the two differ from order one on, where the function that is one on the diagram
with one chord is a weight system and not an unframed one. For `framedWeightFunctional` the values
at the classes, the inverse, uniqueness, the agreement with `weightFunctional` on unframed weight
systems and the dimensions in orders one to four are tested.
-/

namespace ChordDiagram
namespace WeightFunctionalSanity

open Finsupp

/-! ### The one-term relation -/

section OneTerm

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The one-term relation: the functional of an unframed weight system vanishes at the class of a
chord diagram with an isolated chord. -/
theorem weightFunctional_of_hasIsolatedChord (w : unframedWeightSystem R n) (D : OnCircles 1)
    (h : D.order = n) (hD : D.HasIsolatedChord) :
    weightFunctional R n w
        ⟨Submodule.Quotient.mk (single D 1), Submodule.subset_span ⟨D, h, rfl⟩⟩ = 0 := by
  change Finsupp.linearCombination R (extendByZero R n w.1) (single D 1) = 0
  rw [Finsupp.linearCombination_single, one_smul, extendByZero, dif_pos h]
  exact w.2.2 ⟨D, h⟩ hD

/-- The functional of an unframed weight system of order one is zero: the only chord diagram
with one chord has an isolated chord. -/
theorem weightFunctional_order_one (w : unframedWeightSystem R 1) :
    weightFunctional R 1 w = 0 := by
  refine ReducedSpace.degree_hom_ext R 1 fun D => ?_
  obtain ⟨D, hD⟩ := D
  rw [LinearMap.zero_apply]
  have hD' : D = OnCircles.mk ![[0, 0]] (by decide) := by
    have h1 := hD
    rw [← OnCircles.mem_ofOrder,
      show OnCircles.ofOrder 1 1 = {OnCircles.mk ![[0, 0]] (by decide)} by decide] at h1
    exact Finset.mem_singleton.mp h1
  subst hD'
  exact weightFunctional_of_hasIsolatedChord R 1 w _ hD (by decide)

/-- `W_1 = 0`: the only unframed weight system of order one is zero. -/
theorem unframedWeightSystem_one_eq_zero (w : unframedWeightSystem R 1) : w = 0 :=
  (weightFunctional R 1).injective
    ((weightFunctional_order_one R w).trans (map_zero (weightFunctional R 1)).symm)

end OneTerm

/-- The functional of an unframed weight system of order two vanishes on the class of the
diagram of two chords that do not cross, which has an isolated chord. -/
theorem weightFunctional_parallel_eq_zero (w : unframedWeightSystem ℚ 2) :
    weightFunctional ℚ 2 w
      ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) 1),
        Submodule.subset_span ⟨_, by decide, rfl⟩⟩ = 0 :=
  weightFunctional_of_hasIsolatedChord ℚ 2 w _ (by decide) (by decide)

/-! ### The values at the classes and the four-term relation -/

section General

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The functional of an unframed weight system `w` of order `n` takes the class of a chord
diagram with `n` chords to the value of `w` on that diagram. -/
theorem weightFunctional_of (w : unframedWeightSystem R n) (D : OnCircles 1) (h : D.order = n) :
    weightFunctional R n w
        ⟨Submodule.Quotient.mk (single D 1), Submodule.subset_span ⟨D, h, rfl⟩⟩
      = w.1 ⟨D, h⟩ := by
  change Finsupp.linearCombination R (extendByZero R n w.1) (single D 1) = _
  rw [Finsupp.linearCombination_single, one_smul, extendByZero, dif_pos h]

/-- The functional of `w` is the only linear functional on the part of degree `n` whose value at
the class of every chord diagram with `n` chords is the value of `w` on the diagram. -/
theorem eq_weightFunctional (w : unframedWeightSystem R n)
    (φ : ReducedSpace.degree R 1 n →ₗ[R] R)
    (h : ∀ (D : OnCircles 1) (hD : D.order = n),
      φ ⟨Submodule.Quotient.mk (single D 1), Submodule.subset_span ⟨D, hD, rfl⟩⟩
        = w.1 ⟨D, hD⟩) :
    φ = weightFunctional R n w :=
  ReducedSpace.degree_hom_ext R n fun D =>
    (h D.1 D.2).trans (weightFunctional_of R n w D.1 D.2).symm

/-- The inverse of the identification sends a linear functional on the part of degree `n` of the
space of unframed chord diagrams to the unframed weight system of its values at the classes of
the chord diagrams with `n` chords. -/
theorem weightFunctional_symm_apply (φ : Module.Dual R (ReducedSpace.degree R 1 n))
    (D : OnCircles 1) (h : D.order = n) :
    ((weightFunctional R n).symm φ).1 ⟨D, h⟩
      = φ ⟨Submodule.Quotient.mk (single D 1), Submodule.subset_span ⟨D, h, rfl⟩⟩ := by
  rw [← weightFunctional_of R n ((weightFunctional R n).symm φ) D h,
    LinearEquiv.apply_symm_apply]

/-- The four-term relation: the functional of an unframed weight system vanishes on the class of
every element of the part of degree `n` that comes from a combination of four-term relations, so
its values at the four diagrams of a four-term combination of order `n` have alternating sum
zero. -/
theorem weightFunctional_fourTerm (w : unframedWeightSystem R n) {D₁ D₂ D₃ D₄ : OnCircles 1}
    (h₁ : D₁.order = n) (h₂ : D₂.order = n) (h₃ : D₃.order = n) (h₄ : D₄.order = n)
    (h : single D₁ (1 : R) - single D₂ 1 + single D₃ 1 - single D₄ 1 ∈ fourTerm R 1) :
    weightFunctional R n w
        ⟨Submodule.Quotient.mk (single D₁ 1), Submodule.subset_span ⟨D₁, h₁, rfl⟩⟩
      - weightFunctional R n w
        ⟨Submodule.Quotient.mk (single D₂ 1), Submodule.subset_span ⟨D₂, h₂, rfl⟩⟩
      + weightFunctional R n w
        ⟨Submodule.Quotient.mk (single D₃ 1), Submodule.subset_span ⟨D₃, h₃, rfl⟩⟩
      - weightFunctional R n w
        ⟨Submodule.Quotient.mk (single D₄ 1), Submodule.subset_span ⟨D₄, h₄, rfl⟩⟩ = 0 := by
  have h0 := w.2.1 _ h
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul, extendByZero,
    dif_pos h₁, dif_pos h₂, dif_pos h₃, dif_pos h₄] at h0
  rw [weightFunctional_of R n w D₁ h₁, weightFunctional_of R n w D₂ h₂,
    weightFunctional_of R n w D₃ h₃, weightFunctional_of R n w D₄ h₄]
  exact h0

end General

/-! ### The weight system of order two -/

/-- The unframed weight system of order two that is one on the diagram of two crossing chords
and zero on the diagram of two chords that do not cross. -/
noncomputable def crossWeight : unframedWeightSystem ℚ 2 :=
  ⟨fun D => if D.1 = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then 1 else 0,
    crossIndicator_mem_unframedWeightSystem ℚ⟩

/-- The values of the weight system of order two. -/
theorem crossWeight_apply (D : {D : OnCircles 1 // D.order = 2}) :
    crossWeight.1 D = if D.1 = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then 1 else 0 :=
  rfl

/-- The value of the functional of the weight system of order two at the class of the diagram of
two crossing chords is one. -/
theorem weightFunctional_crossWeight_cross :
    weightFunctional ℚ 2 crossWeight
      ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) 1),
        Submodule.subset_span ⟨_, by decide, rfl⟩⟩ = 1 := by
  rw [weightFunctional_of ℚ 2 crossWeight _ (by decide), crossWeight_apply, if_pos rfl]

/-- The value of the functional of the weight system of order two at the class of the diagram of
two chords that do not cross is zero. -/
theorem weightFunctional_crossWeight_parallel :
    weightFunctional ℚ 2 crossWeight
      ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) 1),
        Submodule.subset_span ⟨_, by decide, rfl⟩⟩ = 0 := by
  rw [weightFunctional_of ℚ 2 crossWeight _ (by decide), crossWeight_apply, if_neg (by decide)]

/-- The functional of the weight system of order two on a combination of the two diagrams of
order two: it reads off the coefficient of the diagram of two crossing chords. -/
theorem weightFunctional_crossWeight_combination (a b : ℚ) :
    weightFunctional ℚ 2 crossWeight
      (a • ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) 1),
          Submodule.subset_span ⟨_, by decide, rfl⟩⟩
        + b • ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) 1),
          Submodule.subset_span ⟨_, by decide, rfl⟩⟩) = a := by
  rw [map_add, map_smul, map_smul, weightFunctional_crossWeight_cross,
    weightFunctional_crossWeight_parallel, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]

/-- The functional of the weight system of order two is not zero. -/
theorem weightFunctional_crossWeight_ne_zero : weightFunctional ℚ 2 crossWeight ≠ 0 := by
  intro h
  have h1 := weightFunctional_crossWeight_cross
  rw [h, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- The function that is one on the diagram of two chords that do not cross is not an unframed
weight system, and it defines no functional: no unframed weight system of order two has a
functional with value one at the class of that diagram. -/
theorem not_exists_weightFunctional_parallel_eq_one :
    ¬ ∃ w : unframedWeightSystem ℚ 2,
      weightFunctional ℚ 2 w
        ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) 1),
          Submodule.subset_span ⟨_, by decide, rfl⟩⟩ = 1 := by
  rintro ⟨w, hw⟩
  rw [weightFunctional_parallel_eq_zero] at hw
  exact zero_ne_one hw

/-- Every unframed weight system of order two is a multiple of the one that is one on the
diagram of two crossing chords, and so is its functional: the space of these functionals has
dimension one. -/
theorem weightFunctional_eq_smul_crossWeight (w : unframedWeightSystem ℚ 2) :
    weightFunctional ℚ 2 w
      = w.1 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩
        • weightFunctional ℚ 2 crossWeight := by
  refine ReducedSpace.degree_hom_ext ℚ 2 fun D => ?_
  obtain ⟨D, hD⟩ := D
  rw [LinearMap.smul_apply, weightFunctional_of ℚ 2 w D hD,
    weightFunctional_of ℚ 2 crossWeight D hD]
  rw [crossWeight_apply]
  have hD' : D = OnCircles.mk ![[0, 1, 0, 1]] (by decide)
      ∨ D = OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
    have h2 := hD
    rw [← OnCircles.mem_ofOrder,
      show OnCircles.ofOrder 1 2 = {OnCircles.mk ![[0, 1, 0, 1]] (by decide),
        OnCircles.mk ![[0, 0, 1, 1]] (by decide)} by decide] at h2
    simpa using h2
  rcases hD' with rfl | rfl
  · rw [if_pos rfl, smul_eq_mul, mul_one]
  · rw [if_neg (show ¬ OnCircles.mk ![[0, 0, 1, 1]] (by decide)
      = OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide) by decide), smul_zero]
    exact w.2.2 _ (show (OnCircles.mk (k := 1) ![[0, 0, 1, 1]] (by decide)).HasIsolatedChord by
      decide)

/-- Every unframed weight system of order two is a multiple of the one that is one on the
diagram of two crossing chords. -/
theorem eq_smul_crossWeight (w : unframedWeightSystem ℚ 2) :
    w = w.1 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩ • crossWeight :=
  (weightFunctional ℚ 2).injective
    ((weightFunctional_eq_smul_crossWeight w).trans (map_smul (weightFunctional ℚ 2) _ _).symm)

/-- `dim W_2 = 1`, and so the dual of the space of unframed chord diagrams of order two has
dimension one, as that space has. -/
theorem finrank_unframedWeightSystem_two :
    Module.finrank ℚ (unframedWeightSystem ℚ 2) = 1 ∧
      Module.finrank ℚ (Module.Dual ℚ (ReducedSpace.degree ℚ 1 2)) = 1 := by
  have h1 : Module.finrank ℚ (unframedWeightSystem ℚ 2) = 1 := by
    refine finrank_eq_one crossWeight (fun h => ?_) fun w => ⟨_, (eq_smul_crossWeight w).symm⟩
    exact weightFunctional_crossWeight_ne_zero (by rw [h, map_zero])
  exact ⟨h1, (weightFunctional ℚ 2).finrank_eq.symm.trans h1⟩

/-! ### The weight system of order three -/

/-- The unframed weight system of order three that is one on the diagram in which one chord
crosses the two others, two on the diagram of three chords that cross pairwise, and zero on the
three diagrams with an isolated chord. -/
noncomputable def chainWeight : unframedWeightSystem ℚ 3 :=
  ⟨fun D => if D.1 = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) then 1
    else if D.1 = OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide) then 2 else 0,
    chainIndicator_mem_unframedWeightSystem ℚ⟩

/-- The values of the weight system of order three. -/
theorem chainWeight_apply (D : {D : OnCircles 1 // D.order = 3}) :
    chainWeight.1 D = if D.1 = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) then 1
      else if D.1 = OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide) then 2 else 0 :=
  rfl

/-- The value of the functional of the weight system of order three at the class of the diagram
in which one chord crosses the two others is one. -/
theorem weightFunctional_chainWeight_chain :
    weightFunctional ℚ 3 chainWeight
      ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)) 1),
        Submodule.subset_span ⟨_, by decide, rfl⟩⟩ = 1 := by
  rw [weightFunctional_of ℚ 3 chainWeight _ (by decide), chainWeight_apply, if_pos rfl]

/-- The value of the functional of the weight system of order three at the class of the diagram
of three chords that cross pairwise is two. -/
theorem weightFunctional_chainWeight_triangle :
    weightFunctional ℚ 3 chainWeight
      ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide)) 1),
        Submodule.subset_span ⟨_, by decide, rfl⟩⟩ = 2 := by
  rw [weightFunctional_of ℚ 3 chainWeight _ (by decide), chainWeight_apply,
    if_neg (by decide), if_pos rfl]

/-- The four-term relation in order three, with the one-term relation: the functional of every
unframed weight system of order three takes, at the class of the diagram of three chords that
cross pairwise, twice its value at the class of the diagram in which one chord crosses the two
others. -/
theorem weightFunctional_triangle_eq_two_mul_chain (R : Type*) [CommRing R]
    (w : unframedWeightSystem R 3) :
    weightFunctional R 3 w
        ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide)) 1),
          Submodule.subset_span ⟨_, by decide, rfl⟩⟩
      = 2 * weightFunctional R 3 w
        ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)) 1),
          Submodule.subset_span ⟨_, by decide, rfl⟩⟩ := by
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
  have h := weightFunctional_fourTerm R 3 w (by decide) (by decide) (by decide) (by decide) hmem
  rw [weightFunctional_of_hasIsolatedChord R 3 w _ (by decide) (by decide)] at h
  linear_combination h

/-- The function that is one on both diagrams of order three without an isolated chord is not an
unframed weight system, and it defines no functional: no unframed weight system of order three
has a functional with value one at both classes. -/
theorem not_exists_weightFunctional_chain_eq_one_triangle_eq_one :
    ¬ ∃ w : unframedWeightSystem ℚ 3,
      weightFunctional ℚ 3 w
          ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)) 1),
            Submodule.subset_span ⟨_, by decide, rfl⟩⟩ = 1 ∧
        weightFunctional ℚ 3 w
          ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide)) 1),
            Submodule.subset_span ⟨_, by decide, rfl⟩⟩ = 1 := by
  rintro ⟨w, h1, h2⟩
  rw [weightFunctional_triangle_eq_two_mul_chain ℚ w, h1] at h2
  norm_num at h2

/-- Every unframed weight system of order three is a multiple of the one with the values one and
two, and so is its functional: the space of these functionals has dimension one. -/
theorem weightFunctional_eq_smul_chainWeight (w : unframedWeightSystem ℚ 3) :
    weightFunctional ℚ 3 w
      = w.1 ⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩
        • weightFunctional ℚ 3 chainWeight := by
  refine ReducedSpace.degree_hom_ext ℚ 3 fun D => ?_
  obtain ⟨D, hD⟩ := D
  rw [LinearMap.smul_apply]
  have h3 := hD
  rw [← OnCircles.mem_ofOrder,
    show OnCircles.ofOrder 1 3 = {OnCircles.mk ![[0, 0, 1, 1, 2, 2]] (by decide),
      OnCircles.mk ![[0, 0, 1, 2, 2, 1]] (by decide),
      OnCircles.mk ![[0, 0, 1, 2, 1, 2]] (by decide),
      OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide),
      OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide)} by decide +kernel] at h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  rcases h3 with rfl | rfl | rfl | rfl | rfl
  · rw [weightFunctional_of_hasIsolatedChord ℚ 3 w _ hD (by decide),
      weightFunctional_of_hasIsolatedChord ℚ 3 chainWeight _ hD (by decide), smul_zero]
  · rw [weightFunctional_of_hasIsolatedChord ℚ 3 w _ hD (by decide),
      weightFunctional_of_hasIsolatedChord ℚ 3 chainWeight _ hD (by decide), smul_zero]
  · rw [weightFunctional_of_hasIsolatedChord ℚ 3 w _ hD (by decide),
      weightFunctional_of_hasIsolatedChord ℚ 3 chainWeight _ hD (by decide), smul_zero]
  · rw [weightFunctional_chainWeight_chain, weightFunctional_of ℚ 3 w _ hD, smul_eq_mul, mul_one]
  · rw [weightFunctional_chainWeight_triangle, weightFunctional_triangle_eq_two_mul_chain ℚ w,
      weightFunctional_of ℚ 3 w _ (by decide), smul_eq_mul, mul_comm]

/-- Every unframed weight system of order three is a multiple of the one with the values one and
two. -/
theorem eq_smul_chainWeight (w : unframedWeightSystem ℚ 3) :
    w = w.1 ⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩ • chainWeight :=
  (weightFunctional ℚ 3).injective
    ((weightFunctional_eq_smul_chainWeight w).trans (map_smul (weightFunctional ℚ 3) _ _).symm)

/-- `dim W_3 = 1`, and so the dual of the space of unframed chord diagrams of order three has
dimension one, as that space has: with the four-term relations left out, or taken with a wrong
sign, the dimension would be two. -/
theorem finrank_unframedWeightSystem_three :
    Module.finrank ℚ (unframedWeightSystem ℚ 3) = 1 ∧
      Module.finrank ℚ (Module.Dual ℚ (ReducedSpace.degree ℚ 1 3)) = 1 := by
  have h1 : Module.finrank ℚ (unframedWeightSystem ℚ 3) = 1 := by
    refine finrank_eq_one chainWeight (fun h => ?_) fun w => ⟨_, (eq_smul_chainWeight w).symm⟩
    have h2 := weightFunctional_chainWeight_chain
    rw [h, map_zero, LinearMap.zero_apply] at h2
    exact zero_ne_one h2
  exact ⟨h1, (weightFunctional ℚ 3).finrank_eq.symm.trans h1⟩

/-! ### The framed duality -/

section Framed

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The other duality of the source, the framed one, restricts to the identification: all the
weight systems of order `n` are the linear functionals on the part of degree `n` of the space of
framed chord diagrams, by their values at the classes of the chord diagrams with `n` chords, and
at an unframed weight system these are the values of its functional. -/
theorem exists_linearEquiv_weightSystem_dual :
    ∃ e : weightSystem R n ≃ₗ[R] Module.Dual R (Space.degree R 1 n),
      (∀ (w : weightSystem R n) (D : OnCircles 1) (h : D.order = n),
        e w ⟨Submodule.Quotient.mk (single D 1), Submodule.subset_span ⟨D, h, rfl⟩⟩
          = w.1 ⟨D, h⟩) ∧
      ∀ (w : unframedWeightSystem R n) (D : OnCircles 1) (h : D.order = n),
        e ⟨w.1, w.2.1⟩
            ⟨Submodule.Quotient.mk (single D 1), Submodule.subset_span ⟨D, h, rfl⟩⟩
          = weightFunctional R n w
            ⟨Submodule.Quotient.mk (single D 1), Submodule.subset_span ⟨D, h, rfl⟩⟩ := by
  have hval : ∀ (f : {D : OnCircles 1 // D.order = n} → R) (D : OnCircles 1) (h : D.order = n),
      Finsupp.linearCombination R (extendByZero R n f) (single D 1) = f ⟨D, h⟩ := by
    intro f D h
    rw [Finsupp.linearCombination_single, one_smul, extendByZero, dif_pos h]
  let e : weightSystem R n ≃ₗ[R] Module.Dual R (Space.degree R 1 n) :=
    { toFun := fun w => (Submodule.liftQ (fourTerm R 1)
        (Finsupp.linearCombination R (extendByZero R n w.1))
        (fourTerm_le_ker R n w)).domRestrict (Space.degree R 1 n)
      map_add' := fun w w' => by
        refine DFunLike.ext _ _ ?_
        rintro ⟨x, hx⟩
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact linearCombination_extendByZero_add R n w.1 w'.1 y
      map_smul' := fun c w => by
        refine DFunLike.ext _ _ ?_
        rintro ⟨x, hx⟩
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact linearCombination_extendByZero_smul R n c w.1 y
      invFun := fun φ => ⟨fun D => φ ⟨Submodule.Quotient.mk (single D.1 1),
        Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩, apply_class_mem_weightSystem R n φ⟩
      left_inv := fun w => Subtype.ext (funext fun D => hval w.1 D.1 D.2)
      right_inv := fun φ => Space.degree_hom_ext R n fun D => hval _ D.1 D.2 }
  refine ⟨e, fun w D h => hval w.1 D h, fun w D h => ?_⟩
  exact (hval w.1 D h).trans (weightFunctional_of R n w D h).symm

/-- The framed duality takes the class of a chord diagram with `n` chords to the value of the
weight system on the diagram. -/
theorem framedWeightFunctional_of (w : weightSystem R n) (D : {D : OnCircles 1 // D.order = n}) :
    framedWeightFunctional R n w (FramedSpace.of R n D) = w.1 D :=
  FramedSpace.lift_of R n _ (weightSystem_fourTerm R n w.2) D

/-- The inverse of the framed duality reads off the values of a linear functional at the classes
of the chord diagrams. -/
theorem framedWeightFunctional_symm_apply (φ : Module.Dual R (FramedSpace R n))
    (D : {D : OnCircles 1 // D.order = n}) :
    ((framedWeightFunctional R n).symm φ).1 D = φ (FramedSpace.of R n D) :=
  rfl

/-- The functional of a weight system is the only one with these values: the classes of the
diagrams with `n` chords span `A_n^fr`. -/
theorem eq_framedWeightFunctional (w : weightSystem R n) (φ : Module.Dual R (FramedSpace R n))
    (h : ∀ D : {D : OnCircles 1 // D.order = n}, φ (FramedSpace.of R n D) = w.1 D) :
    φ = framedWeightFunctional R n w :=
  FramedSpace.hom_ext R n fun D => (h D).trans (framedWeightFunctional_of R n w D).symm

/-- The two dualities agree on the unframed weight systems: such a weight system has the same
value at the classes of a diagram in `A_n^fr` and in `A_n`. -/
theorem framedWeightFunctional_eq_weightFunctional (w : unframedWeightSystem R n)
    (D : {D : OnCircles 1 // D.order = n}) :
    framedWeightFunctional R n ⟨w.1, w.2.1⟩ (FramedSpace.of R n D)
      = weightFunctional R n w
        ⟨Submodule.Quotient.mk (single D.1 1), Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩ :=
  (framedWeightFunctional_of R n ⟨w.1, w.2.1⟩ D).trans
    (weightFunctional_of R n w D.1 D.2).symm

/-- A weight system is unframed exactly when its functional on `A_n^fr` kills the classes of the
diagrams with an isolated chord, so it descends to the quotient `A_n`. -/
theorem mem_unframedWeightSystem_iff_framedWeightFunctional (w : weightSystem R n) :
    w.1 ∈ unframedWeightSystem R n ↔
      ∀ D : {D : OnCircles 1 // D.order = n}, D.1.HasIsolatedChord →
        framedWeightFunctional R n w (FramedSpace.of R n D) = 0 := by
  simp only [framedWeightFunctional_of]
  exact ⟨fun h D hD => h.2 D hD, fun h => ⟨w.2, h⟩⟩

end Framed

/-- In order one the framed duality is not zero: some weight system has a functional with value
one at the class of the diagram with one chord, which is zero in `A_1`. -/
theorem exists_framedWeightFunctional_one_eq_one :
    ∃ w : weightSystem ℚ 1,
      framedWeightFunctional ℚ 1 w
        (FramedSpace.of ℚ 1 ⟨OnCircles.mk ![[0, 0]] (by decide), by decide⟩) = 1 :=
  ⟨⟨_, one_mem_weightSystem ℚ 1⟩, framedWeightFunctional_of ℚ 1 _ _⟩

/-- In order two the framed duality takes the weight system that is one on every diagram to the
functional with value one at both classes. -/
theorem framedWeightFunctional_one_two (D : {D : OnCircles 1 // D.order = 2}) :
    framedWeightFunctional ℚ 2 ⟨_, one_mem_weightSystem ℚ 2⟩ (FramedSpace.of ℚ 2 D) = 1 :=
  framedWeightFunctional_of ℚ 2 _ D

/-- `dim W_1^fr = 1`, `dim W_2^fr = 2`, `dim W_3^fr = 3` and `dim W_4^fr = 6`, those of the
spaces of chord diagrams, against `0`, `1`, `1` for `W_1`, `W_2`, `W_3`. -/
theorem finrank_weightSystem_small :
    Module.finrank ℚ (weightSystem ℚ 1) = 1 ∧ Module.finrank ℚ (weightSystem ℚ 2) = 2 ∧
      Module.finrank ℚ (weightSystem ℚ 3) = 3 ∧ Module.finrank ℚ (weightSystem ℚ 4) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [(framedWeightFunctional ℚ _).finrank_eq]
  · exact Subspace.dual_finrank_eq.trans
      ((FramedSpace.finrank_eq ℚ 1).trans (Space.finrank_degree_one ℚ))
  · exact Subspace.dual_finrank_eq.trans
      ((FramedSpace.finrank_eq ℚ 2).trans (Space.finrank_degree_two ℚ))
  · exact Subspace.dual_finrank_eq.trans
      ((FramedSpace.finrank_eq ℚ 3).trans (Space.finrank_degree_three ℚ))
  · exact Subspace.dual_finrank_eq.trans
      ((FramedSpace.finrank_eq ℚ 4).trans (Space.finrank_degree_four ℚ))

/-- In order one the two dualities differ: the function that is one on the chord diagram with one
chord is a weight system, but it is not unframed, and no unframed weight system has a functional
with the value one at the class of that diagram. -/
theorem exists_weightSystem_one_eq_one_and_not_exists_weightFunctional_eq_one :
    (∃ w : weightSystem ℚ 1, w.1 ⟨OnCircles.mk ![[0, 0]] (by decide), by decide⟩ = 1
        ∧ w.1 ∉ unframedWeightSystem ℚ 1) ∧
      ¬ ∃ w : unframedWeightSystem ℚ 1,
        weightFunctional ℚ 1 w
          ⟨Submodule.Quotient.mk (single (OnCircles.mk ![[0, 0]] (by decide)) 1),
            Submodule.subset_span ⟨_, by decide, rfl⟩⟩ = 1 := by
  refine ⟨⟨⟨_, one_mem_weightSystem ℚ 1⟩, rfl, fun h => ?_⟩, ?_⟩
  · exact one_ne_zero (h.2 ⟨OnCircles.mk ![[0, 0]] (by decide), by decide⟩ (by decide))
  · rintro ⟨w, hw⟩
    rw [weightFunctional_order_one ℚ w, LinearMap.zero_apply] at hw
    exact zero_ne_one hw

end WeightFunctionalSanity
end ChordDiagram
