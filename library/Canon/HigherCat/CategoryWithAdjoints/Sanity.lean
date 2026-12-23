/-
Tests for `(∞, n)`-categories with adjoints in the sense of Ayala and Francis.
-/
import Canon.HigherCat.CategoryWithAdjoints
import Canon.HigherCat.Adjoints.Sanity
import Canon.HigherCat.InftyCategory.Sanity
import Canon.HigherCat.KDualizable.Sanity
import Canon.HigherCat.WithAdjoints.Sanity
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.OrderSpaceComplete

/-!
# Tests of `(∞, n)`-categories with adjoints

* The form: with at most one direction every `(∞, n)`-category has adjoints, with two
  directions the 1-morphisms count, with three the 1-morphisms and the 2-morphisms.
* Examples: a space, as a constant diagram, is an `(∞, n)`-category with adjoints exactly when
  it is a Kan complex; the nerve of a partial order is an `(∞, 1)`-category with adjoints; a
  partial order regarded as an `(∞, 2)`-category with identity 2-morphisms only is one with
  adjoints exactly when only equal elements are related; the 2-category of the line and the
  zero space is an `(∞, 2)`-category with adjoints in which the zero space has adjoints and is
  not invertible.
* Non-examples: the partial order `0 < 1` as an `(∞, 2)`-category; the 2-categories of the
  ordered monoid of natural numbers and of the unbounded monotone self-maps of the natural
  numbers, and the suspension of the former; the 2-category of the line and the zero space
  regarded as an `(∞, 3)`-category, whose 1-morphisms have adjoints and whose 2-morphisms do
  not; the simplicial interval as a constant diagram, which admits adjoints in every dimension
  and is not an `(∞, n)`-category; the category with two isomorphic objects, whose nerve is a
  Segal space that is not complete.
* Properties: invariance under isomorphism, and the agreement with the `(∞, n)`-categories with
  adjoints of `HigherCat.IsInftyNCategoryWithAdjoints`.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

variable {n : ℕ}

/-! ### Plumbing -/

/-- The `(∞, n)`-categories with adjoints of Ayala and Francis are those of
`HigherCat.IsInftyNCategoryWithAdjoints`. -/
theorem isCategoryWithAdjoints_iff_isInftyNCategoryWithAdjoints
    (X : NUpleSimplicialSpace.{u} n) :
    IsCategoryWithAdjoints X ↔ IsInftyNCategoryWithAdjoints X :=
  Iff.rfl

/-! ### The form of the definition -/

/-- With at most one direction no dimension lies strictly between `0` and `n`: every
`(∞, n)`-category has adjoints. -/
theorem isCategoryWithAdjoints_iff_of_le_one (X : NUpleSimplicialSpace.{u} n) (hn : n ≤ 1) :
    IsCategoryWithAdjoints X ↔ IsInftyNCategory X :=
  ⟨fun h => h.1, fun h => ⟨h, fun k h0 hk => absurd hk (by omega)⟩⟩

/-- With two directions the condition concerns the 1-morphisms only. -/
theorem isCategoryWithAdjoints_two_iff (X : NUpleSimplicialSpace.{u} 2) :
    IsCategoryWithAdjoints X ↔ IsInftyNCategory X ∧ AdmitsAdjoints 1 X :=
  and_congr Iff.rfl (hasAdjoints_two_iff X)

/-- With three directions the condition concerns the 1-morphisms and the 2-morphisms. -/
theorem isCategoryWithAdjoints_three_iff (X : NUpleSimplicialSpace.{u} 3) :
    IsCategoryWithAdjoints X ↔ IsInftyNCategory X ∧ AdmitsAdjoints 1 X ∧ AdmitsAdjoints 2 X :=
  and_congr Iff.rfl (hasAdjoints_three_iff X)

/-! ### Examples -/

/-- A simplicial set, as a constant diagram, is an `(∞, n)`-category with adjoints exactly when
it is a Kan complex: in an `∞`-groupoid every morphism is invertible, hence has adjoints. -/
theorem isCategoryWithAdjoints_const_iff (n : ℕ) (K : SSet.{u}) :
    IsCategoryWithAdjoints (NUpleSimplicialSpace.const n K) ↔ SSet.KanComplex K :=
  ⟨fun h => (isInftyNCategory_const_iff n K).1 h.1,
    fun h => ⟨(isInftyNCategory_const_iff n K).2 h, fun k _ _ => admitsAdjoints_const k K⟩⟩

/-- The nerve of a partial order is an `(∞, 1)`-category with adjoints, although its arrows are
not invertible: with one direction nothing is asked of the 1-morphisms. -/
theorem isCategoryWithAdjoints_ofSimplicial_orderSpace (P : Type u) [PartialOrder P] :
    IsCategoryWithAdjoints (ofSimplicial.obj (orderSpace P)) :=
  ⟨(isCompleteNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_orderSpace P),
    fun k h0 hk => absurd hk (by omega)⟩

/-- A partial order `P`, regarded as an `(∞, 2)`-category with identity 2-morphisms only, is an
`(∞, 2)`-category with adjoints exactly when only equal elements of `P` are related: when all
2-morphisms are invertible, a 1-morphism with an adjoint is invertible, and the invertible
arrows of a partial order are its identities. -/
theorem isCategoryWithAdjoints_extension_orderSpace_iff (P : Type u) [PartialOrder P] :
    IsCategoryWithAdjoints (ofSimplicial.obj (orderSpace P)).extension ↔
      ∀ p q : P, p ≤ q → p = q := by
  constructor
  · intro h p q hpq
    exact le_antisymm hpq
      (le_of_admitsAdjoints_extension_orderSpace (h.2 1 Nat.one_pos (by decide)) hpq)
  · intro hP
    exact ⟨isCompleteNFoldSegal_extension_orderSpace P, fun k h0 hk => by
      obtain rfl : k = 1 := by omega
      exact admitsAdjoints_extension_orderSpace_of_eq hP⟩

/-- An `(∞, 2)`-category with adjoints that is not an `∞`-groupoid. The 2-category with one
object whose 1-morphisms are the line and the zero space over the field with two elements,
composed by the tensor product, and whose 2-morphisms are the linear maps, is an
`(∞, 2)`-category with adjoints: the line is the identity of the object, and the zero space is
adjoint to itself on both sides, with zero maps as unit and counit, although it is not
invertible. This 2-category is not essentially constant, as an `∞`-groupoid would be. Nothing
is asked of its 2-morphisms, and they do not all have adjoints: the zero map from the line to
the zero space has none. -/
theorem isCategoryWithAdjoints_zeroLineNerve :
    IsCategoryWithAdjoints (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve) ∧
      ¬ IsEssentiallyConstant
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve) ∧
      ¬ AdmitsAdjoints 2 (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve) :=
  ⟨⟨isCompleteNFoldSegal_deloopingSpace_zeroLineGamma.of_iso deloopingSpaceZeroLineGammaIso,
      fun k h0 hk => by
        obtain rfl : k = 1 := by omega
        exact admitsAdjoints_zeroLineNerve⟩,
    not_isEssentiallyConstant_zeroLineNerve, not_admitsAdjoints_two_zeroLineNerve⟩

/-! ### Non-examples -/

/-- The partial order `0 < 1`, regarded as an `(∞, 2)`-category, has no adjoints: its arrow is
not invertible. -/
theorem not_isCategoryWithAdjoints_extension_orderSpace_fin_two :
    ¬ IsCategoryWithAdjoints (ofSimplicial.obj (orderSpace (Fin 2))).extension :=
  fun h => absurd ((isCategoryWithAdjoints_extension_orderSpace_iff (Fin 2)).1 h 0 1
    (by decide)) (by decide)

/-- The ordered monoid of natural numbers, a 2-category with one object, is not an
`(∞, 2)`-category with adjoints: the 1-morphism `1` has no adjoint. -/
theorem not_isCategoryWithAdjoints_nat :
    ¬ IsCategoryWithAdjoints
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℕ))) :=
  fun h => not_hasAdjoints_nat h.2

/-- Adjoints on both sides are asked: in the 2-category of the unbounded monotone self-maps of
the natural numbers every 1-morphism has a left adjoint, and it is not an `(∞, 2)`-category
with adjoints, because the successor map has no right adjoint. -/
theorem not_isCategoryWithAdjoints_unboundedEnd :
    ¬ IsCategoryWithAdjoints
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve UnboundedEnd)) :=
  fun h => not_hasAdjoints_unboundedEnd h.2

/-- Every dimension below the top counts: the suspension of the ordered monoid of natural
numbers, a 3-category with two objects whose 2-morphisms are the natural numbers, is not an
`(∞, 3)`-category with adjoints. -/
theorem not_isCategoryWithAdjoints_suspension_nat :
    ¬ IsCategoryWithAdjoints (suspension.obj
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℕ)))) :=
  fun h => not_hasAdjoints_suspension_nat h.2

/-- Adjoints for the 1-morphisms are not enough when there are three directions. The
2-category of the line and the zero space, regarded as a 3-category with identity 3-morphisms
only, is an `(∞, 3)`-category in which every 1-morphism has a left and a right adjoint, and it
is not an `(∞, 3)`-category with adjoints: the zero map from the line to the zero space, a
2-morphism, has no adjoint. -/
theorem admitsAdjoints_one_and_not_isCategoryWithAdjoints_extension_zeroLineNerve :
    IsInftyNCategory
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve).extension ∧
      AdmitsAdjoints 1
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve).extension ∧
      ¬ IsCategoryWithAdjoints
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve).extension :=
  ⟨isCompleteNFoldSegal_extensionFunctor_obj isCategoryWithAdjoints_zeroLineNerve.1.1,
    admitsAdjoints_zeroLineNerve,
    fun h => not_admitsAdjoints_two_zeroLineNerve
      ((hasAdjoints_extension_iff _).1 h.2).2⟩

/-- Adjoints do not make an `(∞, n)`-category: the simplicial interval, as a constant diagram,
admits adjoints for morphisms of every dimension, and it is not an `(∞, n)`-category with
adjoints, because its levels are not Kan complexes. -/
theorem forall_admitsAdjoints_and_not_isCategoryWithAdjoints_const_stdSimplex_one (n : ℕ) :
    (∀ k : ℕ, AdmitsAdjoints k (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u}))) ∧
      ¬ IsCategoryWithAdjoints (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u})) :=
  ⟨fun k => admitsAdjoints_const k _, fun h => not_isInftyNCategory_const_stdSimplex_one n h.1⟩

/-- Completeness is asked: the nerve of the category with two objects and exactly one arrow
between any two of them is a 1-fold Segal space, and it is not an `(∞, 1)`-category with
adjoints, although with one direction no adjoint is asked for. -/
theorem not_isCategoryWithAdjoints_nerve_codiscrete_bool :
    ¬ IsCategoryWithAdjoints (ofSimplicial.obj (nerve (Codiscrete Bool) ⋙ discrete)) :=
  fun h => not_isInftyNCategory_nerve_codiscrete_bool h.1

/-! ### Properties -/

/-- An n-uple simplicial space isomorphic to an `(∞, n)`-category with adjoints is one. -/
theorem IsCategoryWithAdjoints.of_iso {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y)
    (h : IsCategoryWithAdjoints X) : IsCategoryWithAdjoints Y :=
  ⟨h.1.of_iso e, fun k h0 hk => (admitsAdjoints_iff_of_nupleIso e).1 (h.2 k h0 hk)⟩

end HigherCat
