import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.Basic
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory.Sanity
import Canon.Lemmas.ComplementaryLemmas.UpperClosureMonad
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Bicategory.Presemisimple.Unfold
import Canon.Lemmas.Checks.FiniteSemisimpleTwoCategory
import Canon.Lemmas.Checks.HigherFusion.MonoidGraded

/-!
# Tests for semisimple and fusion 2-categories

* Separable monads split, in the sense of the library's `SeparableMonadsSplit`, exactly when each of
  them has a separable splitting.  The closure to the upper end of a chain with two elements splits,
  but not separably.
* The library's finite semisimple 2-categories are semisimple.  Without adjoints for all
  1-morphisms, or without direct sums, a 2-category is not.
* Over an algebraically closed field `IsFusion` agrees with the library's `IsFusionTwoCategory`.
* **Example and non-examples.**  The 2-vector spaces graded by a finite monoid are a fusion
  2-category exactly when the monoid is a group.  The zero 2-category has everything but a simple
  unit.
-/

namespace CategoryTheory.Bicategory.FusionSanity

open Limits

universe w w' v u

variable {B : Type u} [Bicategory.{w', v} B]

/-- A monad is separable, in the sense of `IsSeparableMonad`, exactly when it has a separability
section. -/
theorem nonempty_separabilitySection_iff {a : B} (p : a ⟶ a) [MonObj p] :
    Nonempty (SeparabilitySection p) ↔ IsSeparableMonad p :=
  ⟨fun ⟨s⟩ => ⟨s.sec, s.mul_sec_dom, s.mul_sec_cod, s.sec_mul⟩,
    fun ⟨c, h₁, h₂, h₃⟩ => ⟨⟨c, h₃, h₁, h₂⟩⟩⟩

/-- Separable monads split exactly when each of them has a separable splitting. -/
theorem separableMonadsSplit_iff : SeparableMonadsSplit B ↔
    ∀ (a : B) (p : a ⟶ a) [MonObj p], IsSeparableMonad p → Nonempty (SeparableSplitting p) :=
  ⟨fun h a p _ hp => (h a p hp).elim fun b ⟨l, r, S, hS⟩ => ⟨⟨b, l, r, S, hS⟩⟩,
    fun h a p _ hp => (h a p hp).elim fun S => ⟨S.obj, S.l, S.r, S.splitting, S.isSeparable⟩⟩

section Chain

open ComplementaryLemmas

attribute [local instance] UpperClosure.monoidal UpperClosure.monad

/-- The closure to the upper end of a chain with two elements has no separable splitting, although
it is the monad of the adjunction between the chain and its upper end. -/
theorem isEmpty_separableSplitting_upper :
    IsEmpty (SeparableSplitting (a := MonoidalSingleObj.star (Fin 3)) (2 : Fin 3)) := by
  refine ⟨fun ⟨b, l, r, S, ⟨⟨s⟩⟩⟩ => ?_⟩
  have h₁ : 2 ≤ UpperClosure.mul (@id (Fin 3) l) (@id (Fin 3) r) :=
    leOfHom (S.ψ.inv : (2 : Fin 3) ⟶ UpperClosure.mul (@id (Fin 3) l) (@id (Fin 3) r))
  have h₂ : UpperClosure.mul (@id (Fin 3) r) (@id (Fin 3) l) ≤ 1 :=
    leOfHom (S.adj.counit : UpperClosure.mul (@id (Fin 3) r) (@id (Fin 3) l) ⟶ (1 : Fin 3))
  have h₃ : 1 ≤ UpperClosure.mul (@id (Fin 3) r) (@id (Fin 3) l) :=
    leOfHom (s.section_ : (1 : Fin 3) ⟶ UpperClosure.mul (@id (Fin 3) r) (@id (Fin 3) l))
  revert h₁ h₂ h₃
  generalize (@id (Fin 3) l) = x
  generalize (@id (Fin 3) r) = y
  revert x y
  decide

end Chain

section Linear

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)]

/-- A finite semisimple 2-category is semisimple. -/
theorem isSemisimple [LocallyLinear k B] (h : IsFiniteSemisimpleTwoCategory B k) :
    IsSemisimple B where
  toHasFiniteDirectSums := h.hasFiniteDirectSums
  isSemisimpleCategory a b := (h.isFiniteSemisimple a b).1
  isIdempotentComplete_hom a b := (h.isFiniteSemisimple a b).1.toIsIdempotentComplete
  isSeparablySplit a p _ hp :=
    h.separableMonadsSplit a p ((nonempty_separabilitySection_iff p).1 hp)
  isLeftAdjoint f := (h.hasAdjoints f).1.elim fun g ⟨adj⟩ => ⟨⟨g, adj⟩⟩
  isRightAdjoint f := (h.hasAdjoints f).2.elim fun g ⟨adj⟩ => ⟨⟨g, adj⟩⟩

/-- Over an algebraically closed field the fusion 2-categories are those of the library. -/
theorem isFusion_iff [IsAlgClosed k] {M : MonoidalBicategory B} (hM : M.IsLinear k) :
    IsFusion M ↔ IsFusionTwoCategory k M := by
  have := hM.toLocallyLinear
  constructor
  · intro h
    have h' : IsFiniteSemisimpleTwoCategory B k :=
      Checks.FiniteSemisimpleTwoCategory.isFiniteSemisimpleTwoCategory_iff.2
        ⟨fun a b => .mk_of_finite_simpleClasses (h.isSemisimpleCategory a b)
            (fun f g => (LocallyLinear.homFinite (k := k) a b).1 f g) (h.finite_simpleClasses a b),
          fun f => ⟨(h.isLeftAdjoint f).1.elim fun g => ⟨g.1, ⟨g.2⟩⟩,
            (h.isRightAdjoint f).1.elim fun g => ⟨g.1, ⟨g.2⟩⟩⟩,
          h.toHasFiniteDirectSums,
          fun a p _ hp => h.isSeparablySplit a p ((nonempty_separabilitySection_iff p).2 hp),
          h.finite_equivalenceClasses⟩
    exact ⟨hM, h', h.exists_dualPair_left, h.exists_dualPair_right,
      (Checks.FiniteSemisimpleTwoCategory.isSimple_iff_simple_id h' _).1 h.isSimple_unit⟩
  · intro h
    have h' := h.isFiniteSemisimpleTwoCategory
    exact
      { toIsSemisimple := isSemisimple h'
        finite_simpleClasses := fun a b => (h'.isFiniteSemisimple a b).finite_simpleClasses
        finite_equivalenceClasses :=
          (Checks.FiniteSemisimpleTwoCategory.isFiniteSemisimpleTwoCategory_iff.1 h').2.2.2.2
        exists_dualPair_left := h.exists_rightDual
        exists_dualPair_right := h.exists_leftDual
        isSimple_unit :=
          (Checks.FiniteSemisimpleTwoCategory.isSimple_iff_simple_id h' _).2 h.simple_unit }

end Linear

section Marked

open FinSemisimpleLinCat FinSemisimpleLinCat.Marked

variable (k : Type) [Field k]

/-- Finite semisimple categories with one marked class, and the functors preserving it, are not
semisimple: some of these functors have no adjoint. -/
theorem not_isSemisimple_withClass : ¬ IsSemisimple (WithClass k) := fun h =>
  let ⟨_, _, f, hf⟩ := exists_not_hasAdjoints_withClass k
  hf ⟨(h.isLeftAdjoint f).1.elim fun g => ⟨g.1, ⟨g.2⟩⟩,
    (h.isRightAdjoint f).1.elim fun g => ⟨g.1, ⟨g.2⟩⟩⟩

/-- Finite semisimple categories concentrated in one of two degrees are not semisimple: the vector
spaces in the two degrees have no direct sum. -/
theorem not_isSemisimple_concentrated : ¬ IsSemisimple (Concentrated k) := fun h =>
  not_hasFiniteDirectSums_concentrated k h.toHasFiniteDirectSums

end Marked

section Graded

variable (k : Type w) [Field k] [IsAlgClosed k] (G : Type v) [Monoid G] [Finite G]

/-- The 2-vector spaces graded by a finite monoid are a fusion 2-category exactly when the monoid
is a group. -/
theorem isFusion_convolution_iff :
    IsFusion (Checks.MonoidGraded.convolution k G) ↔ ∀ g : G, IsUnit g :=
  (isFusion_iff (Checks.MonoidGraded.isLinear_convolution k G)).trans
    Checks.MonoidGraded.isFusionTwoCategory_iff

end Graded

section Zero

open CategoryTheory.LocallyDiscrete

attribute [local instance] unique2Hom preadditiveHomPUnit linearHomPUnit

/-- The zero 2-category is semisimple and its one object is its own dual, but it is not fusion. -/
theorem not_isFusion_punit :
    IsSemisimple (LocallyDiscrete (Discrete PUnit.{1})) ∧
      (∀ A, ∃ P : (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})).DualPair,
        P.left = A ∧ P.right = A) ∧
      ¬ IsFusion (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})) := by
  have hom : ∀ a b : LocallyDiscrete (Discrete PUnit.{1}), a ⟶ b := fun a b =>
    ⟨eqToHom (Subsingleton.elim _ _)⟩
  refine ⟨?_, fun A => ⟨{ left := A, right := A, ev := hom _ _, coev := hom _ _
                          cuspLeft := (isZero_hom _).iso (isZero_hom _)
                          cuspRight := (isZero_hom _).iso (isZero_hom _) }, rfl, rfl⟩, fun h => ?_⟩
  · have := locallyLinear_punit ℚ
    exact isSemisimple (FiniteSemisimpleTwoCategorySanity.isFiniteSemisimpleTwoCategory_punit ℚ)
  · exact h.isSimple_unit.1 (isZeroObject _)

end Zero

end CategoryTheory.Bicategory.FusionSanity
