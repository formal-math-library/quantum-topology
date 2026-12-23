import Canon.HigherCat.HasAdjointsFor.Sanity
import Canon.HigherCat.MDualizable

/-!
# Tests for m-dualizable symmetric monoidal higher categories

In degree `0` a symmetric monoidal `(∞, n)`-category is asked and no adjoint; degree `1` asks
duals of the objects; each further degree adds the adjoints of the morphisms of one more
degree, and degree `n` is being fully dualizable. Above `n` all degrees agree. The degrees are
separated by ordered commutative monoids and by categories of vector spaces: the
finite-dimensional vector spaces are 1-dualizable and all the vector spaces are not. A functor
from `Γ` that is not a symmetric monoidal `(∞, n)`-category is not `m`-dualizable for any `m`,
whatever duals it has.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

open NUpleSimplicialSpace (extensionFunctor)

open GammaCompleteSanity

section Degrees

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- An `m`-dualizable functor is a symmetric monoidal `(∞, n)`-category, and the n-uple
simplicial space that underlies it is an `(∞, n)`-category: a complete n-fold Segal space. -/
theorem isSymmetricMonoidal_and_isCompleteNFoldSegal_of_isMDualizable {m : ℕ}
    (h : IsMDualizable m A) : IsSymmetricMonoidal A ∧ IsCompleteNFoldSegal (A.obj (1 : ℕ)) :=
  ⟨h.1.1, h.1.2 _⟩

/-- Being 0-dualizable is being a symmetric monoidal `(∞, n)`-category: no adjoint is asked. -/
theorem isMDualizable_zero_iff : IsMDualizable 0 A ↔ IsSymmetricMonoidalComplete A :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩⟩

/-- Spelled out in the bar construction, which treats all the degrees alike: the `k`-morphisms
of `A` are the `(k + 1)`-morphisms of its delooping, and a symmetric monoidal
`(∞, n)`-category `A` is `m`-dualizable when the delooping admits adjoints for
`(k + 1)`-morphisms for every `k < m`. -/
theorem isMDualizable_iff_forall_admitsAdjoints (m : ℕ) :
    IsMDualizable m A ↔ IsSymmetricMonoidalComplete A ∧
      ∀ k : ℕ, k < m → AdmitsAdjoints (k + 1) (deloopingSpace A) :=
  and_congr_right fun hA =>
    forall₂_congr fun k _ => (hasAdjointsFor_iff_admitsAdjoints_succ_deloopingSpace A k).trans
      (and_iff_right hA)

/-- Being 1-dualizable means that every object has a dual: the bar construction admits adjoints
for 1-morphisms, and nothing is asked of the morphisms. -/
theorem isMDualizable_one_iff :
    IsMDualizable 1 A ↔
      IsSymmetricMonoidalComplete A ∧ AdmitsAdjoints 1 (deloopingSpace A) :=
  and_congr_right fun hA =>
    ⟨fun h => ((hasAdjointsFor_zero_iff A).1 (h 0 Nat.one_pos)).2, fun h k hk => by
      obtain rfl : k = 0 := by omega
      exact (hasAdjointsFor_zero_iff A).2 ⟨hA, h⟩⟩

/-- The conditions grow with the degree: an `l`-dualizable functor is `m`-dualizable for every
`m ≤ l`. -/
theorem IsMDualizable.of_le {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {m l : ℕ}
    (h : IsMDualizable l A) (hml : m ≤ l) : IsMDualizable m A :=
  ⟨h.1, fun k hk => h.2 k (lt_of_lt_of_le hk hml)⟩

/-- Passing from `m` to `m + 1` adds exactly the adjoints for the `m`-morphisms. -/
theorem isMDualizable_succ_iff (m : ℕ) :
    IsMDualizable (m + 1) A ↔ IsMDualizable m A ∧ HasAdjointsFor m A := by
  constructor
  · intro h
    exact ⟨h.of_le (Nat.le_succ m), h.2 m (Nat.lt_succ_self m)⟩
  · rintro ⟨h, hm⟩
    refine ⟨h.1, fun k hk => ?_⟩
    obtain rfl | hlt := Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hk)
    · exact hm
    · exact h.2 k hlt

/-- From degree `1` on, the adjoints are those of `k`-dualizability, in which duals of objects
are asked in every degree, the degree `0` included. -/
theorem isMDualizable_iff_isKDualizable (m : ℕ) (hm : 0 < m) :
    IsMDualizable m A ↔ IsSymmetricMonoidalComplete A ∧ IsKDualizable m A :=
  and_congr_right fun hA => (isKDualizable_iff_forall_hasAdjointsFor A hA hm).symm

/-- Spelled out in the underlying n-uple simplicial space: for `0 < m`, a symmetric monoidal
`(∞, n)`-category is `m`-dualizable when every object has a dual and the `j`-morphisms of
`A⟨1⟩` have left and right adjoints for `0 < j < m`. -/
theorem isMDualizable_iff (m : ℕ) (hm : 0 < m) :
    IsMDualizable m A ↔ IsSymmetricMonoidalComplete A ∧ AdmitsAdjoints 1 (deloopingSpace A) ∧
      ∀ j : ℕ, 0 < j → j < m → AdmitsAdjoints j (A.obj (1 : ℕ)) :=
  isMDualizable_iff_isKDualizable A m hm

/-- With `n` indices, a functor from `Γ` is a fully dualizable symmetric monoidal
`(∞, n)`-category exactly when it is `n`-dualizable. -/
theorem isFullyDualizableCategory_iff_isMDualizable :
    IsFullyDualizableCategory A ↔ IsMDualizable n A :=
  isFullyDualizableCategory_iff_forall_hasAdjointsFor A

/-- With `n ≥ 1` indices, being `n`-dualizable is having duals: duals for objects and adjoints
for the morphisms of every degree below `n`. -/
theorem isMDualizable_iff_hasDuals (hn : 0 < n) :
    IsMDualizable n A ↔ IsSymmetricMonoidalComplete A ∧ HasDuals A :=
  and_congr_right fun hA => (hasDuals_iff_forall_hasAdjointsFor A hA hn).symm

/-- Above the number of indices the degrees agree: for `m > n`, being `m`-dualizable is being
`(n + 1)`-dualizable, the condition of degree `k` being empty for `k > n`. -/
theorem isMDualizable_iff_of_lt {m : ℕ} (hm : n < m) :
    IsMDualizable m A ↔ IsMDualizable (n + 1) A :=
  ⟨fun h => h.of_le hm, fun h => ⟨h.1, fun k _ => by
    rcases Nat.lt_or_ge k (n + 1) with hk | hk
    · exact h.2 k hk
    · exact (hasAdjointsFor_iff_of_lt A hk).2 h.1⟩⟩

end Degrees

section Ordered

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- A preordered commutative monoid, a symmetric monoidal category with at most one morphism
between two objects, is 1-dualizable exactly when its preorder is antisymmetric and every
element `x` has a dual: an element `y` with `1 ≤ x * y` and `x * y ≤ 1`. -/
theorem isMDualizable_one_orderedGamma_iff :
    IsMDualizable 1 (orderedGamma M) ↔
      (∀ x y : M, x ≤ y → y ≤ x → x = y) ∧ ∀ x : M, ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 :=
  (isMDualizable_one_iff _).trans
    (and_congr (isSymmetricMonoidalComplete_orderedGamma_iff M)
      (admitsAdjoints_deloopingSpace_orderedGamma_iff M))

/-- The ordered group of integers under addition is 1-dualizable, hence fully dualizable: the
dual of `x` is `-x`. -/
theorem isMDualizable_one_orderedGamma_int :
    IsMDualizable 1 (orderedGamma (Multiplicative ℤ)) :=
  (isMDualizable_one_orderedGamma_iff _).2
    ⟨fun _ _ => le_antisymm, fun x => ⟨x⁻¹, (mul_inv_cancel x).ge, (mul_inv_cancel x).le⟩⟩

/-- The ordered monoid of natural numbers under addition is a symmetric monoidal
`(∞, 1)`-category that is not 1-dualizable: the element `1` has no dual. -/
theorem isSymmetricMonoidalComplete_and_not_isMDualizable_one_orderedGamma_nat :
    IsSymmetricMonoidalComplete (orderedGamma (Multiplicative ℕ)) ∧
      ¬ IsMDualizable 1 (orderedGamma (Multiplicative ℕ)) :=
  ⟨(isSymmetricMonoidalComplete_orderedGamma_iff _).2 fun _ _ => le_antisymm, fun h =>
    not_isKDualizable_one_orderedGamma_nat
      ((isMDualizable_iff_isKDualizable _ 1 Nat.one_pos).1 h).2⟩

/-- In degree `0` the notion differs from the one that asks duals of objects in every degree:
the natural numbers are 0-dualizable here, and not there. -/
theorem isMDualizable_zero_and_not_isKDualizable_zero :
    IsMDualizable 0 (orderedGamma (Multiplicative ℕ)) ∧
      ¬ IsKDualizable 0 (orderedGamma (Multiplicative ℕ)) :=
  ⟨(isMDualizable_zero_iff _).2
      isSymmetricMonoidalComplete_and_not_isMDualizable_one_orderedGamma_nat.1,
    not_isKDualizable_orderedGamma_nat 0⟩

/-- Being 0-dualizable asks no adjoint: there is a 0-dualizable functor whose objects do not
all have duals. -/
theorem not_forall_admitsAdjoints_of_isMDualizable_zero :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1,
      IsMDualizable 0 A → AdmitsAdjoints 1 ((delooping A).obj (1 : ℕ)) := fun h =>
  not_admitsAdjoints_deloopingSpace_orderedGamma_nat
    ((admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso _)).1
      (h _ isMDualizable_zero_and_not_isKDualizable_zero.1))

/-- The integers under addition with any two of them related are a symmetric monoidal 1-fold
Segal space in which every object has a dual, and they are not `m`-dualizable for any `m`: the
Segal space is not complete, so they are not a symmetric monoidal `(∞, 1)`-category in this
form. -/
theorem isSymmetricMonoidal_and_hasDuals_and_not_isMDualizable_chaoticInt (m : ℕ) :
    IsSymmetricMonoidal (orderedGamma ChaoticInt) ∧ HasDuals (orderedGamma ChaoticInt) ∧
      ¬ IsMDualizable m (orderedGamma ChaoticInt) :=
  ⟨isSymmetricMonoidal_and_hasDuals_and_not_isFullyDualizableCategory_chaoticInt.1,
    isSymmetricMonoidal_and_hasDuals_and_not_isFullyDualizableCategory_chaoticInt.2.1,
    fun h => isSymmetricMonoidal_orderedGamma_chaoticInt_and_not_isSymmetricMonoidalComplete.2
      h.1⟩

/-- Completeness is asked in degree `0` already: with one index, a symmetric monoidal Segal
space need not be 0-dualizable. -/
theorem not_forall_isMDualizable_zero_of_isSymmetricMonoidal :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1, IsSymmetricMonoidal A →
      IsMDualizable 0 A := fun h =>
  (isSymmetricMonoidal_and_hasDuals_and_not_isMDualizable_chaoticInt 0).2.2
    (h _ (isSymmetricMonoidal_orderedGamma _))

/-- Completeness is asked: with one index, a symmetric monoidal Segal space whose objects have
duals need not be 1-dualizable. -/
theorem not_forall_isMDualizable_one_of_isSymmetricMonoidal :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1, IsSymmetricMonoidal A →
      AdmitsAdjoints 1 ((delooping A).obj (1 : ℕ)) → IsMDualizable 1 A := fun h =>
  (isSymmetricMonoidal_and_hasDuals_and_not_isMDualizable_chaoticInt 1).2.2
    (h _ (isSymmetricMonoidal_orderedGamma _)
      ((admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso _)).2
        (isSymmetricMonoidal_and_hasDuals_and_not_isMDualizable_chaoticInt 1).2.1.1))

end Ordered

section Extension

/-- The ordered group of integers, regarded as a symmetric monoidal `(∞, 2)`-category with only
identity 2-morphisms, is 1-dualizable and not 2-dualizable: every object has a dual, and the
1-morphism `0 ≤ 1` has no adjoint. The degrees differ. -/
theorem isMDualizable_one_and_not_two_orderedGamma_int_extension :
    IsMDualizable 1 (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ∧
      ¬ IsMDualizable 2 (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) :=
  ⟨(isMDualizable_iff_isKDualizable _ 1 Nat.one_pos).2
      ⟨isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_int_extension.1,
        isKDualizable_one_orderedGamma_int_extension⟩,
    fun h => not_isKDualizable_two_orderedGamma_int_extension
      ((isMDualizable_iff_isKDualizable _ 2 Nat.two_pos).1 h).2⟩

/-- Being 1-dualizable asks nothing of the 1-morphisms: there is a 1-dualizable functor whose
underlying 2-uple simplicial space does not admit adjoints for 1-morphisms. -/
theorem not_forall_admitsAdjoints_one_of_isMDualizable_one :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2,
      IsMDualizable 1 A → AdmitsAdjoints 1 (A.obj (1 : ℕ)) := fun h =>
  isMDualizable_one_and_not_two_orderedGamma_int_extension.2
    ((isMDualizable_succ_iff _ 1).2
      ⟨isMDualizable_one_and_not_two_orderedGamma_int_extension.1,
        (hasAdjointsFor_iff_of_pos _ Nat.one_pos).2
          ⟨isMDualizable_one_and_not_two_orderedGamma_int_extension.1.1,
            h _ isMDualizable_one_and_not_two_orderedGamma_int_extension.1⟩⟩)

/-- The group of integers with only identity morphisms, regarded as a symmetric monoidal
`(∞, 2)`-category with only identity 2-morphisms, is 2-dualizable, that is, fully
dualizable. -/
theorem isMDualizable_two_orderedGamma_discreteOrder_int_extension :
    IsMDualizable 2 (orderedGamma (DiscreteOrder (Multiplicative ℤ)) ⋙ extensionFunctor 1) :=
  (isFullyDualizableCategory_iff_isMDualizable _).1
    isFullyDualizableCategory_orderedGamma_discreteOrder_int_extension

end Extension

section Vect

variable (K : Type u) [Field K]

/-- The vector spaces over a field, with the tensor product, are a symmetric monoidal
`(∞, 1)`-category that is not 1-dualizable: a vector space of infinite dimension has no
dual. -/
theorem isMDualizable_zero_and_not_isMDualizable_one_vectGamma :
    IsMDualizable 0 (vectGamma K) ∧ ¬ IsMDualizable 1 (vectGamma K) :=
  ⟨(isMDualizable_zero_iff _).2 (isSymmetricMonoidalComplete_vectGamma K), fun h =>
    (isSymmetricMonoidal_and_not_hasDuals_vectGamma K).2
      ((isMDualizable_iff_hasDuals _ Nat.one_pos).1 h).2⟩

/-- The vector spaces of finite dimension are 1-dualizable, that is, fully dualizable. -/
theorem isMDualizable_one_fdVectGamma : IsMDualizable 1 (fdVectGamma K) :=
  (isMDualizable_iff_hasDuals _ Nat.one_pos).2
    ⟨isSymmetricMonoidalComplete_fdVectGamma K,
      (isSymmetricMonoidal_and_hasDuals_fdVectGamma K).2⟩

end Vect

section NotEvery

/-- The constant functor from `Γ` on a set with two elements, a discrete space with no index,
is not 0-dualizable although no adjoint is asked there: its value at `⟨0⟩` is not a point, so
it is not a symmetric monoidal `(∞, 0)`-category. -/
theorem not_isMDualizable_zero_const_discrete_bool :
    ¬ IsMDualizable (n := 0) 0 ((Functor.const SegalGamma).obj
      ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).obj
        ((SimplicialObject.const Type).obj Bool))) := fun h => by
  obtain ⟨hU⟩ := (isSymmetricMonoidalComplete_const_discrete_iff 0 Bool).1 h.1
  exact Bool.false_ne_true (hU.uniq false |>.trans (hU.uniq true).symm)

/-- In degree `0` the condition is not empty: not every functor from `Γ` to spaces is
0-dualizable. -/
theorem not_forall_isMDualizable_zero :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0, IsMDualizable 0 A := fun h =>
  not_isMDualizable_zero_const_discrete_bool (h _)

end NotEvery

end HigherCat
