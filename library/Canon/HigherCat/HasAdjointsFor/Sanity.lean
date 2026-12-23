import Canon.HigherCat.HasAdjointsFor
import Canon.HigherCat.FullyDualizableCategory.Sanity

/-!
# Tests of adjoints for the morphisms of one degree

* The form: having adjoints for the morphisms of a degree is said of symmetric monoidal
  `(∞, n)`-categories only. Among these, in the degree `0` the bar construction, the
  underlying space of the delooping, admits adjoints for 1-morphisms, in a degree `k > 0` the
  underlying n-uple simplicial space admits adjoints for `k`-morphisms, and in every degree
  `k` the bar construction admits adjoints for `(k + 1)`-morphisms. Above the number of
  indices no adjoint is asked.
* The notions built from it: for a symmetric monoidal `(∞, n)`-category, `m`-dualizable is
  having adjoints for `k`-morphisms for every `k < m`, and fully dualizable, or having duals,
  is the same for every `k < n`.
* Vector spaces and preordered commutative monoids, in the degree `0`: the finite-dimensional
  vector spaces have duals and all vector spaces do not; a preordered commutative monoid has
  adjoints for 0-morphisms exactly when its preorder is antisymmetric and every element has a
  dual, so the integers under addition do and the natural numbers do not. The integers with
  any two of them related do not either, although every element has a dual: they are not
  complete.
* The degrees are independent. The integers with their order, regarded with identity
  2-morphisms only, have adjoints for 0-morphisms and not for 1-morphisms, as `0 ≤ 1` has no
  adjoint. The natural numbers with only identity morphisms have adjoints for 1-morphisms and
  not for 0-morphisms.
* Not every functor from `Γ` qualifies, even in a degree above the number of indices: a set
  with two elements, constant over `Γ`, is an `(∞, 0)`-category that carries no product.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

open NUpleSimplicialSpace (extensionFunctor)

open GammaCompleteSanity

/-! ### The form -/

section Form

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- A functor with adjoints for the morphisms of some degree is a symmetric monoidal
`(∞, n)`-category, and the n-uple simplicial space that underlies it is an `(∞, n)`-category:
a complete n-fold Segal space. -/
theorem isSymmetricMonoidal_and_isCompleteNFoldSegal_of_hasAdjointsFor {k : ℕ}
    (h : HasAdjointsFor k A) :
    IsSymmetricMonoidal A ∧ IsCompleteNFoldSegal (A.obj (1 : ℕ)) :=
  ⟨h.1.1, h.1.2 _⟩

/-- Adjoints for 0-morphisms are duals for objects: for a symmetric monoidal
`(∞, n)`-category `A`, the bar construction of `A`, to which the underlying space of the
delooping is isomorphic and whose 1-morphisms are the objects of `A`, admits adjoints for
1-morphisms. -/
theorem hasAdjointsFor_zero_iff :
    HasAdjointsFor 0 A ↔ IsSymmetricMonoidalComplete A ∧ AdmitsAdjoints 1 (deloopingSpace A) :=
  and_congr_right fun _ =>
    ⟨fun h => (admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso A)).1 (h.1 rfl),
      fun h => ⟨fun _ => (admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso A)).2 h,
        fun h0 => absurd h0 (lt_irrefl 0)⟩⟩

/-- In a degree `k > 0` the condition on a symmetric monoidal `(∞, n)`-category is on the
`k`-morphisms of the underlying n-uple simplicial space. -/
theorem hasAdjointsFor_iff_of_pos {k : ℕ} (hk : 0 < k) :
    HasAdjointsFor k A ↔ IsSymmetricMonoidalComplete A ∧ AdmitsAdjoints k (A.obj (1 : ℕ)) :=
  and_congr_right fun _ =>
    ⟨fun h => h.2 hk, fun h => ⟨fun h0 => absurd h0 hk.ne', fun _ => h⟩⟩

/-- In every degree `k`, a symmetric monoidal `(∞, n)`-category has adjoints for
`k`-morphisms exactly when its delooping admits adjoints for `(k + 1)`-morphisms: the
`k`-morphisms of `A` are the `(k + 1)`-morphisms of the delooping. -/
theorem hasAdjointsFor_iff_admitsAdjoints_succ_deloopingSpace (k : ℕ) :
    HasAdjointsFor k A ↔
      IsSymmetricMonoidalComplete A ∧ AdmitsAdjoints (k + 1) (deloopingSpace A) := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · exact hasAdjointsFor_zero_iff A
  · exact (hasAdjointsFor_iff_of_pos A hk).trans
      (and_congr_right fun _ => (admitsAdjoints_succ_deloopingSpace_iff A k hk).symm)

/-- Above the number of indices no adjoint is asked: for `k > n` the functors with adjoints
for `k`-morphisms are all the symmetric monoidal `(∞, n)`-categories. -/
theorem hasAdjointsFor_iff_of_lt {k : ℕ} (hk : n < k) :
    HasAdjointsFor k A ↔ IsSymmetricMonoidalComplete A :=
  (hasAdjointsFor_iff_of_pos A (Nat.zero_lt_of_lt hk)).trans
    (and_iff_left (admitsAdjoints_of_eq_zero_or_lt _ (Or.inr hk)))

end Form

/-! ### Dualizability is built from the degrees -/

section Dualizable

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- For `m > 0`, a symmetric monoidal `(∞, n)`-category is `m`-dualizable exactly when it has
adjoints for `k`-morphisms for every `k` with `0 ≤ k ≤ m - 1`. -/
theorem isKDualizable_iff_forall_hasAdjointsFor (hA : IsSymmetricMonoidalComplete A) {m : ℕ}
    (hm : 0 < m) : IsKDualizable m A ↔ ∀ k : ℕ, k < m → HasAdjointsFor k A :=
  ⟨fun h k hk => ⟨hA, fun _ => ((hasAdjointsFor_zero_iff A).2 ⟨hA, h.1⟩).2.1 rfl,
      fun hk0 => h.2 k hk0 hk⟩,
    fun h => ⟨((hasAdjointsFor_zero_iff A).1 (h 0 hm)).2, fun j hj hjm => (h j hjm).2.2 hj⟩⟩

/-- With `n` indices, a functor is a fully dualizable symmetric monoidal `(∞, n)`-category
exactly when it is a symmetric monoidal `(∞, n)`-category that has adjoints for `k`-morphisms
for every `k` with `0 ≤ k ≤ n - 1`. -/
theorem isFullyDualizableCategory_iff_forall_hasAdjointsFor :
    IsFullyDualizableCategory A ↔
      IsSymmetricMonoidalComplete A ∧ ∀ k : ℕ, k < n → HasAdjointsFor k A :=
  and_congr_right fun hA =>
    ⟨fun h k hk => ⟨hA, fun _ => h.1 (Nat.zero_lt_of_lt hk), fun hk0 => h.2 k hk0 hk⟩,
      fun h => ⟨fun hn => (h 0 hn).2.1 rfl, fun j hj hjn => (h j hjn).2.2 hj⟩⟩

/-- With `n > 0` indices, a symmetric monoidal `(∞, n)`-category has duals exactly when it has
adjoints for `k`-morphisms for every `k` with `0 ≤ k ≤ n - 1`. -/
theorem hasDuals_iff_forall_hasAdjointsFor (hA : IsSymmetricMonoidalComplete A) (hn : 0 < n) :
    HasDuals A ↔ ∀ k : ℕ, k < n → HasAdjointsFor k A :=
  (isKDualizable_iff_hasDuals A).symm.trans (isKDualizable_iff_forall_hasAdjointsFor A hA hn)

end Dualizable

/-! ### Vector spaces -/

section Vect

universe v

variable (K : Type v) [Field K]

/-- The finite-dimensional vector spaces over a field under the tensor product, a symmetric
monoidal `(∞, 1)`-category, have adjoints for 0-morphisms: every finite-dimensional vector
space has a dual. -/
theorem hasAdjointsFor_zero_fdVectGamma : HasAdjointsFor 0 (fdVectGamma K) :=
  (hasAdjointsFor_zero_iff _).2
    ⟨isSymmetricMonoidalComplete_fdVectGamma K, (hasDuals_fdVectGamma K).1⟩

/-- All vector spaces over a field under the tensor product are a symmetric monoidal
`(∞, 1)`-category that does not have adjoints for 0-morphisms: a vector space of infinite
dimension has no dual. -/
theorem isSymmetricMonoidalComplete_and_not_hasAdjointsFor_zero_vectGamma :
    IsSymmetricMonoidalComplete (vectGamma K) ∧ ¬ HasAdjointsFor 0 (vectGamma K) :=
  ⟨isSymmetricMonoidalComplete_vectGamma K, fun h => not_hasDuals_vectGamma K
    ((hasDuals_iff_of_le_one _ le_rfl).2 ((hasAdjointsFor_zero_iff _).1 h).2)⟩

end Vect

/-! ### Preordered commutative monoids -/

section Ordered

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The functor of a preordered commutative monoid has adjoints for 0-morphisms exactly when
the preorder is antisymmetric, which makes it a symmetric monoidal `(∞, 1)`-category, and
every element `x` has a dual: an element `y` with `1 ≤ x * y` and `x * y ≤ 1`. -/
theorem hasAdjointsFor_zero_orderedGamma_iff :
    HasAdjointsFor 0 (orderedGamma M) ↔
      (∀ x y : M, x ≤ y → y ≤ x → x = y) ∧ ∀ x : M, ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 :=
  (hasAdjointsFor_zero_iff _).trans
    (and_congr (isSymmetricMonoidalComplete_orderedGamma_iff M)
      (admitsAdjoints_deloopingSpace_orderedGamma_iff M))

end Ordered

/-- The ordered group of integers under addition has adjoints for 0-morphisms: the dual of
`x` is `-x`. -/
theorem hasAdjointsFor_zero_orderedGamma_int :
    HasAdjointsFor 0 (orderedGamma (Multiplicative ℤ)) :=
  (hasAdjointsFor_zero_orderedGamma_iff _).2 ⟨fun _ _ => le_antisymm, fun x =>
    ⟨x⁻¹, (mul_inv_cancel x).symm.le, (mul_inv_cancel x).le⟩⟩

/-- The ordered monoid of natural numbers under addition does not have adjoints for
0-morphisms: the element `1` has no dual. -/
theorem not_hasAdjointsFor_zero_orderedGamma_nat :
    ¬ HasAdjointsFor 0 (orderedGamma (Multiplicative ℕ)) := fun h =>
  not_admitsAdjoints_deloopingSpace_orderedGamma_nat ((hasAdjointsFor_zero_iff _).1 h).2

/-- Duals are asked in the degree `0`: with one index, a symmetric monoidal
`(∞, 1)`-category need not have adjoints for 0-morphisms. -/
theorem not_forall_hasAdjointsFor_zero_of_isSymmetricMonoidalComplete :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1, IsSymmetricMonoidalComplete A →
      HasAdjointsFor 0 A := fun h =>
  not_hasAdjointsFor_zero_orderedGamma_nat
    (h _ ((isSymmetricMonoidalComplete_orderedGamma_iff _).2 fun _ _ => le_antisymm))

/-- The integers under addition with any two of them related are a symmetric monoidal 1-fold
Segal space in which every object has a dual, and they do not have adjoints for 0-morphisms:
the Segal space is not complete, so they are not a symmetric monoidal `(∞, 1)`-category in
this form. -/
theorem isSymmetricMonoidal_and_hasDuals_and_not_hasAdjointsFor_zero_chaoticInt :
    IsSymmetricMonoidal (orderedGamma ChaoticInt) ∧ HasDuals (orderedGamma ChaoticInt) ∧
      ¬ HasAdjointsFor 0 (orderedGamma ChaoticInt) :=
  ⟨isSymmetricMonoidal_orderedGamma _,
    isSymmetricMonoidal_and_hasDuals_and_not_isFullyDualizableCategory_chaoticInt.2.1,
    fun h => isSymmetricMonoidal_orderedGamma_chaoticInt_and_not_isSymmetricMonoidalComplete.2
      h.1⟩

/-- Completeness is asked: with one index, a symmetric monoidal Segal space whose objects have
duals need not have adjoints for 0-morphisms. -/
theorem not_forall_hasAdjointsFor_zero_of_isSymmetricMonoidal :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1, IsSymmetricMonoidal A →
      AdmitsAdjoints 1 ((delooping A).obj (1 : ℕ)) → HasAdjointsFor 0 A := fun h =>
  isSymmetricMonoidal_and_hasDuals_and_not_hasAdjointsFor_zero_chaoticInt.2.2
    (h _ (isSymmetricMonoidal_orderedGamma _)
      ((admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso _)).2
        isSymmetricMonoidal_and_hasDuals_and_not_hasAdjointsFor_zero_chaoticInt.2.1.1))

/-! ### The degrees are independent -/

/-- The ordered group of integers, regarded with identity 2-morphisms only, has adjoints for
0-morphisms: the objects and their duals are those of the integers. -/
theorem hasAdjointsFor_zero_orderedGamma_int_extension :
    HasAdjointsFor 0 (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) :=
  (hasAdjointsFor_zero_iff _).2
    ⟨isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_int_extension.1,
      isKDualizable_one_orderedGamma_int_extension.1⟩

/-- The ordered group of integers, regarded with identity 2-morphisms only, does not have
adjoints for 1-morphisms: the morphism `0 ≤ 1` has no adjoint. -/
theorem not_hasAdjointsFor_one_orderedGamma_int_extension :
    ¬ HasAdjointsFor 1 (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) := fun h =>
  not_isKDualizable_two_orderedGamma_int_extension
    ((isKDualizable_two_iff _).2 ⟨isKDualizable_one_orderedGamma_int_extension.1,
      ((hasAdjointsFor_iff_of_pos _ Nat.one_pos).1 h).2⟩)

/-- Adjoints for 0-morphisms do not give adjoints for 1-morphisms. -/
theorem not_forall_hasAdjointsFor_one_of_hasAdjointsFor_zero :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, HasAdjointsFor 0 A → HasAdjointsFor 1 A :=
  fun h => not_hasAdjointsFor_one_orderedGamma_int_extension
    (h _ hasAdjointsFor_zero_orderedGamma_int_extension)

/-- Adjoints are asked in the degree `1`: with two indices, a symmetric monoidal
`(∞, 2)`-category need not have adjoints for 1-morphisms. -/
theorem not_forall_hasAdjointsFor_one_of_isSymmetricMonoidalComplete :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, IsSymmetricMonoidalComplete A →
      HasAdjointsFor 1 A := fun h =>
  not_hasAdjointsFor_one_orderedGamma_int_extension
    (h _ isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_int_extension.1)

/-- The natural numbers with only identity morphisms, regarded with identity 2-morphisms only,
have adjoints for 1-morphisms: every 1-morphism is an identity, which is adjoint to itself. -/
theorem hasAdjointsFor_one_orderedGamma_discreteNat_extension :
    HasAdjointsFor 1 (orderedGamma DiscreteNat ⋙ extensionFunctor 1) :=
  (hasAdjointsFor_iff_of_pos _ Nat.one_pos).2
    ⟨isSymmetricMonoidalComplete_orderedGamma_discreteOrder_extension _,
      admitsAdjoints_one_orderedGamma_discreteNat_extension⟩

/-- The natural numbers with only identity morphisms, regarded with identity 2-morphisms only,
do not have adjoints for 0-morphisms: the element `1` has no dual, as no sum `1 + y` is
`0`. -/
theorem not_hasAdjointsFor_zero_orderedGamma_discreteNat_extension :
    ¬ HasAdjointsFor 0 (orderedGamma DiscreteNat ⋙ extensionFunctor 1) := fun h =>
  not_isKDualizable_one_orderedGamma_discreteNat_extension
    ((isKDualizable_one_iff _).2 ((hasAdjointsFor_zero_iff _).1 h).2)

/-- Adjoints for 1-morphisms do not give adjoints for 0-morphisms: the condition is on one
degree, not on all the degrees up to it. -/
theorem not_forall_hasAdjointsFor_zero_of_hasAdjointsFor_one :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, HasAdjointsFor 1 A → HasAdjointsFor 0 A :=
  fun h => not_hasAdjointsFor_zero_orderedGamma_discreteNat_extension
    (h _ hasAdjointsFor_one_orderedGamma_discreteNat_extension)

/-! ### Not every functor -/

/-- The constant functor from `Γ` on a set with two elements, a discrete space with no index,
does not have adjoints for 1-morphisms although its value is an `(∞, 0)`-category of which no
adjoint is asked in the degree `1`: its value at `⟨0⟩` is not a point, so it is not a
symmetric monoidal `(∞, 0)`-category. -/
theorem isCompleteNFoldSegal_and_not_hasAdjointsFor_one_const_discrete_bool :
    IsCompleteNFoldSegal (n := 0) ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).obj
        ((SimplicialObject.const Type).obj Bool)) ∧
      ¬ HasAdjointsFor (n := 0) 1 ((Functor.const SegalGamma).obj
        ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).obj
          ((SimplicialObject.const Type).obj Bool))) :=
  ⟨isCompleteNFoldSegal_const_discrete 0 Bool, fun h => by
    obtain ⟨hU⟩ := (isSymmetricMonoidalComplete_const_discrete_iff 0 Bool).1 h.1
    exact Bool.false_ne_true (hU.uniq false |>.trans (hU.uniq true).symm)⟩

/-- The symmetric monoidal structure is asked: with no index, a functor from `Γ` whose
underlying space is an `(∞, 0)`-category need not have adjoints for 1-morphisms, although no
adjoint is asked there. -/
theorem not_forall_hasAdjointsFor_one_of_isCompleteNFoldSegal :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0, IsCompleteNFoldSegal (A.obj (1 : ℕ)) →
      HasAdjointsFor 1 A := fun h =>
  isCompleteNFoldSegal_and_not_hasAdjointsFor_one_const_discrete_bool.2
    (h _ isCompleteNFoldSegal_and_not_hasAdjointsFor_one_const_discrete_bool.1)

end HigherCat
