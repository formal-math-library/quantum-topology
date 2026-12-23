import Canon.HigherCat.FullyDualizableCategory
import Canon.HigherCat.Extension.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.KDualizable.Sanity
import Canon.HigherCat.KDualizableObject.Sanity
import Canon.Lemmas.FurtherTheory.FdPartExamples.Cells

/-!
# Tests of fully dualizable symmetric monoidal `(∞, n)`-categories

* The degrees: a fully dualizable functor is a symmetric monoidal `(∞, n)`-category; among
  these, fully dualizable is `n`-dualizable, and for `0 < n` it is having duals. With no index
  nothing more is asked, with one index the objects have duals, with two indices moreover the
  1-morphisms have adjoints. In every case the delooping has adjoints.
* Vector spaces: the finite-dimensional vector spaces over a field under the tensor product
  are fully dualizable, all the vector spaces are not.
* Preordered commutative monoids, symmetric monoidal categories with at most one morphism
  between two objects: fully dualizable exactly when the preorder is antisymmetric and every
  element has a dual, which for a partial order is an inverse. The integers under addition
  are, the natural numbers are not, and the integers with any two of them related are not:
  they have duals and are not complete.
* One dimension up: the integers with identity 2-morphisms only have duals for objects and are
  not fully dualizable, as the morphism `0 ≤ 1` has no adjoint. So fully dualizable asks more
  than duals for objects, and it asks adjoints of all 1-morphisms. The integers with only
  identity 1-morphisms and 2-morphisms are fully dualizable.
* With three indices the 2-morphisms need adjoints too: the natural numbers as 2-morphisms, with one
  object and one 1-morphism, are not fully dualizable.
* The other way: the natural numbers with only identity morphisms have adjoints for all
  morphisms of positive degree and are not fully dualizable, as `1` has no dual. So adjoints in
  the underlying space do not give the duals of the objects.
* Not every functor from `Γ` qualifies, even with no index: a set with two elements, constant
  over `Γ`, carries no product.
* Objects: every object of a fully dualizable category is a fully dualizable object, and so is
  every object in the essential image of one. All the vector spaces are not a fully dualizable
  category, and their fully dualizable objects are the finite-dimensional spaces.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

open NUpleSimplicialSpace (extensionFunctor)

open GammaCompleteSanity

/-! ### The degrees -/

section Degrees

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- A fully dualizable functor is a symmetric monoidal `(∞, n)`-category, and the n-uple
simplicial space that underlies it is an `(∞, n)`-category: a complete n-fold Segal space. -/
theorem isSymmetricMonoidal_and_isCompleteNFoldSegal_of_isFullyDualizableCategory
    (h : IsFullyDualizableCategory A) :
    IsSymmetricMonoidal A ∧ IsCompleteNFoldSegal (A.obj (1 : ℕ)) :=
  ⟨h.1.1, h.1.2 _⟩

/-- With `n > 0` indices, a symmetric monoidal `(∞, n)`-category is fully dualizable exactly
when it is `n`-dualizable: the underlying space of the delooping is isomorphic to the bar
construction, in which `n`-dualizable asks the duals. -/
theorem isFullyDualizableCategory_iff_isKDualizable (hn : 0 < n) :
    IsFullyDualizableCategory A ↔ IsSymmetricMonoidalComplete A ∧ IsKDualizable n A :=
  and_congr_right fun _ =>
    ⟨fun h => ⟨(admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso A)).1 (h.1 hn), h.2⟩,
      fun h => ⟨fun _ => (admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso A)).2 h.1, h.2⟩⟩

/-- With `n > 0` indices, a symmetric monoidal `(∞, n)`-category is fully dualizable exactly
when it has duals: duals for the objects and adjoints in the underlying n-uple simplicial
space. -/
theorem isFullyDualizableCategory_iff_hasDuals (hn : 0 < n) :
    IsFullyDualizableCategory A ↔ IsSymmetricMonoidalComplete A ∧ HasDuals A :=
  (isFullyDualizableCategory_iff_isKDualizable A hn).trans
    (and_congr_right fun _ => isKDualizable_iff_hasDuals A)

/-- With no index nothing more is asked: every symmetric monoidal `(∞, 0)`-category is fully
dualizable. -/
theorem isFullyDualizableCategory_zero_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0) :
    IsFullyDualizableCategory A ↔ IsSymmetricMonoidalComplete A :=
  ⟨fun h => h.1, fun h =>
    ⟨h, fun h0 => absurd h0 (lt_irrefl 0), fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

/-- A symmetric monoidal `(∞, n)`-category is fully dualizable exactly when its delooping has
adjoints: the objects of `A` are the 1-morphisms of the delooping and the `j`-morphisms of `A`
are its `(j + 1)`-morphisms. -/
theorem isFullyDualizableCategory_iff_hasAdjoints_deloopingSpace :
    IsFullyDualizableCategory A ↔
      IsSymmetricMonoidalComplete A ∧ HasAdjoints (deloopingSpace A) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact (isFullyDualizableCategory_zero_iff A).trans
      (iff_self_and.2 fun _ j hj0 hj1 => absurd hj1 (by omega))
  · exact (isFullyDualizableCategory_iff_hasDuals A hn).trans
      (and_congr_right fun _ => hasDuals_iff_hasAdjoints_deloopingSpace A hn)

/-- With one index, a symmetric monoidal `(∞, 1)`-category is fully dualizable exactly when
every object has a dual; nothing is asked of the 1-morphisms. -/
theorem isFullyDualizableCategory_one_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) :
    IsFullyDualizableCategory A ↔
      IsSymmetricMonoidalComplete A ∧ AdmitsAdjoints 1 (deloopingSpace A) :=
  (isFullyDualizableCategory_iff_isKDualizable A Nat.one_pos).trans
    (and_congr_right fun _ => isKDualizable_one_iff A)

/-- With two indices, a symmetric monoidal `(∞, 2)`-category is fully dualizable exactly when
every object has a dual and every 1-morphism has a left and a right adjoint; nothing is asked
of the 2-morphisms. -/
theorem isFullyDualizableCategory_two_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) :
    IsFullyDualizableCategory A ↔ IsSymmetricMonoidalComplete A ∧
      AdmitsAdjoints 1 (deloopingSpace A) ∧ AdmitsAdjoints 1 (A.obj (1 : ℕ)) :=
  (isFullyDualizableCategory_iff_isKDualizable A Nat.two_pos).trans
    (and_congr_right fun _ => isKDualizable_two_iff A)

end Degrees

/-! ### Vector spaces -/

section Vect

variable (K : Type u) [Field K]

/-- The finite-dimensional vector spaces over a field under the tensor product are a fully
dualizable symmetric monoidal `(∞, 1)`-category: a finite-dimensional vector space is dual to
itself, by the dot product in coordinates. -/
theorem isFullyDualizableCategory_fdVectGamma : IsFullyDualizableCategory (fdVectGamma K) :=
  (isFullyDualizableCategory_iff_hasDuals _ Nat.one_pos).2
    ⟨isSymmetricMonoidalComplete_fdVectGamma K, hasDuals_fdVectGamma K⟩

/-- All the vector spaces over a field under the tensor product are a symmetric monoidal
`(∞, 1)`-category that is not fully dualizable: a vector space of infinite dimension has no
dual. -/
theorem isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_vectGamma :
    IsSymmetricMonoidalComplete (vectGamma K) ∧ ¬ IsFullyDualizableCategory (vectGamma K) :=
  ⟨isSymmetricMonoidalComplete_vectGamma K, fun h =>
    not_hasDuals_vectGamma K ((isFullyDualizableCategory_iff_hasDuals _ Nat.one_pos).1 h).2⟩

end Vect

/-! ### Preordered commutative monoids -/

/-- The functor of a preordered commutative monoid is fully dualizable exactly when the
preorder is antisymmetric, which makes it a symmetric monoidal `(∞, 1)`-category, and every
element `x` has a dual: an element `y` with `1 ≤ x * y` and `x * y ≤ 1`. -/
theorem isFullyDualizableCategory_orderedGamma_iff (M : Type u) [CommMonoid M] [Preorder M]
    [MulLeftMono M] :
    IsFullyDualizableCategory (orderedGamma M) ↔
      (∀ x y : M, x ≤ y → y ≤ x → x = y) ∧ ∀ x : M, ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 :=
  (isFullyDualizableCategory_one_iff _).trans
    (and_congr (isSymmetricMonoidalComplete_orderedGamma_iff M)
      (admitsAdjoints_deloopingSpace_orderedGamma_iff M))

/-- The functor of a partially ordered commutative monoid is fully dualizable exactly when
every element has an inverse: a dual of `x` is then an inverse of `x`. -/
theorem isFullyDualizableCategory_orderedGamma_iff_exists_mul_eq_one (M : Type u)
    [CommMonoid M] [PartialOrder M] [MulLeftMono M] :
    IsFullyDualizableCategory (orderedGamma M) ↔ ∀ x : M, ∃ y, x * y = 1 :=
  (isFullyDualizableCategory_orderedGamma_iff M).trans
    ⟨fun h x => (h.2 x).imp fun _ hy => le_antisymm hy.2 hy.1,
      fun h => ⟨fun _ _ => le_antisymm, fun x => (h x).imp fun _ hy => ⟨hy.ge, hy.le⟩⟩⟩

/-- The ordered group of integers under addition is fully dualizable: the dual of `x` is
`-x`. -/
theorem isFullyDualizableCategory_orderedGamma_int :
    IsFullyDualizableCategory (orderedGamma (Multiplicative ℤ)) :=
  (isFullyDualizableCategory_orderedGamma_iff_exists_mul_eq_one _).2 fun x =>
    ⟨x⁻¹, mul_inv_cancel x⟩

/-- The ordered monoid of natural numbers under addition is a symmetric monoidal
`(∞, 1)`-category that is not fully dualizable: the element `1` has no dual. -/
theorem isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_orderedGamma_nat :
    IsSymmetricMonoidalComplete (orderedGamma (Multiplicative ℕ)) ∧
      ¬ IsFullyDualizableCategory (orderedGamma (Multiplicative ℕ)) :=
  ⟨(isSymmetricMonoidalComplete_orderedGamma_iff _).2 fun _ _ => le_antisymm, fun h => by
    obtain ⟨y, hy⟩ := (isFullyDualizableCategory_orderedGamma_iff_exists_mul_eq_one _).1 h
      (Multiplicative.ofAdd 1)
    have h2 : (1 : ℕ) + Multiplicative.toAdd y = 0 := congrArg Multiplicative.toAdd hy
    omega⟩

/-- The ordered monoid of natural numbers under addition is not fully dualizable. -/
theorem not_isFullyDualizableCategory_orderedGamma_nat :
    ¬ IsFullyDualizableCategory (orderedGamma (Multiplicative ℕ)) :=
  isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_orderedGamma_nat.2

/-- The integers under addition with any two of them related are a symmetric monoidal 1-fold
Segal space in which every object has a dual, and they are not fully dualizable: the Segal
space is not complete, so they are not a symmetric monoidal `(∞, 1)`-category in this form. -/
theorem isSymmetricMonoidal_and_hasDuals_and_not_isFullyDualizableCategory_chaoticInt :
    IsSymmetricMonoidal (orderedGamma ChaoticInt) ∧ HasDuals (orderedGamma ChaoticInt) ∧
      ¬ IsFullyDualizableCategory (orderedGamma ChaoticInt) :=
  ⟨isSymmetricMonoidal_orderedGamma _,
    (isKDualizable_iff_hasDuals _).1
      ((isKDualizable_one_orderedGamma_iff _).2 fun _ => ⟨1, trivial, trivial⟩),
    fun h => isSymmetricMonoidal_orderedGamma_chaoticInt_and_not_isSymmetricMonoidalComplete.2
      h.1⟩

/-- Completeness is asked: with one index, a symmetric monoidal Segal space whose objects have
duals need not be fully dualizable. -/
theorem not_forall_isFullyDualizableCategory_of_isSymmetricMonoidal :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1, IsSymmetricMonoidal A →
      AdmitsAdjoints 1 ((delooping A).obj (1 : ℕ)) → IsFullyDualizableCategory A := fun h =>
  isSymmetricMonoidal_and_hasDuals_and_not_isFullyDualizableCategory_chaoticInt.2.2
    (h _ (isSymmetricMonoidal_orderedGamma _)
      ((admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso _)).2
        isSymmetricMonoidal_and_hasDuals_and_not_isFullyDualizableCategory_chaoticInt.2.1.1))

/-! ### One dimension up -/

/-- Regarding a symmetric monoidal `(∞, n)`-category with at least one index in one dimension
more, with only identity morphisms in the new dimension, gives a symmetric monoidal
`(∞, n + 1)`-category. -/
theorem IsSymmetricMonoidalComplete.comp_extensionFunctor {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalComplete (A ⋙ extensionFunctor (n + 1)) :=
  ⟨⟨fun m => isNFoldSegal_extensionFunctor_obj
      (fun k => (hA.1.1 m).1.kanComplex_obj (Fin.last _) k) (hA.1.1 m),
    fun m k => hA.1.2 m ((initFunctor (n + 1)).op.obj k)⟩,
    fun m => isCompleteNFoldSegal_extensionFunctor_obj (hA.2 m)⟩

/-- The ordered group of integers, regarded as a symmetric monoidal `(∞, 2)`-category with only
identity 2-morphisms, is not fully dualizable: its objects have duals, but its 1-morphism
`0 ≤ 1` has no adjoint. -/
theorem isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_int_extension :
    IsSymmetricMonoidalComplete (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ∧
      ¬ IsFullyDualizableCategory (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) :=
  ⟨((isSymmetricMonoidalComplete_orderedGamma_iff _).2
      fun _ _ => le_antisymm).comp_extensionFunctor, fun h =>
    not_isKDualizable_two_orderedGamma_int_extension
      ((isFullyDualizableCategory_iff_isKDualizable _ Nat.two_pos).1 h).2⟩

/-- Duals for objects are not enough: with two indices, a 1-dualizable symmetric monoidal
`(∞, 2)`-category need not be fully dualizable. -/
theorem not_forall_isFullyDualizableCategory_of_isKDualizable_one :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, IsSymmetricMonoidalComplete A →
      IsKDualizable 1 A → IsFullyDualizableCategory A := fun h =>
  isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_int_extension.2
    (h _ isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_int_extension.1
      isKDualizable_one_orderedGamma_int_extension)

/-- The same on the delooping itself: with two indices, adjoints for the 1-morphisms of the
underlying space of the delooping, which are duals of the objects, do not make a symmetric
monoidal `(∞, 2)`-category fully dualizable. -/
theorem not_forall_isFullyDualizableCategory_of_admitsAdjoints_one_delooping :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, IsSymmetricMonoidalComplete A →
      AdmitsAdjoints 1 ((delooping A).obj (1 : ℕ)) → IsFullyDualizableCategory A := fun h =>
  isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_int_extension.2
    (h _ isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_int_extension.1
      ((admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso _)).2
        isKDualizable_one_orderedGamma_int_extension.1))

/-- With two indices, fully dualizable gives adjoints for the 1-morphisms of the underlying
2-uple simplicial space, which duals for objects alone do not give. -/
theorem admitsAdjoints_one_of_isFullyDualizableCategory
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) (h : IsFullyDualizableCategory A) :
    AdmitsAdjoints 1 (A.obj (1 : ℕ)) :=
  ((isFullyDualizableCategory_two_iff A).1 h).2.2

/-- Adjoints for the 1-morphisms are not enough with three indices, where the 2-morphisms need
adjoints too. The counterexample has one object, one 1-morphism, the natural numbers as
2-morphisms, composed by addition, and identity 3-morphisms only: the 2-morphism `1` has no
adjoint, as no sum `1 + y` is `0`. -/
theorem not_forall_isFullyDualizableCategory_of_admitsAdjoints_one :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidalComplete A →
      AdmitsAdjoints 1 ((delooping A).obj (1 : ℕ)) → AdmitsAdjoints 1 (A.obj (1 : ℕ)) →
        IsFullyDualizableCategory A := fun h =>
  FurtherTheory.FdPartExamples.not_admitsAdjoints_cells Nat.two_pos (Nat.le_succ 2)
    ((h _ (FurtherTheory.FdPartExamples.isSymmetricMonoidalComplete_cells Nat.two_pos _)
      (FurtherTheory.FdPartExamples.admitsAdjoints_delooping_cells Nat.two_pos _)
      (FurtherTheory.FdPartExamples.admitsAdjoints_one_cells Nat.one_lt_two _)).2.2 2 Nat.two_pos
        (Nat.lt_succ_self 2))

/-! ### Only identity morphisms -/

/-- A commutative monoid with the order in which only equal elements are related: the
symmetric monoidal category whose objects are the elements of the monoid, with only identity
morphisms. -/
def DiscreteOrder (M : Type u) : Type u := M

instance DiscreteOrder.instCommMonoid (M : Type u) [CommMonoid M] :
    CommMonoid (DiscreteOrder M) :=
  inferInstanceAs (CommMonoid M)

instance DiscreteOrder.instPartialOrder (M : Type u) : PartialOrder (DiscreteOrder M) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm _ _ h _ := h

instance DiscreteOrder.instMulLeftMono (M : Type u) [CommMonoid M] :
    MulLeftMono (DiscreteOrder M) :=
  ⟨fun c _ _ h => congrArg (c * ·) h⟩

section Discrete

variable (M : Type u) [CommMonoid M]

/-- A commutative monoid with only identity morphisms, regarded with identity 2-morphisms
only, is a symmetric monoidal `(∞, 2)`-category. -/
theorem isSymmetricMonoidalComplete_orderedGamma_discreteOrder_extension :
    IsSymmetricMonoidalComplete (orderedGamma (DiscreteOrder M) ⋙ extensionFunctor 1) :=
  ((isSymmetricMonoidalComplete_orderedGamma_iff _).2
    fun _ _ => le_antisymm).comp_extensionFunctor

/-- A commutative monoid with only identity morphisms, regarded with identity 2-morphisms
only, admits adjoints for 1-morphisms: every 1-morphism is an identity, which is adjoint to
itself. -/
theorem admitsAdjoints_one_orderedGamma_discreteOrder_extension :
    AdmitsAdjoints 1 ((orderedGamma (DiscreteOrder M) ⋙ extensionFunctor 1).obj (1 : ℕ)) :=
  admitsAdjoints_extension_orderSpace_of_eq (P := MonoidChain (DiscreteOrder M) 1)
    fun _ _ h => Subtype.ext (funext fun i => funext fun j => h i j)

/-- A commutative monoid with only identity morphisms, regarded with identity 2-morphisms
only, is fully dualizable exactly when it is a group: the duals of the objects are their
inverses, and the identity 1-morphisms are adjoint to themselves. -/
theorem isFullyDualizableCategory_orderedGamma_discreteOrder_extension_iff :
    IsFullyDualizableCategory (orderedGamma (DiscreteOrder M) ⋙ extensionFunctor 1) ↔
      ∀ x : M, ∃ y, x * y = 1 := by
  rw [isFullyDualizableCategory_two_iff, ← isKDualizable_one_iff,
    isKDualizable_one_extension_iff (n := 0), isKDualizable_one_orderedGamma_iff]
  exact ⟨fun h x => (h.2.1 x).imp fun _ hy => hy.1.symm,
    fun h => ⟨isSymmetricMonoidalComplete_orderedGamma_discreteOrder_extension M,
      fun x => (h x).imp fun _ hy => ⟨hy.symm, hy⟩,
      admitsAdjoints_one_orderedGamma_discreteOrder_extension M⟩⟩

end Discrete

/-- The group of integers with only identity 1-morphisms and 2-morphisms is a fully dualizable
symmetric monoidal `(∞, 2)`-category. -/
theorem isFullyDualizableCategory_orderedGamma_discreteOrder_int_extension :
    IsFullyDualizableCategory
      (orderedGamma (DiscreteOrder (Multiplicative ℤ)) ⋙ extensionFunctor 1) :=
  (isFullyDualizableCategory_orderedGamma_discreteOrder_extension_iff _).2 fun x =>
    ⟨x⁻¹, mul_inv_cancel x⟩

/-- The natural numbers under addition with only identity morphisms. -/
abbrev DiscreteNat : Type := DiscreteOrder (Multiplicative ℕ)

/-- The natural numbers with only identity morphisms, regarded with identity 2-morphisms only,
admit adjoints for 1-morphisms: every 1-morphism is an identity, which is adjoint to itself. -/
theorem admitsAdjoints_one_orderedGamma_discreteNat_extension :
    AdmitsAdjoints 1 ((orderedGamma DiscreteNat ⋙ extensionFunctor 1).obj (1 : ℕ)) :=
  admitsAdjoints_one_orderedGamma_discreteOrder_extension _

/-- The natural numbers with only identity morphisms, regarded with identity 2-morphisms only,
are not 1-dualizable: the element `1` has no dual, as no sum `1 + y` is `0`. -/
theorem not_isKDualizable_one_orderedGamma_discreteNat_extension :
    ¬ IsKDualizable 1 (orderedGamma DiscreteNat ⋙ extensionFunctor 1) := fun h => by
  have h1 : IsKDualizable 1 (orderedGamma DiscreteNat) :=
    (isKDualizable_one_extension_iff (n := 0) _).1 h
  obtain ⟨y, hy, -⟩ := (isKDualizable_one_orderedGamma_iff _).1 h1 (Multiplicative.ofAdd 1)
  have h2 : (1 : ℕ) + Multiplicative.toAdd y = 0 := congrArg Multiplicative.toAdd hy.symm
  omega

/-- The natural numbers with only identity 1-morphisms and 2-morphisms are a symmetric monoidal
`(∞, 2)`-category that is not fully dualizable: the element `1` has no dual, as no sum `1 + y`
is `0`. -/
theorem isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_discreteNat_extension :
    IsSymmetricMonoidalComplete (orderedGamma DiscreteNat ⋙ extensionFunctor 1) ∧
      ¬ IsFullyDualizableCategory (orderedGamma DiscreteNat ⋙ extensionFunctor 1) :=
  ⟨isSymmetricMonoidalComplete_orderedGamma_discreteOrder_extension _, fun h => by
    obtain ⟨y, hy⟩ :=
      (isFullyDualizableCategory_orderedGamma_discreteOrder_extension_iff _).1 h
        (Multiplicative.ofAdd 1)
    have h2 : (1 : ℕ) + Multiplicative.toAdd y = 0 := congrArg Multiplicative.toAdd hy
    omega⟩

/-- Adjoints for the morphisms of the underlying space are not enough: with two indices, a
symmetric monoidal `(∞, 2)`-category whose underlying 2-uple simplicial space has adjoints
need not be fully dualizable, the duals of the objects being asked as well. -/
theorem not_forall_isFullyDualizableCategory_of_hasAdjoints :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, IsSymmetricMonoidalComplete A →
      HasAdjoints (A.obj (1 : ℕ)) → IsFullyDualizableCategory A := fun h =>
  isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_discreteNat_extension.2
    (h _ isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_discreteNat_extension.1
      fun j hj hj2 => by
        obtain rfl : j = 1 := by omega
        exact admitsAdjoints_one_orderedGamma_discreteNat_extension)

/-! ### Fully dualizable objects -/

section Objects

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- An object that is equivalent to the image of an object of a fully dualizable symmetric
monoidal `(∞, n)`-category `D` under a monomorphism of `Γ`-objects from `D` is a fully
dualizable object: it lies in a fully dualizable subcategory. -/
theorem isKDualizableObject_of_isFullyDualizableCategory_of_isEquivalentObj (hn : 0 < n)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hD : IsFullyDualizableCategory D) (F : D ⟶ A)
    [Mono F] (d : (D.obj (1 : ℕ)).Obj) {x : (A.obj (1 : ℕ)).Obj}
    (h : IsEquivalentObj (A.obj (1 : ℕ))
      (((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) x) :
    IsKDualizableObject n A x :=
  ⟨D, F, d, inferInstance, hD.1.1, ((isFullyDualizableCategory_iff_isKDualizable D hn).1 hD).2,
    h⟩

/-- Every object of a fully dualizable symmetric monoidal `(∞, n)`-category is a fully
dualizable object: the category is a fully dualizable subcategory of itself. -/
theorem isKDualizableObject_of_isFullyDualizableCategory (hn : 0 < n)
    (h : IsFullyDualizableCategory A) (x : (A.obj (1 : ℕ)).Obj) : IsKDualizableObject n A x :=
  isKDualizableObject_of_isFullyDualizableCategory_of_isEquivalentObj hn h (𝟙 A) x
    (IsEquivalentObj.refl _ _)

end Objects

/-- All the vector spaces over a field are not a fully dualizable category, while their fully
dualizable objects are the finite-dimensional vector spaces: the objects of the fully
dualizable category of finite-dimensional vector spaces. -/
theorem not_isFullyDualizableCategory_vectGamma_and_isKDualizableObject_iff (K : Type u)
    [Field K] :
    ¬ IsFullyDualizableCategory (vectGamma K) ∧ ∀ V : ModuleCat.{u} K,
      IsKDualizableObject 1 (vectGamma K) (vectGamma.object K V) ↔ Module.Finite K V :=
  ⟨(isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_vectGamma K).2,
    isKDualizableObject_one_vectGamma_object_iff K⟩

/-! ### Not every functor -/

/-- The constant functor from `Γ` on a set with two elements, a discrete space with no index,
is not fully dualizable although nothing is asked of duals and adjoints there: its value at
`⟨0⟩` is not a point, so it is not a symmetric monoidal `(∞, 0)`-category. -/
theorem not_isFullyDualizableCategory_const_discrete_bool :
    ¬ IsFullyDualizableCategory (n := 0) ((Functor.const SegalGamma).obj
      ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).obj
        ((SimplicialObject.const Type).obj Bool))) := fun h => by
  obtain ⟨hU⟩ := (isSymmetricMonoidalComplete_const_discrete_iff 0 Bool).1 h.1
  exact Bool.false_ne_true (hU.uniq false |>.trans (hU.uniq true).symm)

/-- With no index the condition is still not empty: not every functor from `Γ` to spaces is
fully dualizable. -/
theorem not_forall_isFullyDualizableCategory_zero :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0, IsFullyDualizableCategory A := fun h =>
  not_isFullyDualizableCategory_const_discrete_bool (h _)

end HigherCat
