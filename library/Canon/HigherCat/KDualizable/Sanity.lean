import Canon.HigherCat.KDualizable
import Canon.HigherCat.Duals.Sanity

/-!
# Tests of dualizability up to a given degree

For a functor `A` from Segal's category to n-uple simplicial spaces, `n`-dualizability is
having duals, the conditions grow with the degree, and `k`-dualizability says that the
bar construction of `A` admits adjoints for the morphisms of the degrees `1, …, k`: its 1-morphisms
are the objects of `A`, and its `(j + 1)`-morphisms are the `j`-morphisms of `A`.  For `k = n` the
bar construction has adjoints.

The test objects are the preordered commutative monoids, symmetric monoidal categories with at
most one morphism between two objects. The integers under addition are 1-dualizable and the
natural numbers are not. Regarded as a symmetric monoidal 2-category with only identity
2-morphisms, the integers are still 1-dualizable but not 2-dualizable: the morphism `0 ≤ 1`
has no adjoint. With only identity morphisms between the integers, the same construction is
2-dualizable. The delooping of the ordered integers is 2-dualizable and not 3-dualizable.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

open NUpleSimplicialSpace (extensionFunctor)

/-! ### The degrees -/

section Degrees

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- With `n` indices, being `n`-dualizable is having duals: duals for objects and adjoints for
the morphisms of every degree below `n`. -/
theorem isKDualizable_iff_hasDuals : IsKDualizable n A ↔ HasDuals A :=
  Iff.rfl

/-- The conditions grow with the degree: an `l`-dualizable functor is `k`-dualizable for every
`k ≤ l`. -/
theorem IsKDualizable.of_le {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {k l : ℕ}
    (h : IsKDualizable l A) (hkl : k ≤ l) : IsKDualizable k A :=
  ⟨h.1, fun j hj hjk => h.2 j hj (lt_of_lt_of_le hjk hkl)⟩

/-- Being 1-dualizable means that every object has a dual: the bar construction admits adjoints for
1-morphisms, and nothing is asked of the morphisms. -/
theorem isKDualizable_one_iff : IsKDualizable 1 A ↔ AdmitsAdjoints 1 (deloopingSpace A) :=
  ⟨fun h => h.1, fun h => ⟨h, fun j hj hj1 => absurd hj1 (by omega)⟩⟩

/-- The degree `0` is read as the degree `1`: duals for objects are asked in every degree. -/
theorem isKDualizable_zero_iff : IsKDualizable 0 A ↔ IsKDualizable 1 A :=
  ⟨fun h => ⟨h.1, fun j hj hj1 => absurd hj1 (by omega)⟩, fun h => h.of_le (Nat.zero_le 1)⟩

/-- For `0 < k`, passing from `k` to `k + 1` adds exactly the adjoints for the `k`-morphisms of
`A⟨1⟩`. -/
theorem isKDualizable_succ_iff (k : ℕ) (hk : 0 < k) :
    IsKDualizable (k + 1) A ↔ IsKDualizable k A ∧ AdmitsAdjoints k (A.obj (1 : ℕ)) := by
  constructor
  · intro h
    exact ⟨h.of_le (Nat.le_succ k), h.2 k hk (Nat.lt_succ_self k)⟩
  · rintro ⟨h, hk'⟩
    refine ⟨h.1, fun j hj hjk => ?_⟩
    obtain rfl | hlt := Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hjk)
    · exact hk'
    · exact h.2 j hj hlt

/-- Being 2-dualizable means that every object has a dual and every 1-morphism of `A⟨1⟩` has a
left and a right adjoint. -/
theorem isKDualizable_two_iff :
    IsKDualizable 2 A ↔ AdmitsAdjoints 1 (deloopingSpace A) ∧ AdmitsAdjoints 1 (A.obj (1 : ℕ)) :=
  (isKDualizable_succ_iff A 1 Nat.one_pos).trans (and_congr_left fun _ => isKDualizable_one_iff A)

/-- For `0 < k`, being `k`-dualizable means that the bar construction admits adjoints for the
morphisms of the degrees `1, …, k`: the objects of `A` are the 1-morphisms of the bar construction
and the `j`-morphisms of `A` are its `(j + 1)`-morphisms. -/
theorem isKDualizable_iff_forall_admitsAdjoints_deloopingSpace (k : ℕ) (hk : 0 < k) :
    IsKDualizable k A ↔ ∀ j : ℕ, 0 < j → j ≤ k → AdmitsAdjoints j (deloopingSpace A) := by
  constructor
  · rintro ⟨h1, h2⟩ j hj0 hjk
    obtain rfl | hj1 := Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj0)
    · exact h1
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact (admitsAdjoints_succ_deloopingSpace_iff A i (by omega)).2 (h2 i (by omega) (by omega))
  · intro h
    exact ⟨h 1 Nat.one_pos hk, fun j hj0 hjk =>
      (admitsAdjoints_succ_deloopingSpace_iff A j hj0).1 (h (j + 1) (Nat.succ_pos j) hjk)⟩

/-- **With `n > 0` indices, being `n`-dualizable means that the bar construction has adjoints.** -/
theorem isKDualizable_iff_hasAdjoints_deloopingSpace (hn : 0 < n) :
    IsKDualizable n A ↔ HasAdjoints (deloopingSpace A) := by
  rw [isKDualizable_iff_forall_admitsAdjoints_deloopingSpace A n hn]
  exact forall₂_congr fun j _ => by rw [Nat.lt_succ_iff]

/-- A functor that has duals is `k`-dualizable for every `k` up to the number of its
indices. -/
theorem HasDuals.isKDualizable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (h : HasDuals A)
    {k : ℕ} (hk : k ≤ n) : IsKDualizable k A :=
  ((isKDualizable_iff_hasDuals A).2 h).of_le hk

end Degrees

/-! ### Preordered commutative monoids -/

section Ordered

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The functor of a preordered commutative monoid is 1-dualizable exactly when every element
`x` has a dual: an element `y` with `1 ≤ x * y` and `x * y ≤ 1`. -/
theorem isKDualizable_one_orderedGamma_iff :
    IsKDualizable 1 (orderedGamma M) ↔ ∀ x : M, ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 :=
  (isKDualizable_one_iff _).trans (admitsAdjoints_deloopingSpace_orderedGamma_iff M)

/-- The ordered group of integers under addition is 1-dualizable: the dual of `x` is `-x`. -/
theorem isKDualizable_one_orderedGamma_int :
    IsKDualizable 1 (orderedGamma (Multiplicative ℤ)) :=
  (isKDualizable_one_orderedGamma_iff _).2 fun x =>
    ⟨x⁻¹, (mul_inv_cancel x).symm.le, (mul_inv_cancel x).le⟩

/-- The ordered monoid of natural numbers under addition is not 1-dualizable: the element `1`
has no dual. -/
theorem not_isKDualizable_one_orderedGamma_nat :
    ¬ IsKDualizable 1 (orderedGamma (Multiplicative ℕ)) := fun h =>
  not_admitsAdjoints_deloopingSpace_orderedGamma_nat h.1

/-- The ordered monoid of natural numbers is `k`-dualizable for no `k`. -/
theorem not_isKDualizable_orderedGamma_nat (k : ℕ) :
    ¬ IsKDualizable k (orderedGamma (Multiplicative ℕ)) := fun h =>
  not_admitsAdjoints_deloopingSpace_orderedGamma_nat h.1

/-- The integers under addition are a symmetric monoidal 1-fold Segal space that is
1-dualizable: on symmetric monoidal objects the notion is the one of the source. -/
theorem isSymmetricMonoidal_and_isKDualizable_one_orderedGamma_int :
    IsSymmetricMonoidal (orderedGamma (Multiplicative ℤ)) ∧
      IsKDualizable 1 (orderedGamma (Multiplicative ℤ)) :=
  ⟨isSymmetricMonoidal_orderedGamma _, isKDualizable_one_orderedGamma_int⟩

/-- The natural numbers under addition are a symmetric monoidal 1-fold Segal space that is
not 1-dualizable. -/
theorem isSymmetricMonoidal_and_not_isKDualizable_one_orderedGamma_nat :
    IsSymmetricMonoidal (orderedGamma (Multiplicative ℕ)) ∧
      ¬ IsKDualizable 1 (orderedGamma (Multiplicative ℕ)) :=
  ⟨isSymmetricMonoidal_orderedGamma _, not_isKDualizable_one_orderedGamma_nat⟩

end Ordered

/-! ### One dimension up: 1-dualizable and not 2-dualizable -/

section Extension

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))

/-- Regarding a symmetric monoidal higher category as one with only identity morphisms in a new
top dimension does not change the bisimplicial space of 1-morphisms and 2-morphisms of its
delooping. -/
noncomputable def cellsOneDeloopingExtensionIso :
    (deloopingSpace (A ⋙ extensionFunctor (n + 1))).cells 1 ≅ (deloopingSpace A).cells 1 :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
    intro b b' g
    rfl)) (by
    intro a a' f
    rfl)

/-- Adding a top dimension with only identity morphisms does not change 1-dualizability: the
objects and their duals are the same. -/
theorem isKDualizable_one_extension_iff :
    IsKDualizable 1 (A ⋙ extensionFunctor (n + 1)) ↔ IsKDualizable 1 A := by
  rw [isKDualizable_one_iff, isKDualizable_one_iff]
  exact (admitsAdjoints_iff_of_iso (cellsOneDeloopingExtensionIso A)).trans
    (admitsAdjoints_iff_of_iso (Iso.refl _)).symm

/-- The ordered group of integers, regarded as a symmetric monoidal 2-category with only
identity 2-morphisms, is 1-dualizable. -/
theorem isKDualizable_one_orderedGamma_int_extension :
    IsKDualizable 1 (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) :=
  (isKDualizable_one_extension_iff (n := 0) _).2 isKDualizable_one_orderedGamma_int

/-- The ordered group of integers, regarded as a symmetric monoidal 2-category with only
identity 2-morphisms, is not 2-dualizable: its 1-morphism `0 ≤ 1` has no adjoint. Here every
object has a dual whose evaluation and coevaluation are identities, which have adjoints: the
condition is on all 1-morphisms and not only on those of the dualities. -/
theorem not_isKDualizable_two_orderedGamma_int_extension :
    ¬ IsKDualizable 2 (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) := fun h =>
  not_hasDuals_orderedGamma_int_extension ((isKDualizable_iff_hasDuals _).1 h)

/-- The degrees differ: a 1-dualizable functor need not be 2-dualizable. -/
theorem not_forall_isKDualizable_two_of_isKDualizable_one :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, IsKDualizable 1 A → IsKDualizable 2 A :=
  fun h => not_isKDualizable_two_orderedGamma_int_extension
    (h _ isKDualizable_one_orderedGamma_int_extension)

/-- The ordered group of integers, regarded as a symmetric monoidal 2-category with only
identity 2-morphisms, is `k`-dualizable for `k = 1` and for no `k ≥ 2`: for every such `k` the
condition contains the one on the 1-morphisms. -/
theorem isKDualizable_one_and_forall_not_orderedGamma_int_extension :
    IsKDualizable 1 (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ∧
      ∀ k : ℕ, 2 ≤ k →
        ¬ IsKDualizable k (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) :=
  ⟨isKDualizable_one_orderedGamma_int_extension, fun _ hk h =>
    not_isKDualizable_two_orderedGamma_int_extension (h.of_le hk)⟩

/-- Being 1-dualizable asks nothing of the 1-morphisms: there is a 1-dualizable functor whose
underlying 2-uple simplicial space does not admit adjoints for 1-morphisms. -/
theorem not_forall_admitsAdjoints_one_of_isKDualizable_one :
    ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2,
      IsKDualizable 1 A → AdmitsAdjoints 1 (A.obj (1 : ℕ)) :=
  fun h => not_isKDualizable_two_orderedGamma_int_extension
    ((isKDualizable_two_iff _).2
      ⟨isKDualizable_one_orderedGamma_int_extension.1,
        h _ isKDualizable_one_orderedGamma_int_extension⟩)

end Extension

/-! ### A 2-dualizable example -/

section TwoDualizable

/-- Regarded with identity 2-morphisms only, the nerve of a preorder in which only equal
elements are related admits adjoints for 1-morphisms: every 1-morphism is an identity, which
is adjoint to itself. -/
theorem admitsAdjoints_extension_orderSpace_of_eq {P : Type u} [Preorder P]
    (hP : ∀ p q : P, p ≤ q → p = q) :
    AdmitsAdjoints 1 (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)).extension :=
  admitsAdjoints_extension_orderSpace_iff.2 fun p q h => (hP p q h).ge

/-- The integers under addition with the order in which only equal elements are related: the
symmetric monoidal category whose objects are the integers, with only identity morphisms. -/
def DiscreteInt : Type := Multiplicative ℤ

local instance DiscreteInt.instCommGroup : CommGroup DiscreteInt :=
  inferInstanceAs (CommGroup (Multiplicative ℤ))

local instance DiscreteInt.instPartialOrder : PartialOrder DiscreteInt where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm _ _ h _ := h

local instance DiscreteInt.instMulLeftMono : MulLeftMono DiscreteInt :=
  ⟨fun c _ _ h => congrArg (c * ·) h⟩

/-- The integers with only identity morphisms, regarded as a symmetric monoidal 2-category with
only identity 2-morphisms, are 2-dualizable: the dual of `x` is `-x`, and every 1-morphism is
an identity. -/
theorem isKDualizable_two_orderedGamma_discreteInt_extension :
    IsKDualizable 2 (orderedGamma DiscreteInt ⋙ extensionFunctor 1) := by
  rw [isKDualizable_two_iff]
  refine ⟨((isKDualizable_one_extension_iff (n := 0) _).2
    ((isKDualizable_one_orderedGamma_iff _).2 fun x =>
      ⟨x⁻¹, (mul_inv_cancel x).symm.le, (mul_inv_cancel x).le⟩)).1, ?_⟩
  exact admitsAdjoints_extension_orderSpace_of_eq (P := MonoidChain DiscreteInt 1)
    fun c c' h => Subtype.ext (funext fun i => funext fun j => h i j)

end TwoDualizable

/-! ### 2-dualizable and not 3-dualizable -/

section ThreeDualizable

/-- The delooping of a preordered commutative monoid has a single object, the unit, which is its
own dual. -/
theorem admitsAdjoints_deloopingSpace_delooping_orderedGamma (M : Type u) [CommMonoid M]
    [Preorder M] [MulLeftMono M] :
    AdmitsAdjoints 1 (deloopingSpace (delooping (orderedGamma M))) := by
  have h : Subsingleton (Fin 1 →o MonoidChain M 0) := ⟨fun c d => OrderHom.ext _ _ (funext fun a =>
    Subtype.ext (funext fun i => funext fun j =>
      ((c a).2.1 i j (Subsingleton.elim (α := Fin 1) _ _).le).trans
        ((d a).2.1 i j (Subsingleton.elim (α := Fin 1) _ _).le).symm))⟩
  let x : Fin 1 →o MonoidChain M 0 := ⟨fun _ => .ofList [] 0, fun _ _ _ => le_rfl⟩
  exact fun f => ⟨⟨f, isAdjointPair_of_subsingleton _ h x _ _⟩,
    ⟨f, isAdjointPair_of_subsingleton _ h x _ _⟩⟩

/-- The delooping of the ordered group of integers, a symmetric monoidal 2-category with one
object, the integers as 1-morphisms and their order as 2-morphisms, is 2-dualizable and not
3-dualizable: the 1-morphism `x` has the adjoint `-x`, and the 2-morphism `0 ≤ 1` has none. -/
theorem isKDualizable_two_and_not_three_delooping_int :
    IsKDualizable 2 (delooping (orderedGamma (Multiplicative ℤ))) ∧
      ¬ IsKDualizable 3 (delooping (orderedGamma (Multiplicative ℤ))) := by
  have e := deloopingOrderedGammaObjOneIso (Multiplicative ℤ)
  exact ⟨(isKDualizable_two_iff _).2
      ⟨admitsAdjoints_deloopingSpace_delooping_orderedGamma _,
        (admitsAdjoints_iff_of_nupleIso e).2 admitsAdjoints_int⟩,
    fun h => not_admitsAdjoints_two_int
      ((admitsAdjoints_iff_of_nupleIso e).1 (h.2 2 two_pos (by decide)))⟩

end ThreeDualizable

end HigherCat
