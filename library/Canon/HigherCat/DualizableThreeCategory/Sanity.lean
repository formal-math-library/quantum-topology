import Canon.HigherCat.DualizableThreeCategory
import Canon.HigherCat.Extension.Sanity
import Canon.HigherCat.FullyDualizableCategory.Sanity
import Canon.HigherCat.HasAdjointsFor.Sanity

/-!
# Tests of 2-dualizable and 3-dualizable symmetric monoidal 3-categories

* The degrees: the delooping taken at `⟨1⟩` is the bar construction, so with three indices
  2-dualizable and 3-dualizable are the degrees `2` and `3` of dualizability, 3-dualizable is
  having duals and is fully dualizable, and each is having adjoints for the morphisms of the
  degrees below it. In terms of the bar construction they are adjoints for its morphisms of
  the degrees `1, 2` and `1, 2, 3`.
* A symmetric monoidal 2-category regarded as a 3-category with only identity 3-morphisms is
  2-dualizable exactly when it has duals.
* A preordered commutative monoid `M` delooped twice: one object, one 1-morphism, the elements
  of `M` as 2-morphisms and the inequalities as 3-morphisms. It is always 2-dualizable, and
  3-dualizable exactly when every element has a dual: the integers are, the natural numbers
  are not.
* `M` delooped once and regarded with identity 3-morphisms: one object, the elements of `M` as
  1-morphisms and the inequalities as 2-morphisms. It is 2-dualizable exactly when every
  element has a dual. The integers are 2-dualizable and not 3-dualizable, as `0 ≤ 1` is not
  invertible.
* Each clause is needed. The integers with their order and only identity 2-morphisms have duals
  for objects and are not 2-dualizable. A commutative monoid with only identity morphisms,
  placed in the degree of the objects, of the 1-morphisms or of the 2-morphisms, is
  2-dualizable or 3-dualizable exactly when the condition on that degree holds, that is, when
  it is a group where that condition is asked.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

open NUpleSimplicialSpace (extensionFunctor)

/-! ### The degrees -/

section Degrees

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3)

/-- The delooping of `A` taken at `⟨1⟩` is the bar construction of `A`, as smashing with `⟨1⟩`
is the identity: 2-dualizable means that the bar construction admits adjoints for 1-morphisms,
which are the objects of `A`, and that `A⟨1⟩` admits adjoints for 1-morphisms. -/
theorem isTwoDualizableCategory_iff_admitsAdjoints :
    IsTwoDualizableCategory A ↔
      AdmitsAdjoints 1 (deloopingSpace A) ∧ AdmitsAdjoints 1 (A.obj (1 : ℕ)) :=
  and_congr_left fun _ => admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso A)

/-- With three indices, 2-dualizable is the degree `2` of dualizability. -/
theorem isTwoDualizableCategory_iff_isKDualizable :
    IsTwoDualizableCategory A ↔ IsKDualizable 2 A :=
  (isTwoDualizableCategory_iff_admitsAdjoints A).trans (isKDualizable_two_iff A).symm

/-- With three indices, 3-dualizable is the degree `3` of dualizability. -/
theorem isThreeDualizableCategory_iff_isKDualizable :
    IsThreeDualizableCategory A ↔ IsKDualizable 3 A :=
  ((isKDualizable_succ_iff A 2 Nat.two_pos).trans
    (and_congr_left fun _ => (isTwoDualizableCategory_iff_isKDualizable A).symm)).symm

/-- A 3-dualizable functor has duals, and conversely: duals for objects and adjoints for the
1-morphisms and the 2-morphisms. -/
theorem isThreeDualizableCategory_iff_hasDuals : IsThreeDualizableCategory A ↔ HasDuals A :=
  (isThreeDualizableCategory_iff_isKDualizable A).trans (isKDualizable_iff_hasDuals A)

/-- With three indices, a symmetric monoidal `(∞, 3)`-category is fully dualizable exactly
when it is 3-dualizable. -/
theorem isFullyDualizableCategory_iff_isThreeDualizableCategory :
    IsFullyDualizableCategory A ↔ IsSymmetricMonoidalComplete A ∧ IsThreeDualizableCategory A :=
  (isFullyDualizableCategory_iff_hasDuals A (by decide)).trans
    (and_congr_right fun _ => (isThreeDualizableCategory_iff_hasDuals A).symm)

/-- For a symmetric monoidal `(∞, 3)`-category, 2-dualizable is having adjoints for
0-morphisms and for 1-morphisms. -/
theorem isTwoDualizableCategory_iff_hasAdjointsFor (hA : IsSymmetricMonoidalComplete A) :
    IsTwoDualizableCategory A ↔ HasAdjointsFor 0 A ∧ HasAdjointsFor 1 A :=
  (isTwoDualizableCategory_iff_admitsAdjoints A).trans
    (and_congr ((hasAdjointsFor_zero_iff A).trans (and_iff_right hA)).symm
      ((hasAdjointsFor_iff_of_pos A Nat.one_pos).trans (and_iff_right hA)).symm)

/-- For a symmetric monoidal `(∞, 3)`-category, 3-dualizable is having adjoints for
0-morphisms, for 1-morphisms and for 2-morphisms. -/
theorem isThreeDualizableCategory_iff_hasAdjointsFor (hA : IsSymmetricMonoidalComplete A) :
    IsThreeDualizableCategory A ↔
      HasAdjointsFor 0 A ∧ HasAdjointsFor 1 A ∧ HasAdjointsFor 2 A :=
  (and_congr (isTwoDualizableCategory_iff_hasAdjointsFor A hA)
    ((hasAdjointsFor_iff_of_pos A Nat.two_pos).trans (and_iff_right hA)).symm).trans and_assoc

/-- 2-dualizable means that the bar construction admits adjoints for 1-morphisms and for
2-morphisms: its 1-morphisms are the objects of `A` and its 2-morphisms are the 1-morphisms
of `A`. -/
theorem isTwoDualizableCategory_iff_admitsAdjoints_deloopingSpace :
    IsTwoDualizableCategory A ↔
      AdmitsAdjoints 1 (deloopingSpace A) ∧ AdmitsAdjoints 2 (deloopingSpace A) :=
  (isTwoDualizableCategory_iff_admitsAdjoints A).trans
    (and_congr_right fun _ => (admitsAdjoints_succ_deloopingSpace_iff A 1 Nat.one_pos).symm)

/-- 3-dualizable means that the bar construction, which has four indices, has adjoints. -/
theorem isThreeDualizableCategory_iff_hasAdjoints_deloopingSpace :
    IsThreeDualizableCategory A ↔ HasAdjoints (deloopingSpace A) :=
  (isThreeDualizableCategory_iff_hasDuals A).trans
    (hasDuals_iff_hasAdjoints_deloopingSpace A (by decide))

/-- A 3-dualizable functor is 2-dualizable. -/
theorem IsThreeDualizableCategory.isTwoDualizableCategory
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} (h : IsThreeDualizableCategory A) :
    IsTwoDualizableCategory A :=
  ((isThreeDualizableCategory_iff_isKDualizable A).1 h).of_le (Nat.le_succ 2) |>
    (isTwoDualizableCategory_iff_isKDualizable A).2

/-- A 2-dualizable functor is 1-dualizable: its objects have duals. -/
theorem IsTwoDualizableCategory.isKDualizable_one
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} (h : IsTwoDualizableCategory A) :
    IsKDualizable 1 A :=
  ((isTwoDualizableCategory_iff_isKDualizable A).1 h).of_le (by decide)

end Degrees

/-! ### A 2-category regarded as a 3-category -/

section Extension

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2)

/-- A functor to 2-uple simplicial spaces, regarded with only identity 3-morphisms, is
2-dualizable exactly when it has duals: nothing is asked of the 2-morphisms. -/
theorem isTwoDualizableCategory_extension_iff :
    IsTwoDualizableCategory (A ⋙ extensionFunctor 2) ↔ HasDuals A :=
  (isTwoDualizableCategory_iff_admitsAdjoints _).trans
    ((isKDualizable_two_iff A).symm.trans (isKDualizable_iff_hasDuals A) :)

/-- A functor to 2-uple simplicial spaces, regarded with only identity 3-morphisms, is
3-dualizable exactly when it has duals and moreover its 2-morphisms have adjoints, with paths
as units and counits. -/
theorem isThreeDualizableCategory_extension_iff :
    IsThreeDualizableCategory (A ⋙ extensionFunctor 2) ↔
      HasDuals A ∧ AdmitsAdjoints 2 (A.obj (1 : ℕ)) :=
  (isThreeDualizableCategory_iff_hasDuals _).trans (hasDuals_extension_iff A)

end Extension

/-- Regarding a symmetric monoidal fold Segal space with at least one index in one dimension
more, with only identity morphisms in the new dimension, gives a symmetric monoidal fold Segal
space. -/
theorem isSymmetricMonoidal_comp_extensionFunctor_succ {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A) :
    IsSymmetricMonoidal (A ⋙ extensionFunctor (n + 1)) :=
  ⟨fun m => isNFoldSegal_extensionFunctor_obj
      (fun k => (hA.1 m).1.kanComplex_obj (Fin.last _) k) (hA.1 m),
    fun m k => hA.2 m ((initFunctor (n + 1)).op.obj k)⟩

/-! ### Preordered commutative monoids delooped twice -/

section Twofold

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

omit [MulLeftMono M] in
/-- There is one chain of length `0` in a monoid, so the nerve of these chains has one
vertex. -/
theorem subsingleton_orderNerve_monoidChain_zero :
    Subsingleton ((orderNerve (MonoidChain M 0)).obj (op ⦋0⦌)) :=
  ⟨fun a b => OrderHom.ext _ _ (funext fun i => Subtype.ext (funext fun j => funext fun l =>
    (((show Fin 1 →o MonoidChain M 0 from a) i).2.1 j l
      (Fin.le_def.2 ((Nat.lt_one_iff.1 l.isLt).le.trans (Nat.zero_le _)))).trans
    (((show Fin 1 →o MonoidChain M 0 from b) i).2.1 j l
      (Fin.le_def.2 ((Nat.lt_one_iff.1 l.isLt).le.trans (Nat.zero_le _)))).symm))⟩

/-- The twofold delooping of a preordered commutative monoid has a single object, which is its
own dual. -/
theorem admitsAdjoints_one_deloopingSpace_iteratedDelooping_two_orderedGamma :
    AdmitsAdjoints 1 (deloopingSpace (iteratedDelooping 2 (orderedGamma M))) := fun f =>
  ⟨⟨f, isAdjointPair_of_subsingleton _ (subsingleton_orderNerve_monoidChain_zero M)
      (orderNerve.vertex (MonoidChain.ofList [] 0)) _ _⟩,
    ⟨f, isAdjointPair_of_subsingleton _ (subsingleton_orderNerve_monoidChain_zero M)
      (orderNerve.vertex (MonoidChain.ofList [] 0)) _ _⟩⟩

/-- The twofold delooping of a preordered commutative monoid has a single 1-morphism, the
identity of its object, which is its own adjoint. -/
theorem admitsAdjoints_one_iteratedDelooping_two_orderedGamma :
    AdmitsAdjoints 1 ((iteratedDelooping 2 (orderedGamma M)).obj (1 : ℕ)) := fun f =>
  ⟨⟨f, isAdjointPair_of_subsingleton _ (subsingleton_orderNerve_monoidChain_zero M)
      (orderNerve.vertex (MonoidChain.ofList [] 0)) _ _⟩,
    ⟨f, isAdjointPair_of_subsingleton _ (subsingleton_orderNerve_monoidChain_zero M)
      (orderNerve.vertex (MonoidChain.ofList [] 0)) _ _⟩⟩

/-- The 2-morphisms of the twofold delooping of a preordered commutative monoid `M` are the
elements of `M`, composed by multiplication, and its 3-morphisms are the inequalities: the
2-morphisms have adjoints exactly when every element `x` has a dual, an element `y` with
`1 ≤ x * y` and `x * y ≤ 1`. -/
theorem admitsAdjoints_two_iteratedDelooping_two_orderedGamma_iff :
    AdmitsAdjoints 2 ((iteratedDelooping 2 (orderedGamma M)).obj (1 : ℕ)) ↔
      ∀ x : M, ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 := by
  have h1 : AdmitsAdjoints 2 ((iteratedDelooping 2 (orderedGamma M)).obj (1 : ℕ)) ↔
      AdmitsAdjoints 2 (deloopingSpace (delooping (orderedGamma M))) :=
    admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso (delooping (orderedGamma M)))
  rw [h1, admitsAdjoints_succ_deloopingSpace_iff _ 1 Nat.one_pos,
    admitsAdjoints_iff_of_nupleIso (deloopingOrderedGammaObjOneIso M),
    admitsAdjoints_monoidNerve_iff]
  constructor
  · intro h x
    obtain ⟨y, h1, h2⟩ := (h x).2
    exact ⟨y, h1, (mul_comm x y).le.trans h2⟩
  · intro h x
    obtain ⟨y, h1, h2⟩ := h x
    exact ⟨⟨y, h1.trans (mul_comm x y).le, h2⟩, ⟨y, h1, (mul_comm y x).le.trans h2⟩⟩

/-- The twofold delooping of a preordered commutative monoid is 2-dualizable: it has a single
object and a single 1-morphism. -/
theorem isTwoDualizableCategory_iteratedDelooping_two_orderedGamma :
    IsTwoDualizableCategory (iteratedDelooping 2 (orderedGamma M)) :=
  (isTwoDualizableCategory_iff_admitsAdjoints _).2
    ⟨admitsAdjoints_one_deloopingSpace_iteratedDelooping_two_orderedGamma M,
      admitsAdjoints_one_iteratedDelooping_two_orderedGamma M⟩

/-- The twofold delooping of a preordered commutative monoid `M` is 3-dualizable exactly when
every element `x` of `M` has a dual: an element `y` with `1 ≤ x * y` and `x * y ≤ 1`. -/
theorem isThreeDualizableCategory_iteratedDelooping_two_orderedGamma_iff :
    IsThreeDualizableCategory (iteratedDelooping 2 (orderedGamma M)) ↔
      ∀ x : M, ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 :=
  (and_iff_right (isTwoDualizableCategory_iteratedDelooping_two_orderedGamma M)).trans
    (admitsAdjoints_two_iteratedDelooping_two_orderedGamma_iff M)

end Twofold

/-- The integers under addition, delooped twice, are a symmetric monoidal 3-fold Segal space
that is 3-dualizable, and so 2-dualizable: an example of the source's kind, in which the
adjoint of the 2-morphism `x` is `-x`. -/
theorem isSymmetricMonoidal_and_isThreeDualizableCategory_iteratedDelooping_two_int :
    IsSymmetricMonoidal (iteratedDelooping 2 (orderedGamma (Multiplicative ℤ))) ∧
      IsThreeDualizableCategory (iteratedDelooping 2 (orderedGamma (Multiplicative ℤ))) ∧
      IsTwoDualizableCategory (iteratedDelooping 2 (orderedGamma (Multiplicative ℤ))) :=
  ⟨isSymmetricMonoidal_iteratedDelooping_orderedGamma _ 2,
    (isThreeDualizableCategory_iteratedDelooping_two_orderedGamma_iff _).2 fun x =>
      ⟨x⁻¹, (mul_inv_cancel x).symm.le, (mul_inv_cancel x).le⟩,
    isTwoDualizableCategory_iteratedDelooping_two_orderedGamma _⟩

/-- The natural numbers under addition, delooped twice, are not 3-dualizable: the 2-morphism
`1` has no adjoint. -/
theorem not_isThreeDualizableCategory_iteratedDelooping_two_nat :
    ¬ IsThreeDualizableCategory (iteratedDelooping 2 (orderedGamma (Multiplicative ℕ))) := by
  rw [isThreeDualizableCategory_iteratedDelooping_two_orderedGamma_iff]
  intro h
  obtain ⟨y, h1, h2⟩ := h (Multiplicative.ofAdd 1)
  have h3 := congrArg Multiplicative.toAdd (le_antisymm h2 h1)
  rw [toAdd_mul, toAdd_ofAdd, toAdd_one] at h3
  omega

/-- The natural numbers under addition, delooped twice, are a symmetric monoidal 3-fold Segal
space that is 2-dualizable and not 3-dualizable: the condition on the 2-morphisms is not a
consequence of the others. -/
theorem isTwoDualizableCategory_and_not_isThreeDualizableCategory_iteratedDelooping_two_nat :
    IsSymmetricMonoidal (iteratedDelooping 2 (orderedGamma (Multiplicative ℕ))) ∧
      IsTwoDualizableCategory (iteratedDelooping 2 (orderedGamma (Multiplicative ℕ))) ∧
      ¬ IsThreeDualizableCategory (iteratedDelooping 2 (orderedGamma (Multiplicative ℕ))) :=
  ⟨isSymmetricMonoidal_iteratedDelooping_orderedGamma _ 2,
    isTwoDualizableCategory_iteratedDelooping_two_orderedGamma _,
    not_isThreeDualizableCategory_iteratedDelooping_two_nat⟩

/-! ### Preordered commutative monoids delooped once -/

section Delooped

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The delooping of a preordered commutative monoid has a single object, which is its own
dual. -/
theorem admitsAdjoints_one_deloopingSpace_delooping_orderedGamma :
    AdmitsAdjoints 1 (deloopingSpace (delooping (orderedGamma M))) := fun f =>
  ⟨⟨f, isAdjointPair_of_subsingleton _ (subsingleton_orderNerve_monoidChain_zero M)
      (orderNerve.vertex (MonoidChain.ofList [] 0)) _ _⟩,
    ⟨f, isAdjointPair_of_subsingleton _ (subsingleton_orderNerve_monoidChain_zero M)
      (orderNerve.vertex (MonoidChain.ofList [] 0)) _ _⟩⟩

/-- The 1-morphisms of the delooping of a preordered commutative monoid `M` are the elements of
`M`, composed by multiplication, and its 2-morphisms are the inequalities: the delooping has
duals exactly when every element `x` has a dual, an element `y` with `1 ≤ x * y` and
`x * y ≤ 1`. -/
theorem hasDuals_delooping_orderedGamma_iff :
    HasDuals (delooping (orderedGamma M)) ↔ ∀ x : M, ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 := by
  rw [HasDuals, and_iff_right (admitsAdjoints_one_deloopingSpace_delooping_orderedGamma M),
    hasAdjoints_two_iff, admitsAdjoints_iff_of_nupleIso (deloopingOrderedGammaObjOneIso M),
    admitsAdjoints_monoidNerve_iff]
  constructor
  · intro h x
    obtain ⟨y, h1, h2⟩ := (h x).2
    exact ⟨y, h1, (mul_comm x y).le.trans h2⟩
  · intro h x
    obtain ⟨y, h1, h2⟩ := h x
    exact ⟨⟨y, h1.trans (mul_comm x y).le, h2⟩, ⟨y, h1, (mul_comm y x).le.trans h2⟩⟩

/-- The delooping of a preordered commutative monoid `M`, regarded with only identity
3-morphisms, is 2-dualizable exactly when every element `x` of `M` has a dual: an element `y`
with `1 ≤ x * y` and `x * y ≤ 1`. -/
theorem isTwoDualizableCategory_delooping_orderedGamma_extension_iff :
    IsTwoDualizableCategory (delooping (orderedGamma M) ⋙ extensionFunctor 2) ↔
      ∀ x : M, ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 :=
  (isTwoDualizableCategory_extension_iff _).trans (hasDuals_delooping_orderedGamma_iff M)

end Delooped

/-- The delooping of the ordered group of integers, regarded with only identity 3-morphisms,
is a symmetric monoidal 3-fold Segal space that is 2-dualizable and not 3-dualizable: the
adjoint of the 1-morphism `x` is `-x`, while the 2-morphism `0 ≤ 1` is not invertible and has
no adjoint. -/
theorem isTwoDualizableCategory_and_not_isThreeDualizableCategory_delooping_int_extension :
    IsSymmetricMonoidal (delooping (orderedGamma (Multiplicative ℤ)) ⋙ extensionFunctor 2) ∧
      IsTwoDualizableCategory
        (delooping (orderedGamma (Multiplicative ℤ)) ⋙ extensionFunctor 2) ∧
      ¬ IsThreeDualizableCategory
        (delooping (orderedGamma (Multiplicative ℤ)) ⋙ extensionFunctor 2) :=
  ⟨isSymmetricMonoidal_comp_extensionFunctor_succ
      (isSymmetricMonoidal_iteratedDelooping_orderedGamma _ 1),
    (isTwoDualizableCategory_delooping_orderedGamma_extension_iff _).2 fun x =>
      ⟨x⁻¹, (mul_inv_cancel x).symm.le, (mul_inv_cancel x).le⟩,
    fun h => not_admitsAdjoints_two_int
      ((admitsAdjoints_iff_of_nupleIso (deloopingOrderedGammaObjOneIso _)).1
        ((isThreeDualizableCategory_extension_iff _).1 h).2)⟩

/-- The delooping of the natural numbers under addition, regarded with only identity
3-morphisms, is not 2-dualizable: its single object is its own dual, but the 1-morphism `1`
has no adjoint. -/
theorem not_isTwoDualizableCategory_delooping_nat_extension :
    ¬ IsTwoDualizableCategory
      (delooping (orderedGamma (Multiplicative ℕ)) ⋙ extensionFunctor 2) := by
  rw [isTwoDualizableCategory_delooping_orderedGamma_extension_iff]
  intro h
  obtain ⟨y, h1, h2⟩ := h (Multiplicative.ofAdd 1)
  have h3 := congrArg Multiplicative.toAdd (le_antisymm h2 h1)
  rw [toAdd_mul, toAdd_ofAdd, toAdd_one] at h3
  omega

/-! ### Each clause is needed -/

/-- The ordered group of integers, regarded as a symmetric monoidal 3-category with only
identity 2-morphisms and 3-morphisms, is 1-dualizable and not 2-dualizable: the dual of the
object `x` is `-x`, but the 1-morphism `0 ≤ 1` has no adjoint. Duals for objects do not give
adjoints for 1-morphisms. -/
theorem isKDualizable_one_and_not_isTwoDualizableCategory_orderedGamma_int_extension :
    IsSymmetricMonoidal
        ((orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) ∧
      IsKDualizable 1
        ((orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) ∧
      ¬ IsTwoDualizableCategory
        ((orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) :=
  ⟨isSymmetricMonoidal_comp_extensionFunctor_succ (n := 1)
      (isSymmetricMonoidal_comp_extensionFunctor_succ (n := 0)
        (isSymmetricMonoidal_orderedGamma _)),
    (isKDualizable_one_extension_iff (n := 1) _).2 isKDualizable_one_orderedGamma_int_extension,
    fun h => not_hasDuals_orderedGamma_int_extension
      ((isTwoDualizableCategory_extension_iff _).1 h)⟩

section Discrete

variable (M : Type u) [AddCommMonoid M]

/-- A commutative monoid `M`, as a symmetric monoidal 3-category with the elements of `M` as
objects and only identity morphisms, is 2-dualizable exactly when every element of `M` has an
inverse: all its morphisms have adjoints, and the condition is the one on the objects. -/
theorem isTwoDualizableCategory_gammaConst_iff :
    IsTwoDualizableCategory ((gammaConst 3).obj (AddCommMonCat.of M)) ↔ ∀ x : M, IsAddUnit x := by
  rw [← hasDuals_monoidGamma_iff_forall_isAddUnit M 3, isTwoDualizableCategory_iff_admitsAdjoints]
  exact ⟨fun h => ⟨h.1, hasAdjoints_const _⟩, fun h => ⟨h.1, admitsAdjoints_const 1 _⟩⟩

/-- A commutative monoid `M`, as a symmetric monoidal 3-category with only identity morphisms,
is 3-dualizable exactly when every element of `M` has an inverse. -/
theorem isThreeDualizableCategory_gammaConst_iff :
    IsThreeDualizableCategory ((gammaConst 3).obj (AddCommMonCat.of M)) ↔
      ∀ x : M, IsAddUnit x :=
  (isThreeDualizableCategory_iff_hasDuals _).trans (hasDuals_monoidGamma_iff_forall_isAddUnit M 3)

/-- The delooping of a commutative monoid has a single object, which is its own dual. -/
theorem admitsAdjoints_one_deloopingSpace_delooping_gammaConst :
    AdmitsAdjoints 1 (deloopingSpace (delooping ((gammaConst 0).obj (AddCommMonCat.of M)))) :=
  fun f =>
  ⟨⟨f, isAdjointPair_of_subsingleton _ (inferInstance : Subsingleton (Fin 0 → M))
      (fun i => i.elim0) _ _⟩,
    ⟨f, isAdjointPair_of_subsingleton _ (inferInstance : Subsingleton (Fin 0 → M))
      (fun i => i.elim0) _ _⟩⟩

/-- The 1-morphisms of the delooping of a commutative monoid `M` are the elements of `M`,
composed by addition. Regarded with only identity 2-morphisms, the delooping has duals exactly
when every element of `M` has an inverse: a 1-morphism has an adjoint only if it is
invertible. -/
theorem hasDuals_delooping_gammaConst_extension_iff :
    HasDuals (delooping ((gammaConst 0).obj (AddCommMonCat.of M)) ⋙ extensionFunctor 1) ↔
      ∀ x : M, IsAddUnit x := by
  rw [hasDuals_extension_iff, hasDuals_iff_of_le_one _ le_rfl,
    and_iff_right (admitsAdjoints_one_deloopingSpace_delooping_gammaConst M),
    admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso _),
    ← hasDuals_iff_of_le_one _ (Nat.zero_le 1)]
  exact hasDuals_monoidGamma_iff_forall_isAddUnit M 0

/-- A commutative monoid `M`, as a 3-category with a single object, the elements of `M` as
1-morphisms and only identity 2-morphisms and 3-morphisms, is 2-dualizable exactly when every
element of `M` has an inverse. -/
theorem isTwoDualizableCategory_delooping_gammaConst_extension_iff :
    IsTwoDualizableCategory
        ((delooping ((gammaConst 0).obj (AddCommMonCat.of M)) ⋙ extensionFunctor 1) ⋙
          extensionFunctor 2) ↔
      ∀ x : M, IsAddUnit x :=
  (isTwoDualizableCategory_extension_iff _).trans (hasDuals_delooping_gammaConst_extension_iff M)

/-- A commutative monoid `M`, as a 3-category with a single object, a single 1-morphism, the
elements of `M` as 2-morphisms and only identity 3-morphisms, is 2-dualizable. -/
theorem isTwoDualizableCategory_iteratedDelooping_two_gammaConst_extension :
    IsTwoDualizableCategory
      (iteratedDelooping 2 ((gammaConst 0).obj (AddCommMonCat.of M)) ⋙ extensionFunctor 2) :=
  ⟨fun f =>
    ⟨⟨f, isAdjointPair_of_subsingleton _ (inferInstance : Subsingleton (Fin 0 → M))
        (fun i => i.elim0) _ _⟩,
      ⟨f, isAdjointPair_of_subsingleton _ (inferInstance : Subsingleton (Fin 0 → M))
        (fun i => i.elim0) _ _⟩⟩,
    fun f =>
    ⟨⟨f, isAdjointPair_of_subsingleton _ (inferInstance : Subsingleton (Fin 0 → M))
        (fun i => i.elim0) _ _⟩,
      ⟨f, isAdjointPair_of_subsingleton _ (inferInstance : Subsingleton (Fin 0 → M))
        (fun i => i.elim0) _ _⟩⟩⟩

/-- A commutative monoid `M`, as a 3-category with a single object, a single 1-morphism, the
elements of `M` as 2-morphisms and only identity 3-morphisms, is 3-dualizable exactly when
every element of `M` has an inverse: a 2-morphism has an adjoint only if it is invertible. -/
theorem isThreeDualizableCategory_iteratedDelooping_two_gammaConst_extension_iff :
    IsThreeDualizableCategory
        (iteratedDelooping 2 ((gammaConst 0).obj (AddCommMonCat.of M)) ⋙ extensionFunctor 2) ↔
      ∀ x : M, IsAddUnit x := by
  have h1 : AdmitsAdjoints 2
        ((iteratedDelooping 2 ((gammaConst 0).obj (AddCommMonCat.of M)) ⋙
          extensionFunctor 2).obj (1 : ℕ)) ↔
      AdmitsAdjoints 2 (deloopingSpace (delooping ((gammaConst 0).obj (AddCommMonCat.of M)))) :=
    admitsAdjoints_iff_of_nupleIso (N := 2)
      (deloopingObjOneIso (delooping ((gammaConst 0).obj (AddCommMonCat.of M))))
  rw [IsThreeDualizableCategory,
    and_iff_right (isTwoDualizableCategory_iteratedDelooping_two_gammaConst_extension M), h1,
    admitsAdjoints_succ_deloopingSpace_iff _ 1 Nat.one_pos,
    admitsAdjoints_iff_of_nupleIso (deloopingObjOneIso _),
    ← hasDuals_iff_of_le_one _ (Nat.zero_le 1)]
  exact hasDuals_monoidGamma_iff_forall_isAddUnit M 0

end Discrete

/-- The integers under addition with only identity morphisms are a symmetric monoidal 3-fold
Segal space that is 3-dualizable: the dual of the object `x` is `-x`. -/
theorem isSymmetricMonoidal_and_isThreeDualizableCategory_gammaConst_int :
    IsSymmetricMonoidal ((gammaConst 3).obj (AddCommMonCat.of ℤ)) ∧
      IsThreeDualizableCategory ((gammaConst 3).obj (AddCommMonCat.of ℤ)) :=
  ⟨isSymmetricMonoidal_monoidGamma 3 ℤ,
    (isThreeDualizableCategory_gammaConst_iff ℤ).2 fun x => AddGroup.isAddUnit x⟩

/-- The natural numbers under addition with only identity morphisms are not 2-dualizable: the
object `1` has no dual. -/
theorem not_isTwoDualizableCategory_gammaConst_nat :
    ¬ IsTwoDualizableCategory ((gammaConst 3).obj (AddCommMonCat.of ℕ)) := fun h => by
  obtain ⟨y, hy⟩ := ((isTwoDualizableCategory_gammaConst_iff ℕ).1 h 1).exists_neg
  omega

/-- The natural numbers under addition with only identity morphisms are not 3-dualizable. -/
theorem not_isThreeDualizableCategory_gammaConst_nat :
    ¬ IsThreeDualizableCategory ((gammaConst 3).obj (AddCommMonCat.of ℕ)) := fun h =>
  not_isTwoDualizableCategory_gammaConst_nat h.isTwoDualizableCategory

/-- The natural numbers under addition with only identity morphisms are a symmetric monoidal
3-fold Segal space in which all 1-morphisms and 2-morphisms have adjoints, being identities,
and which is not 2-dualizable: adjoints for the morphisms do not give duals for the objects. -/
theorem hasAdjoints_and_not_isTwoDualizableCategory_gammaConst_nat :
    IsSymmetricMonoidal ((gammaConst 3).obj (AddCommMonCat.of ℕ)) ∧
      HasAdjoints (((gammaConst 3).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)) ∧
      ¬ IsTwoDualizableCategory ((gammaConst 3).obj (AddCommMonCat.of ℕ)) :=
  ⟨isSymmetricMonoidal_monoidGamma 3 ℕ,
    show HasAdjoints ((monoidGamma 3 ℕ).obj (1 : ℕ)) from hasAdjoints_const _,
    not_isTwoDualizableCategory_gammaConst_nat⟩

/-- The natural numbers as a 3-category with a single object, the numbers as 1-morphisms and
only identity 2-morphisms and 3-morphisms are not 2-dualizable: the object is its own dual and
the 2-morphisms are identities, but the 1-morphism `1` has no adjoint. The adjoints asked are
those of the 1-morphisms. -/
theorem not_isTwoDualizableCategory_delooping_gammaConst_nat_extension :
    ¬ IsTwoDualizableCategory
      ((delooping ((gammaConst 0).obj (AddCommMonCat.of ℕ)) ⋙ extensionFunctor 1) ⋙
        extensionFunctor 2) := fun h => by
  obtain ⟨y, hy⟩ :=
    ((isTwoDualizableCategory_delooping_gammaConst_extension_iff ℕ).1 h 1).exists_neg
  omega

/-- The same 3-category is not 3-dualizable either, although its object has a dual and its
2-morphisms have adjoints: the condition on the 1-morphisms is part of being 3-dualizable. -/
theorem not_isThreeDualizableCategory_delooping_gammaConst_nat_extension :
    ¬ IsThreeDualizableCategory
      ((delooping ((gammaConst 0).obj (AddCommMonCat.of ℕ)) ⋙ extensionFunctor 1) ⋙
        extensionFunctor 2) := fun h =>
  not_isTwoDualizableCategory_delooping_gammaConst_nat_extension h.isTwoDualizableCategory

/-- The natural numbers as a 3-category with a single object, a single 1-morphism, the numbers
as 2-morphisms and only identity 3-morphisms are 2-dualizable and not 3-dualizable: the
3-morphisms are identities, but the 2-morphism `1` has no adjoint. The adjoints asked in
addition are those of the 2-morphisms. -/
theorem not_isThreeDualizableCategory_iteratedDelooping_two_gammaConst_nat_extension :
    ¬ IsThreeDualizableCategory
      (iteratedDelooping 2 ((gammaConst 0).obj (AddCommMonCat.of ℕ)) ⋙ extensionFunctor 2) :=
  fun h => by
  obtain ⟨y, hy⟩ :=
    ((isThreeDualizableCategory_iteratedDelooping_two_gammaConst_extension_iff ℕ).1 h
      1).exists_neg
  omega

/-- A 2-dualizable functor need not be 3-dualizable, and a 1-dualizable functor need not be
2-dualizable: the three degrees differ. -/
theorem not_forall_isThreeDualizableCategory_of_isTwoDualizableCategory :
    (¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
        IsTwoDualizableCategory A → IsThreeDualizableCategory A) ∧
      ¬ ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
        IsKDualizable 1 A → IsTwoDualizableCategory A :=
  ⟨fun h => not_isThreeDualizableCategory_iteratedDelooping_two_nat
      (h _ (isTwoDualizableCategory_iteratedDelooping_two_orderedGamma _)),
    fun h => isKDualizable_one_and_not_isTwoDualizableCategory_orderedGamma_int_extension.2.2
      (h _ isKDualizable_one_and_not_isTwoDualizableCategory_orderedGamma_int_extension.2.1)⟩

end HigherCat
