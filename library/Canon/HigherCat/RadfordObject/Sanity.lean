import Canon.HigherCat.RadfordObject
import Canon.HigherCat.DualizableObject.Sanity
import Canon.HigherCat.FullyDualizableCategory.Sanity
import Canon.HigherCat.Truncation.Sanity
import Canon.Lemmas.HigherCat.ZeroLineComplete
import Canon.Lemmas.HigherCat.ZeroLineCubeAdjoint
import Canon.Lemmas.HigherCat.ZeroLineCubeComplete
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete
import Canon.Lemmas.HigherCat.ZeroLineSquareDual

/-!
# Tests of Radford objects

A Radford object of a symmetric monoidal 3-category is a 2-dualizable object for which the
unit and the counit of the adjunction between the evaluation and its right adjoint both have
right adjoints. A symmetric monoidal 3-category is a functor from `Γ` to 3-uple simplicial
spaces that is a symmetric monoidal complete 3-fold Segal space, and only in such a functor is
anything a Radford object: in the integers with any two of them related, which are not
complete, not even the unit is one.

A Radford object is 2-dualizable, and in a symmetric monoidal 3-category every 3-dualizable
object is a Radford object, the unit object is one, and symmetric monoidal functors preserve
Radford objects. The first test objects are symmetric monoidal categories regarded as
3-categories with only identity 2-morphisms and 3-morphisms. In a partially ordered commutative
monoid the Radford objects are the invertible elements: all integers under addition, and only
`0` among the natural numbers. In the category of the line and the zero space the zero space
has a dual, with an evaluation and a coevaluation, and is not a Radford object; the line is
one. In all of these the Radford objects, the 2-dualizable objects and the 3-dualizable objects
are the same.

The next test object is a symmetric monoidal 2-category regarded as a 3-category with only
identity 3-morphisms: two objects, the unit and an object `Z` with `Z ⊗ Z = Z`, and truth values
as 1-morphisms and 2-morphisms. There both objects are 2-dualizable, and only the unit is a
Radford object: the evaluation of `Z` has a right adjoint, but the counit of that adjunction is
not invertible and has no right adjoint. So the conditions on the unit and the counit are not
consequences of 2-dualizability.

The last test object has the same objects, 1-morphisms and 2-morphisms, and one 3-morphism
between two parallel 2-morphisms when the truth value of the first is below that of the
second. There the counit of the adjunction between the evaluation of `Z` and its right adjoint
gets a right adjoint and still has no left adjoint. So `Z` is a Radford object and is not
3-dualizable: the notion asks for right adjoints of the unit and of the counit, and neither for
left adjoints nor for all the adjoints of a 3-dualizable object.

In the last two test objects the answer does not depend on the dual, the evaluation, its right
adjoint, the unit and the counit that are chosen: in the 2-category no choice gives the counit
a right adjoint, and in the 3-category every choice gives right adjoints to both.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

open NUpleSimplicialSpace (extensionFunctor)

/-! ### The notion -/

section Notions

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}

/-- A Radford object is an object of a symmetric monoidal 3-category: the functor from `Γ` is
a symmetric monoidal complete 3-fold Segal space. -/
theorem IsRadfordObject.isSymmetricMonoidalComplete {x : (A.obj (1 : ℕ)).Obj}
    (h : IsRadfordObject A x) : IsSymmetricMonoidalComplete A :=
  h.1

/-- A Radford object is 2-dualizable, by the same dual, evaluation and coevaluation. -/
theorem IsRadfordObject.isTwoDualizableObject {x : (A.obj (1 : ℕ)).Obj}
    (h : IsRadfordObject A x) : IsTwoDualizableObject A x := by
  obtain ⟨hA, x', ev, coev, evR, u, v, h1, h2, h3, -⟩ := h
  exact ⟨hA, x', ev, coev, h1, h2, h3⟩

/-- Every 3-dualizable object of a symmetric monoidal 3-category is a Radford object: the
right adjoint of the evaluation, the unit and the counit are those of the chain of adjoints of
the evaluation. -/
theorem IsThreeDualizableObject.isRadfordObject {x : (A.obj (1 : ℕ)).Obj}
    (h : IsThreeDualizableObject A x) : IsRadfordObject A x := by
  have hA := h.isSymmetricMonoidalComplete
  obtain ⟨-, x', ev, coev, h1, h2, h3⟩ := h
  obtain ⟨r, υ, ν, hr, ⟨-, b, -, hb⟩, -, b', -, hb'⟩ := h2.exists_right
  exact ⟨hA, x', ev, coev, r, υ, ν, h1, h2.hasAdjointChain, h3.hasAdjointChain, hr,
    ⟨b, (isAdjointPair_iff_exists_isAdjointPairOf _ _).1 hb⟩,
    ⟨b', (isAdjointPair_iff_exists_isAdjointPairOf _ _).1 hb'⟩⟩

/-- The unit object of a symmetric monoidal 3-category is a Radford object. -/
theorem isRadfordObject_unit (hA : IsSymmetricMonoidalComplete A)
    (u : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) (e : (A.obj (0 : ℕ)).Obj) :
    IsRadfordObject A (NUpleSimplicialSpace.objMap (A.map u) e) :=
  (isThreeDualizableObject_unit hA u e).isRadfordObject

/-- A natural transformation between symmetric monoidal 3-categories, a symmetric monoidal
functor, sends Radford objects to Radford objects. -/
theorem IsRadfordObject.map {A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    (hA' : IsSymmetricMonoidalComplete A') (F : A ⟶ A') {x : (A.obj (1 : ℕ)).Obj}
    (h : IsRadfordObject A x) :
    IsRadfordObject A' (NUpleSimplicialSpace.objMap (F.app (1 : ℕ)) x) := by
  obtain ⟨-, x', ev, coev, evR, u, v, h1, h2, h3, h4, ⟨r, η, ε, hr⟩, ⟨r', η', ε', hr'⟩⟩ := h
  have h1' := h1.map (cellsMap 1 (deloopingSpaceMap F))
  rw [deloopingArrow_map, cellArrow_map, cellArrow_map] at h1'
  have h4' := h4.map (cellsMap 2 (deloopingSpaceMap F))
  rw [cellArrow_map, cellArrow_map] at h4'
  exact ⟨hA', _, _, _, _, _, _, h1', h2.map (cellsMap 2 (deloopingSpaceMap F)),
    h3.map (cellsMap 2 (deloopingSpaceMap F)), h4',
    ⟨_, _, _, hr.map (cellsMap 3 (deloopingSpaceMap F))⟩,
    ⟨_, _, _, hr'.map (cellsMap 3 (deloopingSpaceMap F))⟩⟩

end Notions

/-! ### Partially ordered commutative monoids -/

section ThinPartial

variable (M : Type u) [CommMonoid M] [PartialOrder M] [MulLeftMono M]

/-- In a partially ordered commutative monoid, regarded as a symmetric monoidal 3-category with
only identity 2-morphisms and 3-morphisms, the Radford objects are the invertible elements:
the dual is the inverse, and the evaluation, its right adjoint, the unit and the counit are
identities. -/
theorem isRadfordObject_orderedGamma_iff (x : M) :
    IsRadfordObject ((orderedGamma M ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object x) ↔ IsUnit x :=
  ⟨fun h => (isTwoDualizableObject_orderedGamma_iff M x).1 h.isTwoDualizableObject,
    fun hx => ((isThreeDualizableObject_orderedGamma_iff M x).2 hx).isRadfordObject⟩

end ThinPartial

/-- Every integer is a Radford object of the ordered group of integers under addition,
regarded as a symmetric monoidal 3-category: the dual of `x` is `-x`. -/
theorem isRadfordObject_orderedGamma_int (x : Multiplicative ℤ) :
    IsRadfordObject
      ((orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object x) :=
  (isRadfordObject_orderedGamma_iff _ x).2 (Group.isUnit x)

/-- A natural number is a Radford object of the ordered monoid of natural numbers under
addition exactly when it is `0`, the unit. -/
theorem isRadfordObject_orderedGamma_nat_iff (x : Multiplicative ℕ) :
    IsRadfordObject
      ((orderedGamma (Multiplicative ℕ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object x) ↔ x = 1 := by
  rw [isRadfordObject_orderedGamma_iff, isUnit_iff_eq_one]

/-- The natural number `1` is not a Radford object of the natural numbers under addition: it
has no dual. -/
theorem not_isRadfordObject_orderedGamma_nat :
    ¬ IsRadfordObject
      ((orderedGamma (Multiplicative ℕ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object (Multiplicative.ofAdd 1)) := fun h =>
  absurd (congrArg Multiplicative.toAdd ((isRadfordObject_orderedGamma_nat_iff _).1 h))
    (by decide)

/-- Being a Radford object is a condition on the object: in one symmetric monoidal 3-category
one object can be a Radford object and another one not. -/
theorem not_forall_isRadfordObject_of_isRadfordObject :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x y : (A.obj (1 : ℕ)).Obj),
      IsRadfordObject A x → IsRadfordObject A y := fun h =>
  not_isRadfordObject_orderedGamma_nat
    (h _ _ _ ((isRadfordObject_orderedGamma_nat_iff 1).2 rfl))

/-- The dual of a Radford object need not be the object itself: the integer `1` is a Radford
object of the integers under addition, and it is not adjoint to itself in the bar
construction, whatever the evaluation and the coevaluation. -/
theorem not_forall_isDualityOf_self_of_isRadfordObject :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      IsRadfordObject A x →
        ∃ ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌,
          IsTwoDualizableObject.IsDualityOf ((deloopingSpace A).cells 1) (deloopingArrow A x)
            (deloopingArrow A x) ((deloopingSpace A).cellArrow 1 coev)
            ((deloopingSpace A).cellArrow 1 ev) := fun h => by
  obtain ⟨ev, coev, η, ε, h1, -⟩ := h _ _ (isRadfordObject_orderedGamma_int (Multiplicative.ofAdd 1))
  have h2 := h1.isAdjointPair.map
    (cellsOneDeloopingOrderedGammaExtensionIso (Multiplicative ℤ)).hom
  rw [cellsOneDeloopingOrderedGammaExtensionIso_hom_deloopingArrow] at h2
  exact absurd ((isAdjointPair_int_iff 1 1).1 h2) (by omega)

/-! ### A functor from `Γ` that is not a symmetric monoidal 3-category -/

section Chaotic

/-- The ambient symmetric monoidal 3-category is part of the notion: in a functor from `Γ` that
is not one, the duality data of a 3-dualizable object, which the unit of the integers with any
two of them related has, do not make an object a Radford object. -/
theorem not_forall_isRadfordObject_of_hasAdjointChainOf :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      (∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
        (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
        IsTwoDualizableObject.IsAdjointPairOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
            ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev) ∧
          IsTwoDualizableObject.HasAdjointChainOf ((deloopingSpace A).cells 2)
            ((deloopingSpace A).cells 3) ((deloopingSpace A).cellArrow 2) ev ∧
          IsTwoDualizableObject.HasAdjointChainOf ((deloopingSpace A).cells 2)
            ((deloopingSpace A).cells 3) ((deloopingSpace A).cellArrow 2) coev) →
        IsRadfordObject A x := fun h =>
  not_isSymmetricMonoidalComplete_orderedGamma_chaoticInt_extension_extension
    (h ((orderedGamma ChaoticInt ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) _
      (exists_hasAdjointChainOf_unit _ unitZero
        (monoidNerve.point (MonoidChain.unit ChaoticInt 0)))).isSymmetricMonoidalComplete

end Chaotic

/-! ### The line and the zero space -/

section ZeroLine

/-- In the category of the line and the zero space, regarded as a symmetric monoidal
3-category with only identity 2-morphisms and 3-morphisms, an object is a Radford object
exactly when it is the line. -/
theorem isRadfordObject_zeroLineGamma_iff (x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsRadfordObject ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) x ↔
      zeroLineNerve.isLine x 0 1 = true :=
  ⟨fun h => (isTwoDualizableObject_zeroLineGamma_iff x).1 h.isTwoDualizableObject,
    fun hx => (isThreeDualizableObject_zeroLineGamma_of_isLine hx).isRadfordObject⟩

/-- The zero space is not a Radford object of the category of the line and the zero space:
its coevaluation has no adjoint. -/
theorem not_isRadfordObject_zeroLineGamma_zeroPoint :
    ¬ IsRadfordObject ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (zeroLineNerve.zeroPoint 1) := fun h =>
  not_isTwoDualizableObject_zeroLineGamma_zeroPoint h.isTwoDualizableObject

/-- A dual is not enough: an object of a symmetric monoidal 3-category with a dual, an
evaluation and a coevaluation need not be a Radford object. -/
theorem not_forall_isRadfordObject_of_isAdjointPairOf :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidalComplete A →
      (∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
        (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
        IsTwoDualizableObject.IsAdjointPairOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
          ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev)) →
        IsRadfordObject A x := fun h =>
  not_isRadfordObject_zeroLineGamma_zeroPoint
    (h _ _ isSymmetricMonoidalComplete_zeroLineGamma_extension_extension
      exists_isAdjointPairOf_zeroLineGamma_zeroPoint)

end ZeroLine

/-! ### A 2-category in which a 2-dualizable object is not a Radford object -/

section ZeroSquare

/-- The 2-category with the two objects `1` and `Z`, regarded as a 3-category with only
identity 3-morphisms, is a symmetric monoidal 3-category: a symmetric monoidal complete 3-fold
Segal space. -/
theorem isSymmetricMonoidalComplete_zeroSquareGamma_extension :
    IsSymmetricMonoidalComplete (zeroSquareGamma ⋙ extensionFunctor 2) :=
  isSymmetricMonoidalComplete_zeroSquareGamma.comp_extensionFunctor

/-- The object `Z` is not a Radford object. Its evaluation goes from `Z` to the unit, so the
counit of an adjunction between the evaluation and a right adjoint goes from a 1-morphism of
the unit with truth value `false` to the identity of the unit; it is not invertible, and among
identity 3-morphisms it has no right adjoint. -/
theorem not_isRadfordObject_zeroSquareGamma_object_false :
    ¬ IsRadfordObject (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false) :=
  fun ⟨_, x', ev, coev, evR, u, v, h1, _, _, h4, _, ⟨r, η, ε, h6⟩⟩ =>
    zeroSquareGamma.not_exists_counit_adjoint
      ⟨x', ev, coev, evR, u, v, h1, h4, r, h6.isAdjointPair⟩

/-- The object `Z` fails to be a Radford object inside a symmetric monoidal 3-category: the
2-category is one, so only the right adjoints of the unit and of the counit are missing. -/
theorem isSymmetricMonoidalComplete_and_not_isRadfordObject_zeroSquareGamma_object_false :
    IsSymmetricMonoidalComplete (zeroSquareGamma ⋙ extensionFunctor 2) ∧
      ¬ IsRadfordObject (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false) :=
  ⟨isSymmetricMonoidalComplete_zeroSquareGamma_extension,
    not_isRadfordObject_zeroSquareGamma_object_false⟩

/-- Nor do the choices matter in the 2-category: `Z` is not a Radford object, and for every
dual of `Z` with an evaluation and a coevaluation and every right adjoint of the evaluation
with a unit and a counit, the counit has no right adjoint. -/
theorem not_isRadfordObject_zeroSquareGamma_object_false_and_forall :
    ¬ IsRadfordObject (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false) ∧
      ∀ (x' : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1) _⦋1⦌) _⦋0⦌)
          _⦋0⦌)
        (ev coev evR : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) _⦋1⦌)
          _⦋0⦌) _⦋0⦌)
        (u v : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 3) _⦋1⦌) _⦋0⦌)
          _⦋0⦌),
        IsTwoDualizableObject.IsDualityOf
            ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1) x'
            (deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2)
              (zeroSquareGamma.object false))
            ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1 coev)
            ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1 ev) →
          IsTwoDualizableObject.IsDualityOf
            ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) ev evR
            ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 2 u)
            ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 2 v) →
          ¬ ∃ r, AdmitsAdjoints.IsAdjointPair
            ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 3) v r :=
  ⟨not_isRadfordObject_zeroSquareGamma_object_false, fun x' ev coev evR u v h1 h4 h6 =>
    zeroSquareGamma.not_exists_counit_adjoint ⟨x', ev, coev, evR, u, v, h1, h4, h6⟩⟩

/-- The object `Z` satisfies every condition of a Radford object but the last two: it has a
dual whose evaluation and coevaluation lie in chains of adjoints, and the evaluation has a
right adjoint with a unit and a counit that are 3-morphisms. -/
theorem exists_isAdjointPairOf_evaluation_zeroSquareGamma_object_false :
    ∃ (x' : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1) _⦋1⦌) _⦋0⦌)
        _⦋0⦌)
      (ev coev evR : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) _⦋1⦌)
        _⦋0⦌) _⦋0⦌)
      (u v : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 3) _⦋1⦌) _⦋0⦌)
        _⦋0⦌),
      IsTwoDualizableObject.IsAdjointPairOf
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1) x'
          (deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false))
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1 coev)
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1 ev) ∧
        IsTwoDualizableObject.HasAdjointChain
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) ev ∧
        IsTwoDualizableObject.HasAdjointChain
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) coev ∧
        IsTwoDualizableObject.IsAdjointPairOf
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) ev evR
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 2 u)
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 2 v) ∧
        ¬ IsRadfordObject (zeroSquareGamma ⋙ extensionFunctor 2)
          (zeroSquareGamma.object false) := by
  obtain ⟨x', ev, coev, evR, u, v, h1, h2, h3, h4⟩ := zeroSquareGamma.exists_dual_adjoints
  exact ⟨x', ev, coev, evR, u, v, h1, h2, h3, h4,
    not_isRadfordObject_zeroSquareGamma_object_false⟩

/-- The unit of the 2-category is a Radford object. -/
theorem isRadfordObject_zeroSquareGamma_object_true :
    IsRadfordObject (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object true) :=
  isThreeDualizableObject_zeroSquareGamma_object_true.isRadfordObject

/-- In the 2-category with the two objects `1` and `Z` only the unit is a Radford object. -/
theorem isRadfordObject_zeroSquareGamma_object_iff (x : Bool) :
    IsRadfordObject (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object x) ↔
      x = true := by
  cases x
  · exact ⟨fun h => absurd h not_isRadfordObject_zeroSquareGamma_object_false,
      fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => rfl, fun _ => isRadfordObject_zeroSquareGamma_object_true⟩

/-- Chains of adjoints for the evaluation and the coevaluation are not enough: a 2-dualizable
object of a symmetric monoidal 3-category, a symmetric monoidal complete 3-fold Segal space,
need not be a Radford object. -/
theorem not_forall_isRadfordObject_of_isTwoDualizableObject :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidalComplete A → IsTwoDualizableObject A x → IsRadfordObject A x :=
  fun h => not_isRadfordObject_zeroSquareGamma_object_false
    (h _ _ isSymmetricMonoidalComplete_zeroSquareGamma_extension
      isTwoDualizableObject_zeroSquareGamma_object_false)

/-- In a symmetric monoidal 3-category the Radford objects lie strictly between the
3-dualizable and the 2-dualizable objects as far as the second inclusion goes: the object `Z`
is 2-dualizable, is not a Radford object, and the unit is one. -/
theorem exists_isSymmetricMonoidalComplete_isTwoDualizableObject_not_isRadfordObject :
    ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x y : (A.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidalComplete A ∧ IsTwoDualizableObject A x ∧ ¬ IsRadfordObject A x ∧
        IsRadfordObject A y :=
  ⟨_, zeroSquareGamma.object false, zeroSquareGamma.object true,
    isSymmetricMonoidalComplete_zeroSquareGamma_extension,
    isTwoDualizableObject_zeroSquareGamma_object_false,
    not_isRadfordObject_zeroSquareGamma_object_false,
    isRadfordObject_zeroSquareGamma_object_true⟩

end ZeroSquare

/-! ### A 3-category in which a Radford object is not 3-dualizable -/

section ZeroCube

/-- In the 3-category with the two objects `1` and `Z` and with a 3-morphism between parallel
2-morphisms whose truth values increase, the object `Z` is a Radford object. The dual, the
evaluation, the coevaluation and the right adjoint of the evaluation are those of the
2-category; the unit of the last adjunction is an identity, and its counit, the 2-morphism from
a 1-morphism of the unit with truth value `false` to the identity of the unit, has the
2-morphism in the other direction as a right adjoint. -/
theorem isRadfordObject_zeroCubeGamma_object_false :
    IsRadfordObject zeroCubeGamma (zeroCubeGamma.object false) := by
  obtain ⟨x', ev, coev, evR, u, v, h1, h2, h3, h4⟩ := zeroSquareGamma.exists_dual_adjoints
  have h1' := h1.map (cellsMap 1 (deloopingSpaceMap zeroCubeGamma.ofSquare))
  rw [deloopingArrow_map, cellArrow_map, cellArrow_map] at h1'
  have h4' := h4.map (cellsMap 2 (deloopingSpaceMap zeroCubeGamma.ofSquare))
  rw [cellArrow_map, cellArrow_map] at h4'
  refine ⟨isSymmetricMonoidalComplete_zeroCubeGamma, _, _, _, _, _, _, h1'.isDualityOf,
    h2.map (cellsMap 2 (deloopingSpaceMap zeroCubeGamma.ofSquare)),
    h3.map (cellsMap 2 (deloopingSpaceMap zeroCubeGamma.ofSquare)), h4'.isDualityOf,
    ?_, ?_⟩
  · obtain ⟨r, hr⟩ := (zeroCubeGamma.exists_right_adjoints h1'.isDualityOf h4'.isDualityOf).1
    exact ⟨r, (isAdjointPair_iff_exists_isAdjointPairOf _ _).1 hr⟩
  · obtain ⟨r, hr⟩ := (zeroCubeGamma.exists_right_adjoints h1'.isDualityOf h4'.isDualityOf).2
    exact ⟨r, (isAdjointPair_iff_exists_isAdjointPairOf _ _).1 hr⟩

/-- The object `Z` of that 3-category is not 3-dualizable: whatever the dual and the chain of
adjoints of the evaluation, the counit of the adjunction between the evaluation and its right
adjoint has no left adjoint, because there is no 3-morphism from the identity 2-morphism of the
identity of the unit to the other 2-endomorphism of that identity. -/
theorem not_isThreeDualizableObject_zeroCubeGamma_object_false :
    ¬ IsThreeDualizableObject zeroCubeGamma (zeroCubeGamma.object false) := by
  rintro ⟨-, x', ev, coev, h1, h2, -⟩
  obtain ⟨r, υ, ν, hr, -, a, -, ha, -⟩ := h2.exists_right
  exact zeroCubeGamma.not_exists_counit_left_adjoint h1 hr ⟨a, ha⟩

/-- In that 3-category the choices do not matter: `Z` is a Radford object, and for every dual
of `Z` with an evaluation and a coevaluation and every right adjoint of the evaluation with a
unit and a counit, the unit and the counit have right adjoints. -/
theorem isRadfordObject_zeroCubeGamma_object_false_and_forall :
    IsRadfordObject zeroCubeGamma (zeroCubeGamma.object false) ∧
      ∀ (x' : ((((deloopingSpace zeroCubeGamma).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
        (ev coev evR : ((((deloopingSpace zeroCubeGamma).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌)
        (u v : ((((deloopingSpace zeroCubeGamma).cells 3) _⦋1⦌) _⦋0⦌) _⦋0⦌),
        IsTwoDualizableObject.IsDualityOf ((deloopingSpace zeroCubeGamma).cells 1) x'
            (deloopingArrow zeroCubeGamma (zeroCubeGamma.object false))
            ((deloopingSpace zeroCubeGamma).cellArrow 1 coev)
            ((deloopingSpace zeroCubeGamma).cellArrow 1 ev) →
          IsTwoDualizableObject.IsDualityOf ((deloopingSpace zeroCubeGamma).cells 2) ev evR
            ((deloopingSpace zeroCubeGamma).cellArrow 2 u)
            ((deloopingSpace zeroCubeGamma).cellArrow 2 v) →
          (∃ r, AdmitsAdjoints.IsAdjointPair ((deloopingSpace zeroCubeGamma).cells 3) u r) ∧
            ∃ r, AdmitsAdjoints.IsAdjointPair ((deloopingSpace zeroCubeGamma).cells 3) v r :=
  ⟨isRadfordObject_zeroCubeGamma_object_false,
    fun _ _ _ _ _ _ h1 h4 => zeroCubeGamma.exists_right_adjoints h1 h4⟩

/-- The object `Z` of that 3-category is 2-dualizable, being a Radford object. -/
theorem isTwoDualizableObject_zeroCubeGamma_object_false :
    IsTwoDualizableObject zeroCubeGamma (zeroCubeGamma.object false) :=
  isRadfordObject_zeroCubeGamma_object_false.isTwoDualizableObject

/-- A Radford object need not be 3-dualizable. -/
theorem exists_isRadfordObject_not_isThreeDualizableObject :
    ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      IsRadfordObject A x ∧ ¬ IsThreeDualizableObject A x :=
  ⟨_, _, isRadfordObject_zeroCubeGamma_object_false,
    not_isThreeDualizableObject_zeroCubeGamma_object_false⟩

/-- The right adjoints of the unit and of the counit that a Radford object has do not give the
adjoints without end of a 3-dualizable object. -/
theorem not_forall_isThreeDualizableObject_of_isRadfordObject :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      IsRadfordObject A x → IsThreeDualizableObject A x :=
  fun h => not_isThreeDualizableObject_zeroCubeGamma_object_false
    (h _ _ isRadfordObject_zeroCubeGamma_object_false)

/-- The notion asks for right adjoints and not for left adjoints: the counit of the adjunction
between the evaluation of a Radford object and a right adjoint of it need not have a left
adjoint. -/
theorem not_forall_exists_left_adjoint_counit_of_isRadfordObject :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      IsRadfordObject A x →
        ∀ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
          (ev coev evR : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌)
          (u v : ((((deloopingSpace A).cells 3) _⦋1⦌) _⦋0⦌) _⦋0⦌),
          IsTwoDualizableObject.IsDualityOf ((deloopingSpace A).cells 1) x'
              (deloopingArrow A x) ((deloopingSpace A).cellArrow 1 coev)
              ((deloopingSpace A).cellArrow 1 ev) →
            IsTwoDualizableObject.IsDualityOf ((deloopingSpace A).cells 2) ev evR
              ((deloopingSpace A).cellArrow 2 u) ((deloopingSpace A).cellArrow 2 v) →
            ∃ l, AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 3) l v := fun h => by
  obtain ⟨-, x', ev, coev, evR, u, v, h1, -, -, h4, -, -⟩ :=
    isRadfordObject_zeroCubeGamma_object_false
  exact zeroCubeGamma.not_exists_counit_left_adjoint h1 h4
    (h _ _ isRadfordObject_zeroCubeGamma_object_false x' ev coev evR u v h1 h4)

end ZeroCube

end HigherCat
