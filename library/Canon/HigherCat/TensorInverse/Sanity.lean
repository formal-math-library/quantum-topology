import Canon.HigherCat.TensorInverse
import Canon.HigherCat.InvertibleObj.Sanity

/-!
# Tests for objects with a tensor inverse
-/

namespace HigherCat

namespace TensorInverseSanity

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace TensorCat InvertibleObjSanity

universe u

variable {n : ℕ}

/-! ### The link with invertible objects read off one object of the level of pairs -/

/-- An invertible object of a symmetric monoidal `A`, in the sense that reads the product and
the unit off one object of `A⟨2⟩` and one of `A⟨0⟩`, has a tensor inverse. -/
theorem hasTensorInverse_of_isInvertibleObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hA : IsSymmetricMonoidal A)
    {x : (A.obj (1 : ℕ)).Obj} (h : IsInvertibleObj A x) : HasTensorInverse A x :=
  exists_isTensorObj_of_isInvertibleObj A hA h

/-- The two notions of invertible object agree for a symmetric monoidal functor from `Γ` in
whose value at `⟨1⟩` equivalence of objects is transitive, as it is in a Segal space. -/
theorem hasTensorInverse_iff_isInvertibleObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hA : IsSymmetricMonoidal A)
    (htrans : ∀ a b c : (A.obj (1 : ℕ)).Obj, IsEquivalentObj (A.obj (1 : ℕ)) a b →
      IsEquivalentObj (A.obj (1 : ℕ)) b c → IsEquivalentObj (A.obj (1 : ℕ)) a c)
    (x : (A.obj (1 : ℕ)).Obj) : HasTensorInverse A x ↔ IsInvertibleObj A x :=
  (isInvertibleObj_iff_exists_isTensorObj A hA htrans x).symm

/-- A unit object has a tensor inverse: it is its own inverse. -/
theorem hasTensorInverse_of_isUnitObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {x : (A.obj (1 : ℕ)).Obj} (h : IsUnitObj A x) : HasTensorInverse A x :=
  hasTensorInverse_of_isInvertibleObj A h.1 (isInvertibleObj_of_isUnitObj A h.2)

/-- A natural transformation of functors from `Γ`, a symmetric monoidal functor, carries
objects with a tensor inverse to objects with a tensor inverse. -/
theorem hasTensorInverse_objMap_app {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B)
    (hB : IsSymmetricMonoidal B) {x : (A.obj (1 : ℕ)).Obj} (h : HasTensorInverse A x) :
    HasTensorInverse B (objMap (F.app (1 : ℕ)) x) := by
  obtain ⟨y, z, ⟨p, h0, h1, hf⟩, ⟨-, e, he⟩⟩ := h
  refine ⟨objMap (F.app (1 : ℕ)) y, objMap (F.app (1 : ℕ)) z,
    ⟨objMap (F.app (2 : ℕ)) p, ?_, ?_, ?_⟩, ⟨hB, objMap (F.app (0 : ℕ)) e, ?_⟩⟩
  · rw [objMap_app_map]
    exact h0.map (F.app (1 : ℕ))
  · rw [objMap_app_map]
    exact h1.map (F.app (1 : ℕ))
  · rw [objMap_app_map]
    exact hf.map (F.app (1 : ℕ))
  · rw [objMap_app_map]
    exact he.map (F.app (1 : ℕ))

/-! ### A preordered commutative monoid -/

section Ordered

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- A preordered commutative monoid `M` is a symmetric monoidal category: its objects are the
elements of `M`, there is a morphism from `x` to `y` exactly when `x ≤ y`, and the product is
the multiplication. The object of `x` has a tensor inverse exactly when some `y` has
`x * y ≤ 1` and `1 ≤ x * y`, that is, when `x * y` is isomorphic to the unit `1`. -/
theorem hasTensorInverse_orderedGamma_iff (x : M) :
    HasTensorInverse (orderedGamma M) (orderedGamma.object x) ↔
      ∃ y : M, x * y ≤ 1 ∧ 1 ≤ x * y := by
  rw [← isInvertibleObj_orderedGamma_iff]
  refine hasTensorInverse_iff_isInvertibleObj _ (isSymmetricMonoidal_orderedGamma M)
    (fun a b c hab hbc => ?_) _
  rw [isEquivalentObj_orderedGamma_iff] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- The objects with a tensor inverse are closed under the product. -/
theorem hasTensorInverse_orderedGamma_mul (x x' : M)
    (h : HasTensorInverse (orderedGamma M) (orderedGamma.object x))
    (h' : HasTensorInverse (orderedGamma M) (orderedGamma.object x')) :
    HasTensorInverse (orderedGamma M) (orderedGamma.object (x * x')) := by
  obtain ⟨y, h1, h2⟩ := (hasTensorInverse_orderedGamma_iff x).1 h
  obtain ⟨y', h1', h2'⟩ := (hasTensorInverse_orderedGamma_iff x').1 h'
  refine (hasTensorInverse_orderedGamma_iff (x * x')).2 ⟨y * y', ?_, ?_⟩
  · rw [mul_mul_mul_comm]
    exact (mul_le_mul' h1 h1').trans (mul_one 1).le
  · rw [mul_mul_mul_comm]
    exact (mul_one 1).ge.trans (mul_le_mul' h2 h2')

end Ordered

/-- For a partial order the inverse is strict: the objects with a tensor inverse are the units
of the monoid. -/
theorem hasTensorInverse_orderedGamma_iff_isUnit (M : Type u) [CommMonoid M] [PartialOrder M]
    [MulLeftMono M] (x : M) :
    HasTensorInverse (orderedGamma M) (orderedGamma.object x) ↔ IsUnit x := by
  rw [hasTensorInverse_orderedGamma_iff]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact IsUnit.of_mul_eq_one y (le_antisymm h1 h2)
  · intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    exact ⟨y, hy.le, hy.ge⟩

/-- In the integers under addition, with their order, every object has a tensor inverse. -/
theorem hasTensorInverse_orderedGamma_int (x : Multiplicative ℤ) :
    HasTensorInverse (orderedGamma (Multiplicative ℤ)) (orderedGamma.object x) :=
  (hasTensorInverse_orderedGamma_iff_isUnit _ x).2 (Group.isUnit x)

/-- In the natural numbers under addition, with their order, the object `1` has no tensor
inverse, although it has a monoidal product with every object. -/
theorem not_hasTensorInverse_orderedGamma_nat_one :
    ¬ HasTensorInverse (orderedGamma (Multiplicative ℕ))
      (orderedGamma.object (Multiplicative.ofAdd 1)) := by
  rw [hasTensorInverse_orderedGamma_iff_isUnit]
  intro h
  obtain ⟨y, hy⟩ := h.exists_right_inv
  have h1 : 1 + y.toAdd = 0 := congrArg Multiplicative.toAdd hy
  omega

/-- The integers and the natural numbers under addition are symmetric monoidal: the notion is
exercised on symmetric monoidal functors from `Γ`, where it is meant. -/
theorem isSymmetricMonoidal_orderedGamma_int_nat :
    IsSymmetricMonoidal (orderedGamma (Multiplicative ℤ)) ∧
      IsSymmetricMonoidal (orderedGamma (Multiplicative ℕ)) :=
  ⟨isSymmetricMonoidal_orderedGamma _, isSymmetricMonoidal_orderedGamma _⟩

/-- Among the natural numbers up to parity the object `1` has a tensor inverse, itself, up to
isomorphism only: the sum `1 + 1 = 2` is isomorphic to the unit `0`, while no sum `1 + y` is
`0`, and `1` is not a unit object. -/
theorem hasTensorInverse_orderedGamma_parityNat_one :
    HasTensorInverse (orderedGamma ParityNat) (orderedGamma.object ⟨1⟩) ∧
      (∀ y : ParityNat, (⟨1⟩ : ParityNat) * y ≠ 1) ∧
        ¬ IsUnitObj (orderedGamma ParityNat) (orderedGamma.object ⟨1⟩) :=
  ⟨hasTensorInverse_of_isInvertibleObj _ (isSymmetricMonoidal_orderedGamma _)
      isInvertibleObj_orderedGamma_parityNat_one.1,
    isInvertibleObj_orderedGamma_parityNat_one.2⟩

/-! ### A commutative monoid, as a discrete symmetric monoidal higher category -/

/-- In the `Γ`-object of a commutative monoid `M`, whose objects are the elements of `M` and
whose monoidal product is the addition, for every `n`, an object has a tensor inverse exactly
when the element has an additive inverse. -/
theorem hasTensorInverse_monoidGamma_iff (n : ℕ) (M : Type u) [AddCommMonoid M]
    (x : Fin 1 → M) : HasTensorInverse (monoidGamma n M) x ↔ IsAddUnit (x 0) := by
  rw [← isInvertibleObj_monoidGamma_iff n M x]
  refine hasTensorInverse_iff_isInvertibleObj _ (isSymmetricMonoidal_monoidGamma n M)
    (fun a b c hab hbc => ?_) _
  exact (isEquivalentObj_monoidGamma_iff n M 1 a c).2
    (((isEquivalentObj_monoidGamma_iff n M 1 a b).1 hab).trans
      ((isEquivalentObj_monoidGamma_iff n M 1 b c).1 hbc))

/-- The notion agrees with `TensorCat.IsInvertible`, the invertible objects of a monoidal
category, on the discrete monoidal category of a commutative monoid. -/
theorem hasTensorInverse_monoidGamma_iff_isInvertible_discrete (n : ℕ) (M : Type u)
    [AddCommMonoid M] (x : Fin 1 → M) :
    HasTensorInverse (monoidGamma n M) x ↔
      TensorCat.IsInvertible (Discrete.mk (Multiplicative.ofAdd (x 0))) := by
  rw [hasTensorInverse_monoidGamma_iff, ← isInvertibleObj_monoidGamma_iff n M x]
  exact isInvertibleObj_monoidGamma_iff_isInvertible_discrete n M x

/-! ### The 3-category of finite tensor categories -/

/-- In every presentation of a functor from `Γ` as the symmetric monoidal 3-category of
finite tensor categories, the category of finite-dimensional vector spaces has a tensor
inverse. -/
theorem hasTensorInverse_obj_vect {k : Type u} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} (P : TCPresentation k A) :
    HasTensorInverse A (P.obj (FinTensorCat.vect k)) :=
  hasTensorInverse_of_isUnitObj A P.obj_vect

end TensorInverseSanity

end HigherCat
