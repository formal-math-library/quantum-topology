import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.KDualizableObject
import Canon.HigherCat.KDualizable.Sanity
import Canon.HigherCat.KDualizableObject.Witnesses.Subobjects

/-!
# Tests of objects that are dualizable up to a given degree

* The objects of a `k`-dualizable symmetric monoidal subcategory are `k`-dualizable, and so
  are all objects of a `k`-dualizable category and the unit object; the conditions grow with
  the degree; with `n` indices an `n`-dualizable object is a fully dualizable object of
  `HigherCat.IsFullyDualizable`.
* In a preordered commutative monoid the 1-dualizable objects are the elements with a dual:
  every integer, and among the natural numbers only `0`, which is 1-dualizable although the
  natural numbers are not.
* Among vector spaces the 1-dualizable objects are the finite-dimensional ones.
* The degrees differ: in the category of the line and the zero space, regarded as a
  2-category with only identity 2-morphisms, the zero space is 1-dualizable and not
  2-dualizable.
* The subcategory is a subobject: the nonzero class of the integers modulo 3 up to sign is
  the image of an object of a group under a symmetric monoidal functor, and it lies in no
  symmetric monoidal subcategory, so it is not dualizable; that functor is not symmetric
  monoidal. In the symmetric monoidal examples above the top degree is full dualizability.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

open NUpleSimplicialSpace (extensionFunctor)

/-! ### Subcategories, the degrees and the ambient category -/

section General

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The objects of a symmetric monoidal subcategory that is `k`-dualizable are `k`-dualizable
objects of the ambient category. -/
theorem isKDualizableObject_of_mono {k : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (ι : D ⟶ A) [Mono ι] (hD : IsSymmetricMonoidal D) (hk : IsKDualizable k D)
    (d : (D.obj (1 : ℕ)).Obj) :
    IsKDualizableObject k A (((ι.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) :=
  ⟨D, ι, d, inferInstance, hD, hk, IsEquivalentObj.refl _ _⟩

/-- In a symmetric monoidal functor that is `k`-dualizable every object is `k`-dualizable. -/
theorem isKDualizableObject_of_isKDualizable {k : ℕ} (hA : IsSymmetricMonoidal A)
    (h : IsKDualizable k A) (x : (A.obj (1 : ℕ)).Obj) : IsKDualizableObject k A x :=
  isKDualizableObject_of_mono (𝟙 A) hA h x

/-- The image of the object of the trivial symmetric monoidal category, the constant functor
on a point, under a natural transformation into `A` is an `n`-dualizable object of `A`: the
transformation is a monomorphism, and the trivial category has duals. So the unit object
that such a transformation picks is fully dualizable. -/
theorem isKDualizableObject_of_const_point
    (v : (Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (discrete.obj PUnit.{u + 1})) ⟶ A) :
    IsKDualizableObject n A (((v.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) PUnit.unit) :=
  have : Mono v := mono_of_subsingleton v fun _ _ _ => inferInstanceAs (Subsingleton PUnit)
  isKDualizableObject_of_mono v (isSymmetricMonoidal_const_point n) (hasDuals_const_point n) _

/-- The conditions grow with the degree: an `l`-dualizable object is `k`-dualizable for every
`k ≤ l`. -/
theorem IsKDualizableObject.of_le {k l : ℕ} {x : (A.obj (1 : ℕ)).Obj}
    (h : IsKDualizableObject l A x) (hkl : k ≤ l) : IsKDualizableObject k A x := by
  obtain ⟨D, ι, d, hι, hD, hDl, he⟩ := h
  exact ⟨D, ι, d, hι, hD, hDl.of_le hkl, he⟩

/-- The degree `0` is read as the degree `1`: a dual is asked in every degree. -/
theorem isKDualizableObject_zero_iff (x : (A.obj (1 : ℕ)).Obj) :
    IsKDualizableObject 0 A x ↔ IsKDualizableObject 1 A x := by
  constructor
  · rintro ⟨D, ι, d, hι, hD, hD0, he⟩
    exact ⟨D, ι, d, hι, hD, (isKDualizable_zero_iff D).1 hD0, he⟩
  · intro h
    exact h.of_le (Nat.zero_le 1)

/-- A `k`-dualizable object of a symmetric monoidal subcategory is a `k`-dualizable object
of the ambient category: a subcategory of a subcategory is a subcategory. -/
theorem IsKDualizableObject.of_mono {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (G : A ⟶ B)
    [Mono G] {k : ℕ} {x : (A.obj (1 : ℕ)).Obj} (h : IsKDualizableObject k A x) :
    IsKDualizableObject k B (((G.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x) := by
  obtain ⟨D, ι, d, hι, hD, hDk, he⟩ := h
  exact ⟨D, ι ≫ G, d, mono_comp ι G, hD, hDk, he.map (G.app (1 : ℕ))⟩

/-- In a symmetric monoidal n-fold Segal space every object that is equivalent to a `k`-dualizable
one is `k`-dualizable. -/
theorem IsKDualizableObject.of_isEquivalentObj (hA : IsSymmetricMonoidal A) {k : ℕ}
    {x y : (A.obj (1 : ℕ)).Obj} (h : IsKDualizableObject k A x)
    (hxy : IsEquivalentObj (A.obj (1 : ℕ)) x y) : IsKDualizableObject k A y := by
  obtain ⟨D, ι, d, hι, hD, hDk, he⟩ := h
  exact ⟨D, ι, d, hι, hD, hDk, he.trans_of_isNFoldSegal (hA.1 _) hxy⟩

/-- With `n` indices, an `n`-dualizable object is a fully dualizable object in the sense of
`IsFullyDualizable`: the inclusion of a symmetric monoidal subcategory with duals is a
symmetric monoidal functor from a category with duals. -/
theorem IsKDualizableObject.isFullyDualizable {x : (A.obj (1 : ℕ)).Obj}
    (h : IsKDualizableObject n A x) : IsFullyDualizable A x := by
  obtain ⟨D, ι, d, -, hD, hDn, he⟩ := h
  exact ⟨D, ι, d, hD, hDn, he⟩

end General

/-! ### Preordered commutative monoids -/

section Ordered

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- In a preordered commutative monoid, a symmetric monoidal category with at most one
morphism between two objects, an element `x` is a 1-dualizable object exactly when it has a
dual: an element `y` with `1 ≤ x * y` and `x * y ≤ 1`. The elements with a dual form the
1-dualizable subcategory. -/
theorem isKDualizableObject_one_orderedGamma_iff (x : M) :
    IsKDualizableObject 1 (orderedGamma M) (orderedGamma.object x) ↔
      ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 := by
  refine ⟨fun h => (isFullyDualizable_orderedGamma_iff M x).1 h.isFullyDualizable, fun hx => ?_⟩
  have hmono : Monotone ⇑(dualizableSubmonoid M).subtype := fun _ _ h => h
  have := mono_orderedGamma_map (dualizableSubmonoid M).subtype hmono Subtype.val_injective
  have hD : IsKDualizable 1 (orderedGamma (dualizableSubmonoid M)) := by
    rw [isKDualizable_one_iff, admitsAdjoints_deloopingSpace_orderedGamma_iff]
    rintro ⟨a, b, h1, h2⟩
    exact ⟨⟨b, a, h1.trans (mul_comm a b).le, (mul_comm b a).le.trans h2⟩, h1, h2⟩
  have h := isKDualizableObject_of_mono (orderedGamma.map (dualizableSubmonoid M).subtype hmono)
    (isSymmetricMonoidal_orderedGamma _) hD (orderedGamma.object ⟨x, hx⟩)
  rwa [orderedGamma.map_object] at h

/-- In a preordered commutative monoid, a symmetric monoidal category, the 1-dualizable objects
are exactly the fully dualizable ones. -/
theorem isKDualizableObject_one_iff_isFullyDualizable_orderedGamma (x : M) :
    IsKDualizableObject 1 (orderedGamma M) (orderedGamma.object x) ↔
      IsFullyDualizable (orderedGamma M) (orderedGamma.object x) :=
  (isKDualizableObject_one_orderedGamma_iff M x).trans
    (isFullyDualizable_orderedGamma_iff M x).symm

/-- Every integer is a 1-dualizable object of the ordered group of integers under addition:
the dual of `x` is `-x`. -/
theorem isKDualizableObject_one_orderedGamma_int (x : Multiplicative ℤ) :
    IsKDualizableObject 1 (orderedGamma (Multiplicative ℤ)) (orderedGamma.object x) :=
  (isKDualizableObject_one_orderedGamma_iff _ x).2
    ⟨x⁻¹, (mul_inv_cancel x).symm.le, (mul_inv_cancel x).le⟩

/-- A natural number is a 1-dualizable object of the ordered monoid of natural numbers under
addition exactly when it is `0`, the unit. -/
theorem isKDualizableObject_one_orderedGamma_nat_iff (x : Multiplicative ℕ) :
    IsKDualizableObject 1 (orderedGamma (Multiplicative ℕ)) (orderedGamma.object x) ↔ x = 1 := by
  rw [isKDualizableObject_one_orderedGamma_iff]
  constructor
  · rintro ⟨y, h1, h2⟩
    have h3 := congrArg Multiplicative.toAdd (le_antisymm h2 h1)
    rw [toAdd_mul, toAdd_one] at h3
    exact Multiplicative.toAdd.injective (by rw [toAdd_one]; omega)
  · rintro rfl
    exact ⟨1, (mul_one 1).symm.le, (mul_one 1).le⟩

/-- The natural number `1` is not a 1-dualizable object of the natural numbers under
addition: it has no dual. -/
theorem not_isKDualizableObject_one_orderedGamma_nat :
    ¬ IsKDualizableObject 1 (orderedGamma (Multiplicative ℕ))
      (orderedGamma.object (Multiplicative.ofAdd 1)) := fun h =>
  absurd (congrArg Multiplicative.toAdd ((isKDualizableObject_one_orderedGamma_nat_iff _).1 h))
    (by decide)

/-- An object can be 1-dualizable in a symmetric monoidal category that is not 1-dualizable:
the unit `0` of the natural numbers under addition. -/
theorem isKDualizableObject_one_and_not_isKDualizable_orderedGamma_nat :
    IsKDualizableObject 1 (orderedGamma (Multiplicative ℕ)) (orderedGamma.object 1) ∧
      ¬ IsKDualizable 1 (orderedGamma (Multiplicative ℕ)) :=
  ⟨(isKDualizableObject_one_orderedGamma_nat_iff 1).2 rfl, not_isKDualizable_one_orderedGamma_nat⟩

/-- Being a `k`-dualizable object is a condition on the object and not only on the ambient
category: one object of it can be 1-dualizable and another one not. -/
theorem not_forall_isKDualizableObject_of_isKDualizableObject :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (x y : (A.obj (1 : ℕ)).Obj),
      IsKDualizableObject 1 A x → IsKDualizableObject 1 A y := fun h =>
  not_isKDualizableObject_one_orderedGamma_nat
    (h _ _ _ ((isKDualizableObject_one_orderedGamma_nat_iff 1).2 rfl))

/-- A 1-dualizable object does not make the ambient category 1-dualizable. -/
theorem not_forall_isKDualizable_of_isKDualizableObject :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (x : (A.obj (1 : ℕ)).Obj),
      IsKDualizableObject 1 A x → IsKDualizable 1 A := fun h =>
  not_isKDualizable_one_orderedGamma_nat
    (h _ _ ((isKDualizableObject_one_orderedGamma_nat_iff 1).2 rfl))

end Ordered

/-! ### Vector spaces -/

section Vect

variable (K : Type u) [Field K]

/-- An object of the symmetric monoidal category of vector spaces under the tensor product is
1-dualizable exactly when its vector space is finite-dimensional: the finite-dimensional
vector spaces are the 1-dualizable subcategory. -/
theorem isKDualizableObject_one_vectGamma_iff (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    IsKDualizableObject 1 (vectGamma K) x ↔ Module.Finite K (vectGamma.space K x) := by
  refine ⟨fun h => (isFullyDualizable_vectGamma_iff K x).1 h.isFullyDualizable, fun h => ?_⟩
  have hfd : TensorFamily.finiteDimensional K 1 (vectGamma.tuple K x) :=
    TensorFamily.finite_V _ fun β => by
      rw [← TensorFamily.singleton_one_eq β]
      exact h
  have := mono_fdVectIncl K
  have hx := isKDualizableObject_of_mono (fdVectIncl K) (isSymmetricMonoidal_fdVectGamma K)
    (hasDuals_fdVectGamma K) (isoNervePoint (⟨vectGamma.tuple K x, hfd⟩ :
      (TensorFamily.finiteDimensional K 1).FullSubcategory))
  have e : (((fdVectIncl K).app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌)
      (isoNervePoint (⟨vectGamma.tuple K x, hfd⟩ :
        (TensorFamily.finiteDimensional K 1).FullSubcategory)) = x :=
    (isoNerveMap_app_isoNervePoint _ _).trans (vectGamma.isoNervePoint_tuple K x)
  rwa [e] at hx

/-- Among vector spaces the 1-dualizable objects are exactly the fully dualizable ones. -/
theorem isKDualizableObject_one_iff_isFullyDualizable_vectGamma
    (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    IsKDualizableObject 1 (vectGamma K) x ↔ IsFullyDualizable (vectGamma K) x :=
  (isKDualizableObject_one_vectGamma_iff K x).trans (isFullyDualizable_vectGamma_iff K x).symm

/-- A vector space is a 1-dualizable object of the symmetric monoidal category of vector spaces
under the tensor product exactly when it is finite-dimensional. -/
theorem isKDualizableObject_one_vectGamma_object_iff (V : ModuleCat.{u} K) :
    IsKDualizableObject 1 (vectGamma K) (vectGamma.object K V) ↔ Module.Finite K V :=
  (isKDualizableObject_one_vectGamma_iff K _).trans
    ⟨fun _ => Module.Finite.equiv (vectGamma.spaceObjectEquiv K V),
      fun _ => Module.Finite.equiv (vectGamma.spaceObjectEquiv K V).symm⟩

/-- The space of finitely supported functions on the natural numbers is not a 1-dualizable
object of the symmetric monoidal category of vector spaces. -/
theorem not_isKDualizableObject_one_vectGamma_object_finsupp :
    ¬ IsKDualizableObject 1 (vectGamma K)
      (vectGamma.object K (ModuleCat.of K (ULift.{u} ℕ →₀ K))) := fun h => by
  have := (isKDualizableObject_one_vectGamma_object_iff K _).1 h
  have hfin : Finite (ULift.{u} ℕ) :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K) (ι := ULift.{u} ℕ))
  exact not_finite (ULift.{u} ℕ)

end Vect

/-! ### The degrees differ: the line and the zero space -/

section ZeroLine

/-- Regarded as a symmetric monoidal 2-category with only identity 2-morphisms, the category
of the line and the zero space has 1-dualizable objects only: the line is the unit and the
zero space is its own dual. -/
theorem isKDualizableObject_one_extension_zeroLineGamma
    (x : ((zeroLineGamma ⋙ extensionFunctor 1).obj (1 : ℕ)).Obj) :
    IsKDualizableObject 1 (zeroLineGamma ⋙ extensionFunctor 1) x :=
  isKDualizableObject_of_isKDualizable isSymmetricMonoidal_zeroLineGamma_extension
    ((isKDualizable_one_iff _).2 admitsAdjoints_deloopingSpace_zeroLineGamma_extension) x

/-- In the same 2-category an object is 2-dualizable exactly when it is the line, the unit:
the evaluation and the coevaluation of the zero space, maps between the line and the zero
space, have no adjoints when the only 2-morphisms are identities. -/
theorem isKDualizableObject_two_extension_zeroLineGamma_iff
    (x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsKDualizableObject 2 (zeroLineGamma ⋙ extensionFunctor 1) x ↔
      zeroLineNerve.isLine x 0 1 = true := by
  refine ⟨fun h => (isFullyDualizable_extension_zeroLineGamma_iff x).1 h.isFullyDualizable,
    fun hx => ?_⟩
  have h := isKDualizableObject_of_const_point zeroLineGamma.unitMap
  have e : ((zeroLineGamma.unitMap.app (1 : ℕ)).app (op (zeroIndex 2))).app (op ⦋0⦌)
      PUnit.unit = x := zeroLineNerve.ext_one hx.symm
  rwa [e] at h

/-- In the same 2-category the 2-dualizable objects are exactly the fully dualizable ones. -/
theorem isKDualizableObject_two_iff_isFullyDualizable_extension_zeroLineGamma
    (x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsKDualizableObject 2 (zeroLineGamma ⋙ extensionFunctor 1) x ↔
      IsFullyDualizable (zeroLineGamma ⋙ extensionFunctor 1) x :=
  (isKDualizableObject_two_extension_zeroLineGamma_iff x).trans
    (isFullyDualizable_extension_zeroLineGamma_iff x).symm

/-- The zero space is a 1-dualizable object that is not 2-dualizable. -/
theorem isKDualizableObject_one_and_not_two_zeroPoint :
    IsKDualizableObject 1 (zeroLineGamma ⋙ extensionFunctor 1) (zeroLineNerve.zeroPoint 1) ∧
      ¬ IsKDualizableObject 2 (zeroLineGamma ⋙ extensionFunctor 1)
        (zeroLineNerve.zeroPoint 1) :=
  ⟨isKDualizableObject_one_extension_zeroLineGamma _, fun h =>
    not_isFullyDualizable_extension_zeroLineGamma_zeroPoint h.isFullyDualizable⟩

/-- The degrees differ: a 1-dualizable object need not be 2-dualizable. -/
theorem not_forall_isKDualizableObject_two_of_one :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (x : (A.obj (1 : ℕ)).Obj),
      IsKDualizableObject 1 A x → IsKDualizableObject 2 A x := fun h =>
  isKDualizableObject_one_and_not_two_zeroPoint.2
    (h _ _ isKDualizableObject_one_and_not_two_zeroPoint.1)

end ZeroLine

/-! ### The subcategory is a subobject -/

section Sign

/-- The subcategory that contains a dualizable object is a subobject, not only the source of
a symmetric monoidal functor. In the integers modulo 3 with every tuple identified with its
negative, the class of `1` and `2` is the image of the object `1` of the group of integers
modulo 3, a symmetric monoidal category with duals, so it is a fully dualizable object in the
sense of `IsFullyDualizable`. But it lies in no symmetric monoidal subcategory: over the
pair of this class with itself there are two different pairs, and a subcategory can keep
neither. So it is not `n`-dualizable, and on functors from `Γ` that are not symmetric monoidal
the two notions differ. -/
theorem isFullyDualizable_and_not_isKDualizableObject_signGamma_one (n : ℕ) :
    IsFullyDualizable (signGamma n) (signGamma.one n) ∧
      ¬ IsKDualizableObject n (signGamma n) (signGamma.one n) :=
  ⟨exists_isSymmetricMonoidal_hasDuals_signGamma_one n, fun ⟨D, ι, d, hι, hD, _, he⟩ =>
    not_exists_mono_isSymmetricMonoidal_signGamma_one n ⟨D, ι, d, hι, hD, he⟩⟩

/-- The functor that separates the two notions is outside the source's domain: the integers
modulo 3 up to sign are not symmetric monoidal. -/
theorem not_isSymmetricMonoidal_signGamma (n : ℕ) : ¬ IsSymmetricMonoidal (signGamma n) :=
  fun h => not_exists_mono_isSymmetricMonoidal_signGamma_one n
    ⟨signGamma n, 𝟙 _, signGamma.one n, inferInstance, h, IsEquivalentObj.refl _ _⟩

/-- In no degree is the class of `1` and `2` a dualizable object of the integers modulo 3 up
to sign. -/
theorem not_isKDualizableObject_signGamma_one (n k : ℕ) :
    ¬ IsKDualizableObject k (signGamma n) (signGamma.one n) := fun ⟨D, ι, d, hι, hD, _, he⟩ =>
  not_exists_mono_isSymmetricMonoidal_signGamma_one n ⟨D, ι, d, hι, hD, he⟩

end Sign

end HigherCat
