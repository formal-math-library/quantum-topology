import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.InfinityCat.ProjectionMap
import Canon.InfinityCat.StableTensorProduct

/-!
# Rigid symmetric monoidal infinity-categories

Let `A` be a presentable stable symmetric monoidal infinity-category.  The tensor product
`A ⊗ A` of presentable stable infinity-categories is again symmetric monoidal, with two symmetric
monoidal functors `a ↦ a ⊠ 1` and `a ↦ 1 ⊠ a` from `A`, and the multiplication `A ⊗ A ⟶ A` is
the symmetric monoidal functor that restricts to the identity along both.  Rigidity asks its
right adjoint to preserve colimits and to commute with the actions of `A` from the two sides.

## Main definitions

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsSelfTensorSquare`: two symmetric monoidal
  functors exhibit `A ⊗ A`.
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsMultiplication`: a functor out of the square
  is the multiplication.
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsRigid`: rigidity.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

variable (A : SymmetricMonoidalInfinityCategory.{u})

/-- The functors `i 0` and `i 1` from `A` to `B` *exhibit `B` as the tensor square `A ⊗ A`*.  For
presentably stable `A` this holds exactly when they are symmetric monoidal and exhibit `B` as the
tensor product (the coproduct) of two copies of `A` among the commutative algebras in presentable
stable infinity-categories (`InfinityCat.isSelfTensorSquare_iff_exists_isColimitCocone`), and every
such `A` has a tensor square (`InfinityCat.exists_isSelfTensorSquare`).

The definition says it by the exterior product: `B` is presentably stable symmetric monoidal, and
`(a, a') ↦ i 0 a ⊗ i 1 a'` exhibits its underlying infinity-category as the tensor product of two
copies of that of `A` among presentable stable infinity-categories.

See more: gaitsgory-rozenblyum-vol1 p.94
Convention: A ⊗ A is the tensor product of commutative algebras (GR 3.3.6), with monoidal structure fixed by the two functors and cocontinuity of its tensor product; it is unique up to equivalence, its existence is not assumed; A may be any symmetric monoidal ∞-category, presentably stable in the source. -/
def IsSelfTensorSquare (B : SymmetricMonoidalInfinityCategory.{u})
    (i : Fin 2 → (A.total ⟶ B.total)) : Prop :=
  B.IsPresentablyStableSymmetricMonoidal.{w} ∧
    ∃ (h : ∀ k, IsSymMonFunctor A.proj B.proj (i k))
      (T : (underlying B.proj : SSet.{u}) ⊗ (underlying B.proj : SSet.{u}) ⟶
        (underlying B.proj : SSet.{u})),
      B.IsTensorProduct T ∧
        IsStableTensorProduct.{w}
          (((underlyingMap (i 0) (h 0).1) ⊗ₘ (underlyingMap (i 1) (h 1).1)) ≫ T)

/-- A map `m : B ⟶ A` is a *multiplication* of `A`, for `i 0` and `i 1` exhibiting `B` as
`A ⊗ A`, if it is a symmetric monoidal functor whose underlying functor preserves small colimits
and whose composites with `i 0` and `i 1` are equivalent to the identity of `A` as symmetric
monoidal functors.  Its underlying functor is the one that the tensor product of `A` induces: for
presentably stable `A` a functor `A ⊗ A ⟶ A` that preserves small colimits is the tensor product on
exterior products, naturally, exactly when it is equivalent to that of `m`
(`InfinityCat.SymmetricMonoidalInfinityCategory.IsMultiplication.areNaturallyEquivalent_iff`).

See more: gaitsgory-rozenblyum-vol1 p.116
Convention: the multiplication is taken with its symmetric monoidal structure, by which it is a map of A-bimodules; small means `w`-small. -/
def IsMultiplication {B : SymmetricMonoidalInfinityCategory.{u}}
    (i : Fin 2 → (A.total ⟶ B.total)) (m : B.total ⟶ A.total) : Prop :=
  A.IsSelfTensorSquare.{w} B i ∧
    ∃ h : IsSymMonFunctor B.proj A.proj m,
      SSet.PreservesSmallColimits.{w} (underlyingMap m h.1) ∧
        ∀ k, AreNaturallyEquivalentOver A.proj (i k ≫ m) (𝟙 A.total)

/-- The right adjoint `R` of `m : B ⟶ A` is *continuous and linear along* `i` if it preserves
small colimits and, for all objects `a` and `b` of `A` and each `x = i k a`, some projection map
`R b ⊗ x ⟶ R (b ⊗ m x)` is an equivalence.  If the composites `i k ≫ m` are equivalent to the
identity these maps are the lax linearity of `R`, which is thereby strict. -/
def IsRigid.IsContinuousLinearAdjoint {B : SymmetricMonoidalInfinityCategory.{u}}
    {i : Fin 2 → (A.total ⟶ B.total)} (h : ∀ k, i k ≫ B.proj = A.proj) {m : B.total ⟶ A.total}
    (hm : IsSymmetricMonoidalFunctor B A m) {R : underlyingQCat A ⟶ underlyingQCat B}
    (adj : Adjunction (underlyingFunctor hm) R) : Prop :=
  SSet.PreservesSmallColimits.{w} R.hom ∧
    ∀ (k : Fin 2) (a b : (underlying A.proj : SSet.{u}) _⦋0⦌),
      ∃ (P : (underlyingQCat B).obj _⦋0⦌) (Q : (underlyingQCat A).obj _⦋0⦌)
        (d : Edge P (R.hom.app _ Q)),
        IsProjectionMap hm adj b ((underlyingMap (i k) (h k)).app _ a) d ∧ IsInvertibleEdge d

/-- A presentably stable symmetric monoidal infinity-category `A` is *rigid* if its unit object
is compact and the multiplication `m : A ⊗ A ⟶ A` has a right adjoint that preserves small
colimits and is strictly, not only laxly, linear for the actions of `A` from the left and from
the right, that is along `a ↦ a ⊠ 1` and `a ↦ 1 ⊠ a`. For a compactly generated `A` it does not
matter which tensor square, multiplication and right adjoint are taken:
`InfinityCat.SymmetricMonoidalInfinityCategory.isRigid_iff_forall_isMultiplication`.

See more: gaitsgory-rozenblyum-vol1 p.116
Convention: A is symmetric and A ⊗ A is any model, unique up to equivalence, whose existence is part of the condition; the left and right actions on it are tensoring with a ⊠ 1 and 1 ⊠ a; continuous is preserving small colimits; compact is ℵ₀-compact. -/
def IsRigid : Prop :=
  A.IsPresentablyStableSymmetricMonoidal.{w} ∧
    (∀ x, A.IsUnitObject x → SSet.IsCardinalCompact.{w} Cardinal.aleph0 x) ∧
    ∃ (B : SymmetricMonoidalInfinityCategory.{u}) (i : Fin 2 → (A.total ⟶ B.total))
      (h : ∀ k, i k ≫ B.proj = A.proj) (m : B.total ⟶ A.total)
      (hm : IsSymmetricMonoidalFunctor B A m) (R : underlyingQCat A ⟶ underlyingQCat B)
      (adj : Adjunction (underlyingFunctor hm) R),
      A.IsMultiplication.{w} i m ∧ IsRigid.IsContinuousLinearAdjoint.{w} A h hm adj

end SymmetricMonoidalInfinityCategory

end InfinityCat
