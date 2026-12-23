import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexCocone
import Canon.RingTheory.ReducedQuotient
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# The algebras of finite type over a reduced algebra and their reductions

An algebra of finite type with a map to a reduced algebra `A` has as reduction a reduced algebra
of finite type over `A`. The comma categories under an object `R₁` of this functor are the
categories on which the points with given reduction are shown to have contractible cone spaces.

## Main definitions

* `ReducedPoints.AlgebrasOver A`: the algebras of finite type over `A`.
* `ReducedPoints.toIndex A`: their reductions, as reduced algebras of finite type over `A`.
* `ReducedPoints.UnderIndex R₁`: the algebras over `A` with a map from `R₁` to their reductions,
  with `ReducedPoints.underIndexForget R₁` to all algebras over `A`.
-/

universe u

open CategoryTheory

noncomputable section

namespace ReducedPoints

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- An algebra of finite type, as an object of `Over A`. -/
def isFiniteTypeOver : ObjectProperty (Over A) := fun B => Algebra.FiniteType k B.left

/-- The algebras of finite type over `A`. -/
abbrev AlgebrasOver : Type (u + 1) := (isFiniteTypeOver A).FullSubcategory

variable [IsReduced A]

/-- The map of the reduction of an algebra over a reduced algebra. -/
def reductionHom (B : Over A) : (CommAlgCat.nilradicalReduction k).obj B.left →ₐ[k] A :=
  Ideal.Quotient.liftₐ (nilradical B.left) B.hom.hom fun _ hb =>
    ((mem_nilradical.1 hb).map B.hom.hom).eq_zero

@[simp]
theorem reductionHom_mk (B : Over A) (b : B.left) :
    reductionHom A B (Ideal.Quotient.mk (nilradical B.left) b) = B.hom.hom b :=
  rfl

/-- The reductions of the algebras over a reduced algebra, over it. -/
def reductionOver : Over A ⥤ Over A where
  obj B := Over.mk (CommAlgCat.ofHom (reductionHom A B) :
    (CommAlgCat.nilradicalReduction k).obj B.left ⟶ A)
  map {B C} f := Over.homMk ((CommAlgCat.nilradicalReduction k).map f.left)
    (CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k (AlgHom.ext fun b =>
      (congr(($(Over.w f)).hom b) : _))))
  map_id B := Over.OverMorphism.ext ((CommAlgCat.nilradicalReduction k).map_id B.left)
  map_comp f g := Over.OverMorphism.ext ((CommAlgCat.nilradicalReduction k).map_comp f.left g.left)

/-- The reduction of an algebra of finite type over a reduced algebra, as a reduced algebra of
finite type over it. -/
def toIndex : AlgebrasOver A ⥤ Index A :=
  (isIndex A).lift ((isFiniteTypeOver A).ι ⋙ reductionOver A) fun B =>
    ⟨@Algebra.FiniteType.of_surjective _ B.obj.left _ _ _ _ _ _ B.property
        (Ideal.Quotient.mkₐ k (nilradical B.obj.left)) (Ideal.Quotient.mkₐ_surjective k _),
      (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)⟩

variable {A}

/-- The algebras of finite type over `A` with a map from `R₁` to their reductions, over `A`. -/
abbrev UnderIndex (R₁ : Index A) : Type (u + 1) := StructuredArrow R₁ (toIndex A)

/-- The algebra over `A` of an object under `R₁`. -/
def underIndexForget (R₁ : Index A) : UnderIndex R₁ ⥤ Over A :=
  StructuredArrow.proj R₁ (toIndex A) ⋙ (isFiniteTypeOver A).ι

/-- The map from `R₁` to the reduction of an object under it. -/
def underIndexMap {R₁ : Index A} (z : UnderIndex R₁) :
    R₁.obj.left →ₐ[k] (CommAlgCat.nilradicalReduction k).obj z.right.obj.left :=
  z.hom.hom.left.hom

/-- The map from `R₁` lies over `A`. -/
theorem reductionHom_comp_underIndexMap {R₁ : Index A} (z : UnderIndex R₁) :
    (reductionHom A z.right.obj).comp (underIndexMap z) = R₁.obj.hom.hom :=
  congrArg CommAlgCat.Hom.hom (Over.w z.hom.hom)

/-- The maps from `R₁` are natural. -/
theorem underIndexMap_comp {R₁ : Index A} {z z' : UnderIndex R₁} (f : z ⟶ z') :
    ((CommAlgCat.nilradicalReduction k).map f.right.hom.left).hom.comp (underIndexMap z) =
      underIndexMap z' :=
  congrArg (fun g => g.hom.left.hom) (StructuredArrow.w f)

end ReducedPoints

end
