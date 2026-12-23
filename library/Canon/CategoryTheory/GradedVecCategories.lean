/-
The categories of finitely supported families of finite-dimensional complex vector spaces and
of finite-dimensional complex Hilbert spaces indexed by a set.
-/
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Canon.TensorCat.Unitary
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The categories `Vec_M` and `Vec†_M`

Let `M` be a set.  An object of `Vec†_M` is a family `X = (X_a)` of finite-dimensional complex
Hilbert spaces indexed by `M`, with `X_a = 0` for all but finitely many `a`; a morphism from `X`
to `Y` is a family of linear maps `f_a : X_a → Y_a`.  Morphisms are composed index by index, they
form a complex vector space, and every morphism `f` has an adjoint `f†`, the family of the
adjoints of the `f_a`.  A unitary isomorphism is an isomorphism whose inverse is its adjoint.
The category `Vec_M` is built in the same way from finite-dimensional complex vector spaces; it
has no adjoints.

## Main definitions

* `CategoryTheory.gradedVecCategories M`: the pair of `Vec†_M`, with its adjoints and its unitary
  isomorphisms, and `Vec_M`.

The types of objects `CategoryTheory.gradedVecCategories.HilbFamily M` and
`CategoryTheory.gradedVecCategories.VecFamily M` and their categories are stated before it.
-/

open CategoryTheory

universe w v

noncomputable section

namespace CategoryTheory

namespace gradedVecCategories

/-- The objects of `Vec†_M`: the families `X = (X_a)` indexed by `M` of finite-dimensional
complex Hilbert spaces, complex inner product spaces of finite dimension, such that `X_a` is the
zero space for all but finitely many `a`. -/
def HilbFamily (M : Type w) : Type (max w (v + 1)) :=
  Σ' (X : M → Type v) (_ : ∀ a, NormedAddCommGroup (X a)) (_ : ∀ a, InnerProductSpace ℂ (X a)),
    (∀ a, FiniteDimensional ℂ (X a)) ∧ {a | Nontrivial (X a)}.Finite

namespace HilbFamily

variable {M : Type w}

/-- The Hilbert space `X_a` of the family `X` at the index `a`. -/
def space (X : HilbFamily.{w, v} M) (a : M) : Type v :=
  X.1 a

instance (X : HilbFamily.{w, v} M) (a : M) : NormedAddCommGroup (X.space a) :=
  X.2.1 a

instance (X : HilbFamily.{w, v} M) (a : M) : InnerProductSpace ℂ (X.space a) :=
  X.2.2.1 a

instance (X : HilbFamily.{w, v} M) (a : M) : FiniteDimensional ℂ (X.space a) :=
  X.2.2.2.1 a

/-- The category `Vec†_M`: a morphism from `X` to `Y` is a family of linear maps
`f_a : X_a → Y_a`, the identity of `X` is the family of the identity maps, and morphisms are
composed index by index. -/
instance category : Category.{max w v} (HilbFamily.{w, v} M) where
  Hom X Y := ∀ a, X.space a →ₗ[ℂ] Y.space a
  id _ := fun _ => LinearMap.id
  comp f g := fun a => g a ∘ₗ f a

/-- The morphisms of `Vec†_M` from `X` to `Y` are added index by index. -/
instance preadditive : Preadditive (HilbFamily.{w, v} M) where
  homGroup X Y := Pi.addCommGroup (f := fun a => X.space a →ₗ[ℂ] Y.space a)
  add_comp _ _ _ f f' g := funext fun a => LinearMap.ext fun x => map_add (g a) (f a x) (f' a x)
  comp_add _ _ _ _ _ _ := funext fun _ => LinearMap.ext fun _ => rfl

/-- The morphisms of `Vec†_M` from `X` to `Y` form a complex vector space, a complex number
multiplying a family of linear maps index by index. -/
instance linear : Linear ℂ (HilbFamily.{w, v} M) where
  homModule X Y := Pi.module M (fun a => X.space a →ₗ[ℂ] Y.space a) ℂ
  smul_comp _ _ _ c f g := funext fun a => LinearMap.ext fun x => map_smul (g a) c (f a x)
  comp_smul _ _ _ _ _ _ := funext fun _ => LinearMap.ext fun _ => rfl

/-- The adjoint `f†` of a morphism `f` from `X` to `Y` of `Vec†_M`: the family of the adjoints
`(f_a)† : Y_a → X_a` of the linear maps `f_a` between Hilbert spaces.  It is conjugate-linear in
`f`. -/
def adjoint {X Y : HilbFamily.{w, v} M} : (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X) where
  toFun f := fun a => LinearMap.adjoint (f a)
  map_add' f g := funext fun a =>
    show LinearMap.adjoint (f a + g a) = LinearMap.adjoint (f a) + LinearMap.adjoint (g a) from
      map_add _ _ _
  map_smul' c f := funext fun a =>
    show LinearMap.adjoint (c • f a) = (starRingEnd ℂ) c • LinearMap.adjoint (f a) from
      LinearEquiv.map_smulₛₗ _ c (f a)

/-- The adjoints make `Vec†_M` a category with a dagger. -/
instance daggerCategory : TensorCat.DaggerCategory (HilbFamily.{w, v} M) where
  dagger := adjoint
  dagger_comp f g := funext fun a => LinearMap.adjoint_comp (g a) (f a)
  dagger_dagger f := funext fun a => LinearMap.adjoint_adjoint (f a)

end HilbFamily

/-- The objects of `Vec_M`: the families `X = (X_a)` indexed by `M` of finite-dimensional complex
vector spaces such that `X_a` is the zero space for all but finitely many `a`. -/
def VecFamily (M : Type w) : Type (max w (v + 1)) :=
  Σ' (X : M → Type v) (_ : ∀ a, AddCommGroup (X a)) (_ : ∀ a, Module ℂ (X a)),
    (∀ a, FiniteDimensional ℂ (X a)) ∧ {a | Nontrivial (X a)}.Finite

namespace VecFamily

variable {M : Type w}

/-- The vector space `X_a` of the family `X` at the index `a`. -/
def space (X : VecFamily.{w, v} M) (a : M) : Type v :=
  X.1 a

instance (X : VecFamily.{w, v} M) (a : M) : AddCommGroup (X.space a) :=
  X.2.1 a

instance (X : VecFamily.{w, v} M) (a : M) : Module ℂ (X.space a) :=
  X.2.2.1 a

/-- The category `Vec_M`: a morphism from `X` to `Y` is a family of linear maps
`f_a : X_a → Y_a`, the identity of `X` is the family of the identity maps, and morphisms are
composed index by index. -/
instance category : Category.{max w v} (VecFamily.{w, v} M) where
  Hom X Y := ∀ a, X.space a →ₗ[ℂ] Y.space a
  id _ := fun _ => LinearMap.id
  comp f g := fun a => g a ∘ₗ f a

/-- The morphisms of `Vec_M` from `X` to `Y` are added index by index. -/
instance preadditive : Preadditive (VecFamily.{w, v} M) where
  homGroup X Y := Pi.addCommGroup (f := fun a => X.space a →ₗ[ℂ] Y.space a)
  add_comp _ _ _ f f' g := funext fun a => LinearMap.ext fun x => map_add (g a) (f a x) (f' a x)
  comp_add _ _ _ _ _ _ := funext fun _ => LinearMap.ext fun _ => rfl

/-- The morphisms of `Vec_M` from `X` to `Y` form a complex vector space, a complex number
multiplying a family of linear maps index by index. -/
instance linear : Linear ℂ (VecFamily.{w, v} M) where
  homModule X Y := Pi.module M (fun a => X.space a →ₗ[ℂ] Y.space a) ℂ
  smul_comp _ _ _ c f g := funext fun a => LinearMap.ext fun x => map_smul (g a) c (f a x)
  comp_smul _ _ _ _ _ _ := funext fun _ => LinearMap.ext fun _ => rfl

end VecFamily

end gradedVecCategories

open gradedVecCategories in
/-- The categories `Vec†_M` and `Vec_M` of a set `M`, as a pair.

The first component is `Vec†_M`.  Its objects are the families `X = (X_a)` indexed by `M` of
finite-dimensional complex Hilbert spaces with `X_a = 0` for all but finitely many `a`
(`CategoryTheory.gradedVecCategories.HilbFamily`).  A morphism from `X` to `Y` is a family of
linear maps `f_a : X_a → Y_a`; morphisms are composed index by index, the identity of `X` is the
family of the identity maps, and the morphisms from `X` to `Y` form a complex vector space.  It
comes with the adjoint `f ↦ f†`, where `f†` is the family of the Hilbert space adjoints
`(f_a)† : Y_a → X_a`, and with the property of a morphism `f` of being a unitary isomorphism:
`f` is an isomorphism and its inverse is `f†`.

The second component is `Vec_M`, built in the same way from finite-dimensional complex vector
spaces (`CategoryTheory.gradedVecCategories.VecFamily`): families with `X_a = 0` for all but
finitely many `a`, families of linear maps composed index by index, and complex vector spaces of
morphisms.  It has no adjoint.

See more: kitaev-anyons p.96
See more: kitaev-anyons p.96
Convention: the value is the pair of `Vec†_M`, given with its adjoint and its unitary isomorphisms, and `Vec_M`, each a complex linear category; a Hilbert space of finite dimension is a complex inner product space of finite dimension, and the zero space is the one without two distinct elements. -/
def gradedVecCategories (M : Type w) :
    (Σ (C : LinearCat.{0, max w v, max w (v + 1)} ℂ) (_ : TensorCat.DaggerCategory C),
      ∀ ⦃X Y : C⦄, (X ⟶ Y) → Prop) × LinearCat.{0, max w v, max w (v + 1)} ℂ :=
  (⟨⟨HilbFamily.{w, v} M⟩, HilbFamily.daggerCategory,
      fun _ _ f => ∃ _ : IsIso f, inv f = TensorCat.DaggerCategory.dagger f⟩,
    ⟨VecFamily.{w, v} M⟩)

end CategoryTheory
