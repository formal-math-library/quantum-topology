import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Semisimple spherical categories

A set of objects represents the simple objects when composition through its members decomposes
every space of morphisms.  A non-degenerate spherical category with such a set is semisimple, and
a spherical fusion category when, moreover, there are only finitely many classes of simple
objects.

## Main definitions

* `CategoryTheory.IsSimpleRepresentatives`
* `CategoryTheory.PivotalCategory.IsSemisimpleSpherical`
* `CategoryTheory.PivotalCategory.IsSphericalFusion`
-/

noncomputable section

namespace CategoryTheory

open MonoidalCategory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] (k : Type w) [Field k] [Linear k C]

def IsScalarSimple (X : C) : Prop := Function.Bijective fun c : k => c • 𝟙 X

section OverUnit

variable [MonoidalCategory C]

def IsScalarSimpleOverUnit (X : C) : Prop :=
  (Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)) ∧ IsScalarSimple k X

end OverUnit

open scoped Classical in
def compSum (J : Set C) (X Y : C) :
    DirectSum J (fun a => TensorProduct k (X ⟶ a.1) (a.1 ⟶ Y)) →ₗ[k] (X ⟶ Y) :=
  DirectSum.toModule k J _ fun a => TensorProduct.lift (Linear.comp X a.1 Y)

/-- A set `J` of objects is a set of representatives of the simple objects when its members are
non-zero, no two different ones are isomorphic, and for all `X` and `Y` composition identifies
the sum over `a ∈ J` of `Hom(X, a) ⊗ Hom(a, Y)` with `Hom(X, Y)`.

See more: barrett-westbury-pl-invariants p.8
Convention: the part defined, where transpose-dual functors are in question, is only the choice of one simple object from each isomorphism class, stated as semisimplicity with chosen simples: for finite semisimple categories over an algebraically closed field these are exactly such choices. -/
def IsSimpleRepresentatives (J : Set C) : Prop :=
  (∀ a ∈ J, ¬IsZero a) ∧ J.Pairwise (fun a b => IsEmpty (a ≅ b)) ∧
    ∀ X Y : C, Function.Bijective (compSum k J X Y)

namespace PivotalCategory

variable [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

variable (C) in
/-- A semisimple spherical category: a non-degenerate spherical category over `k` in which some
set `J` of non-zero objects, no two different ones isomorphic, decomposes every space of
morphisms: for all `X` and `Y` composition through the members of `J` is a bijection onto
`X ⟶ Y`.

See more: barrett-westbury-pl-invariants p.8
See more: barrett-westbury-pl-invariants p.8 -/
class IsSemisimpleSpherical : Prop extends IsNondegenerateSpherical C k where
  exists_isSimpleRepresentatives : ∃ J : Set C, (∀ a ∈ J, ¬IsZero a) ∧
    J.Pairwise (fun a b => IsEmpty (a ≅ b)) ∧ ∀ X Y : C, Function.Bijective (compSum k J X Y)

variable (C) in
class IsSphericalFusion : Prop extends IsSemisimpleSpherical C k where
  finite_simples : ∃ S : Set C, S.Finite ∧ ∀ X : C, IsScalarSimple k X → ∃ a ∈ S, Nonempty (X ≅ a)

section SixJ

variable [IsNondegenerateSpherical C k]

variable (C) in
/-- In an additive spherical category over the field `k` every endomorphism of the unit object
is one scalar times the identity; `unitScalar` reads off this scalar, so that traces take values
in `k`.

See more: barrett-westbury-pl-invariants p.6
Convention: the source takes the field to be `End(e)` itself; here a field `k` is given whose multiples of the identity are all the endomorphisms of the unit, and this is the inverse of `t ↦ t • 𝟙`. -/
def unitScalar : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[k] k :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C)))
    (IsAdditiveSpherical.bijective_smul_id (C := C) (k := k))).symm

def homDualEquiv (A B : C) : (B ⟶ A) ≃ₗ[k] Module.Dual k (A ⟶ B) :=
  let P := (tracePairing k A B).compr₂ (unitScalar C k).toLinearMap
  haveI := IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k) B A
  have hP : Function.Injective P := (injective_iff_map_eq_zero _).2 fun f hf =>
    (IsNondegenerateSpherical.nondegenerate (C := C) (k := k) A B).1 f fun g => by
      simpa only [LinearMap.compr₂_apply, LinearEquiv.coe_coe, LinearMap.zero_apply,
        EmbeddingLike.map_eq_zero_iff, P] using LinearMap.congr_fun hf g
  have hP' : Function.Injective P.flip := (injective_iff_map_eq_zero _).2 fun g hg =>
    (IsNondegenerateSpherical.nondegenerate (C := C) (k := k) A B).2 g fun f => by
      simpa only [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
        LinearMap.zero_apply, EmbeddingLike.map_eq_zero_iff, P] using LinearMap.congr_fun hg f
  haveI : P.flip.IsPerfPair := .of_injective hP' (by rwa [LinearMap.flip_flip])
  P.flip.toPerfPair

/-- The partition function of the positively oriented labelled tetrahedron: the linear map
`Hom(f, d ⊗ b) ⊗ Hom(b, c ⊗ a) → Hom(e, d ⊗ c) ⊗ Hom(f, e ⊗ a)` that corresponds under the two
trace pairings to the functional taking `α, β, γ, δ` to the trace of the composite of `β`,
`d ◁ δ`, the associator, `α ▷ a` and `γ`, in this order.

See more: barrett-westbury-pl-invariants p.9
Convention: the category need not be strict, so the associator stands for the source's equality; `a, …, f` may be any objects; there is no quantum dimension factor, which enters the state sum as a weight of its own. -/
def sixjPlus (a b c d e f : C) :
    TensorProduct k (f ⟶ d ⊗ b) (b ⟶ c ⊗ a) →ₗ[k] TensorProduct k (e ⟶ d ⊗ c) (f ⟶ e ⊗ a) :=
  haveI := IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k) (d ⊗ c) e
  haveI := IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k) (e ⊗ a) f
  TensorProduct.map (homDualEquiv k (d ⊗ c) e).symm.toLinearMap
      (homDualEquiv k (e ⊗ a) f).symm.toLinearMap ∘ₗ
    (TensorProduct.dualDistribEquiv k (d ⊗ c ⟶ e) (e ⊗ a ⟶ f)).symm.toLinearMap ∘ₗ
    TensorProduct.lift (LinearMap.mk₂ k (fun (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) =>
      TensorProduct.lift (LinearMap.mk₂ k (fun (α : d ⊗ c ⟶ e) (γ : e ⊗ a ⟶ f) => unitScalar C k
        (leftTrace (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α ▷ a ≫ γ)))
        (by
          intros
          simp only [leftTrace, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
            Preadditive.comp_add, Category.assoc, MonoidalPreadditive.whiskerLeft_add,
            whiskerLeft_comp, map_add])
        (by
          intros
          simp only [leftTrace, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
            Linear.comp_smul, Category.assoc, MonoidalLinear.whiskerLeft_smul, whiskerLeft_comp,
            map_smul, smul_eq_mul])
        (by
          intros
          simp only [leftTrace, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
            MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp, map_add])
        (by
          intros
          simp only [leftTrace, Linear.comp_smul, Linear.smul_comp, Category.assoc,
            MonoidalLinear.whiskerLeft_smul, whiskerLeft_comp, map_smul, smul_eq_mul])))
      (by
        intros; ext
        simp only [leftTrace, Preadditive.add_comp, Category.assoc,
          MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp, Preadditive.comp_add, map_add,
          TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
          TensorProduct.curry_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          LinearMap.add_apply])
      (by
        intros; ext
        simp only [leftTrace, Linear.smul_comp, Category.assoc, MonoidalLinear.whiskerLeft_smul,
          whiskerLeft_comp, Linear.comp_smul, map_smul, smul_eq_mul,
          TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
          TensorProduct.curry_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          LinearMap.smul_apply])
      (by
        intros; ext
        simp only [leftTrace, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
          Preadditive.comp_add, Category.assoc, whiskerLeft_comp, map_add,
          TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
          TensorProduct.curry_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          LinearMap.add_apply])
      (by
        intros; ext
        simp only [leftTrace, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
          Category.assoc, whiskerLeft_comp, map_smul, smul_eq_mul,
          TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
          TensorProduct.curry_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          LinearMap.smul_apply]))

/-- The partition function of the negatively oriented labelled tetrahedron: the linear map
`Hom(e, d ⊗ c) ⊗ Hom(f, e ⊗ a) → Hom(f, d ⊗ b) ⊗ Hom(b, c ⊗ a)` that corresponds under the two
trace pairings to the functional taking `α, β, γ, δ` to the trace of the composite of `γ`,
`α ▷ a`, the associator, `d ◁ δ` and `β`, in this order.

See more: barrett-westbury-pl-invariants p.9
Convention: the category need not be strict, so the associator stands for the source's equality; `a, …, f` may be any objects; there is no quantum dimension factor, which enters the state sum as a weight of its own. -/
def sixjMinus (a b c d e f : C) :
    TensorProduct k (e ⟶ d ⊗ c) (f ⟶ e ⊗ a) →ₗ[k] TensorProduct k (f ⟶ d ⊗ b) (b ⟶ c ⊗ a) :=
  haveI := IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k) (d ⊗ b) f
  haveI := IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k) (c ⊗ a) b
  TensorProduct.map (homDualEquiv k (d ⊗ b) f).symm.toLinearMap
      (homDualEquiv k (c ⊗ a) b).symm.toLinearMap ∘ₗ
    (TensorProduct.dualDistribEquiv k (d ⊗ b ⟶ f) (c ⊗ a ⟶ b)).symm.toLinearMap ∘ₗ
    TensorProduct.lift (LinearMap.mk₂ k (fun (α : e ⟶ d ⊗ c) (γ : f ⟶ e ⊗ a) =>
      TensorProduct.lift (LinearMap.mk₂ k (fun (β : d ⊗ b ⟶ f) (δ : c ⊗ a ⟶ b) => unitScalar C k
        (leftTrace (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ ≫ β)))
        (by
          intros
          simp only [leftTrace, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
            MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp, map_add])
        (by
          intros
          simp only [leftTrace, Linear.comp_smul, Linear.smul_comp, Category.assoc,
            MonoidalLinear.whiskerLeft_smul, whiskerLeft_comp, map_smul, smul_eq_mul])
        (by
          intros
          simp only [leftTrace, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
            Preadditive.comp_add, Category.assoc, whiskerLeft_comp, map_add])
        (by
          intros
          simp only [leftTrace, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
            Linear.comp_smul, Category.assoc, whiskerLeft_comp, map_smul, smul_eq_mul])))
      (by
        intros; ext
        simp only [leftTrace, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
          Preadditive.comp_add, Category.assoc, MonoidalPreadditive.whiskerLeft_add,
          whiskerLeft_comp, map_add, TensorProduct.AlgebraTensorModule.curry_apply,
          LinearMap.restrictScalars_self, TensorProduct.curry_apply, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, LinearMap.add_apply])
      (by
        intros; ext
        simp only [leftTrace, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
          Linear.comp_smul, Category.assoc, MonoidalLinear.whiskerLeft_smul, whiskerLeft_comp,
          map_smul, smul_eq_mul, TensorProduct.AlgebraTensorModule.curry_apply,
          LinearMap.restrictScalars_self, TensorProduct.curry_apply, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, LinearMap.smul_apply])
      (by
        intros; ext
        simp only [leftTrace, Preadditive.add_comp, Category.assoc,
          MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp, Preadditive.comp_add, map_add,
          TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
          TensorProduct.curry_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          LinearMap.add_apply])
      (by
        intros; ext
        simp only [leftTrace, Linear.smul_comp, Category.assoc, MonoidalLinear.whiskerLeft_smul,
          whiskerLeft_comp, Linear.comp_smul, map_smul, smul_eq_mul,
          TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
          TensorProduct.curry_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          LinearMap.smul_apply]))

end SixJ

end PivotalCategory

end CategoryTheory
