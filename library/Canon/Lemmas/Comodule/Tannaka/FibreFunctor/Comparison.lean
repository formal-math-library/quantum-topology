/-
Fibre functors of an affine group over an algebraically closed field.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Comodule.Tannaka.FibreFunctor.FiniteType
import Canon.Lemmas.LinearAlgebra.TensorFunctionals
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Fibre functors are isomorphic to the forgetful functor

Over an algebraically closed field `k`, every linear monoidal functor from finite-dimensional
comodules over a finitely generated commutative Hopf algebra to finite-dimensional vector spaces
that respects the exchange of factors and keeps monomorphisms and epimorphisms is monoidally
isomorphic to the forgetful functor: the torsor of such isomorphisms has a `k`-point by the
Nullstellensatz.

* `FDComod.exists_algHom_regularValue`: the point of the torsor.
* `FDComod.pointTrans`: the comparison given by a point, monoidal.
* `FDComod.exists_monoidal_iso_forgetModule`: the isomorphism.
-/

open scoped TensorProduct Classical

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe u v

noncomputable section

namespace FDComod

open StableSub

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [Bialgebra k A]
variable (F : FDComod k A ⥤ ModuleCat.{u} k) [F.Monoidal] [F.Additive] [F.Linear k]

omit [F.Additive] [F.Linear k] in
/-- The algebra of a functor that respects the exchange of factors is commutative. -/
theorem regularValue_mul_comm
    (hF : ∀ (M N : FDComod k A) (x : F.obj M) (y : F.obj N),
      (F.map (flip M N)).hom ((μ F M N).hom (x ⊗ₜ y)) = (μ F N M).hom (y ⊗ₜ x))
    (a b : RegularValue F) : a * b = b * a := by
  obtain ⟨W, x, rfl⟩ := exists_eq_coeffClass F a
  obtain ⟨V, y, rfl⟩ := exists_eq_coeffClass F b
  rw [coeffClass_mul, coeffClass_mul, ← hF, coeffClass_map]
  exact congrArg (fun θ => coeffClass F _ θ _)
    (TensorProduct.ext' fun v w => mul_comm (W.counitFun w) (V.counitFun v))

omit [F.Additive] [F.Linear k] in
/-- The algebra of a fibre functor has a point with values in an algebraically closed field. -/
theorem exists_algHom_regularValue [IsAlgClosed k] [Algebra.FiniteType k A]
    [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] [∀ M, Module.Finite k (F.obj M)]
    (hF : ∀ (M N : FDComod k A) (x : F.obj M) (y : F.obj N),
      (F.map (flip M N)).hom ((μ F M N).hom (x ⊗ₜ y)) = (μ F N M).hom (y ⊗ₜ x)) :
    Nonempty (RegularValue F →ₐ[k] k) := by
  let _ : CommRing (RegularValue F) :=
    { (inferInstance : Ring (RegularValue F)) with mul_comm := regularValue_mul_comm F hF }
  have : Nontrivial (RegularValue F) := nontrivial_regularValue F
  have := finiteType_regularValue F
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (RegularValue F)
  let _ : Field (RegularValue F ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (RegularValue F ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have : Module.Finite k (RegularValue F ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (RegularValue F ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

variable (s : RegularValue F →ₐ[k] k)

/-- The vector of `M` with coordinates the values of a point at the classes of `x`. -/
def pointApp (M : FDComod k A) : F.obj M →ₗ[k] M :=
  (Module.evalEquiv k M).symm.toLinearMap ∘ₗ
    LinearMap.flip
      { toFun := fun ξ => s.toLinearMap ∘ₗ coeffClass F M ξ
        map_add' := fun ξ ξ' => LinearMap.ext fun x => by simp [coeffClass_add]
        map_smul' := fun c ξ => LinearMap.ext fun x => by simp [coeffClass_smul] }

theorem apply_pointApp (M : FDComod k A) (ξ : M →ₗ[k] k) (x : F.obj M) :
    ξ (pointApp F s M x) = s (coeffClass F M ξ x) :=
  Module.apply_evalEquiv_symm_apply k M ξ _

/-- The comparison of a functor with the forgetful functor given by a point. -/
def pointTrans : F ⟶ forgetModule where
  app M := ModuleCat.ofHom (pointApp F s M)
  naturality M N g := ModuleCat.hom_ext <| LinearMap.ext fun x => by
    change pointApp F s N ((F.map g).hom x) = Hom.toLinearMap g (pointApp F s M x)
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k (V := N) _).1 fun ξ => ?_)
    rw [map_sub, sub_eq_zero, apply_pointApp, coeffClass_map]
    exact (apply_pointApp F s M (ξ ∘ₗ Hom.toLinearMap g) x).symm

/-- The comparison given by a point is monoidal. -/
instance isMonoidal_pointTrans : NatTrans.IsMonoidal (pointTrans F s) where
  unit := ModuleCat.hom_ext <| LinearMap.ext_ring <| by
    change pointApp F s (𝟙_ (FDComod k A)) ((ε F).hom (1 : k)) = (1 : k)
    exact (apply_pointApp F s (𝟙_ (FDComod k A)) LinearMap.id _).trans
      ((congrArg s (one_eq_coeffClass F).symm).trans (map_one s))
  tensor M N := ModuleCat.hom_ext <| TensorProduct.ext' fun x y => by
    refine Module.eq_of_forall_mul'_map_eq fun ξ ζ => ?_
    change tensorFun ξ ζ (pointApp F s (M ⊗ N) ((μ F M N).hom (x ⊗ₜ y))) =
      ξ (pointApp F s M x) * ζ (pointApp F s N y)
    rw [apply_pointApp, apply_pointApp, apply_pointApp, ← map_mul, coeffClass_mul]

end Bialgebra

section Hopf

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Every fibre functor on the finite-dimensional comodules of a finitely generated commutative
Hopf algebra over an algebraically closed field is monoidally isomorphic to the forgetful
functor. -/
theorem exists_monoidal_iso_forgetModule [IsAlgClosed k] [Algebra.FiniteType k A]
    (F : FDComod k A ⥤ ModuleCat.{u} k) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] [∀ M, Module.Finite k (F.obj M)]
    (hF : ∀ (M N : FDComod k A) (x : F.obj M) (y : F.obj N),
      (F.map (flip M N)).hom ((μ F M N).hom (x ⊗ₜ y)) = (μ F N M).hom (y ⊗ₜ x)) :
    ∃ e : F ≅ forgetModule, NatTrans.IsMonoidal e.hom := by
  obtain ⟨s⟩ := exists_algHom_regularValue F hF
  let _ : RightRigidCategory (FDComod k A) := { rightDual := fun M => (nonempty_hasRightDual M).some }
  have := NatTrans.IsMonoidal.isIso_of_rightRigid (pointTrans F s)
  exact ⟨asIso (pointTrans F s), isMonoidal_pointTrans F s⟩

end Hopf

end FDComod
