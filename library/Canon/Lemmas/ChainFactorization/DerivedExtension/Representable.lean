/-
Derived extensions at objects of a full subcategory and at objects without morphisms from it.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.TorHomology

/-!
# Representable functors and functors that vanish

The derived extension of a theory along a full inclusion has the values of the theory at the objects
of the subcategory and is h-split there.  It vanishes at objects that receive no morphism from the
subcategory.

## Main results

* `ChainFactorization.DerivedExtension.isHSplit_homPairing_obj`,
  `ChainFactorization.DerivedExtension.hasTor_obj_iff`
* `ChainFactorization.DerivedExtension.Pairing.isHSplit_of_subsingleton`,
  `ChainFactorization.DerivedExtension.hasTor_iff_of_subsingleton`
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ClosedSector
open StatementNotions.OpenModuli (isHSplit_of_splitting)
open scoped TensorProduct

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} {X X' X'' : ContravariantFunctor.{u, u, u, u} R A}
  {Y : ContravariantFunctor.{u, u, u, u} R B} {Φ : LeftModule.{u, u, u, u} R A}
  {Ψ : LeftModule.{u, u, u, u} R B} {H : ℤ → ModuleCat.{u} R}

section Representable

variable (s : Splitting f) (hf : ∀ a a' : A, Function.Bijective (f.map : (a ⟶ a') → _))

include s hf

/-- The derived tensor product with a representable functor is the value. -/
theorem hasTor_obj_iff (Q : FlatResolution R A) (a : A) :
    HasTor (homFunctor f (f.obj a)) Φ H ↔ HasHomology Φ.toComplexFamily a H := by
  let P := Q.functor.obj Φ
  have hη := quasiIso_inducedEta s P hf a
  have hε := Q.quasiIso_ε Φ a
  refine (hasHomology_iff_hasTor s Q (η := inducedEta s P)
    ⟨Q.isFlat Φ, Q.quasiIso_ε Φ, isPushforward_inducedModule s P⟩ (f.obj a)).symm.trans
      ⟨fun h => ?_, fun h => ?_⟩
  · exact HasHomology.map (HasHomology.comap (M := P.toComplexFamily) (a := a) h
      (inducedEta s P).app_mem hη) (Q.ε.app Φ).app_mem hε
  · exact HasHomology.map (N := (inducedModule s (RelMorphisms.top R A) P).toComplexFamily)
      (b := f.obj a) (h.comap (Q.ε.app Φ).app_mem hε) (inducedEta s P).app_mem hη

/-- Push-forwards are h-split at objects of the subcategory. -/
theorem isHSplit_homPairing_obj (a a' : A) : (homPairing s (f.obj a) (f.obj a')).IsHSplit :=
  fun M _ hM => (isSplit_homPairing_iff s _ _).2 (IsHomologyIso.of_comp_left
    (μ_comp_tensorD (inducedModule s (RelMorphisms.top R A) M) (f.obj a) (f.obj a'))
    (isHomologyIso_act _ (f.μ_mem a a') (isHSplit_of_splitting s a a'))
    (isHSplit_of_quasiIso' (quasiIso_inducedEta s M hf) hM a a'))

end Representable

/-- Tensor products with functors that vanish vanish. -/
theorem subsingleton_coendModule (h : ∀ a, Subsingleton (X.obj a)) :
    Subsingleton (coendModule X Φ) := by
  have e : (LinearMap.id : coendModule X Φ →ₗ[R] coendModule X Φ) = 0 :=
    coend_hom_ext fun a _ x _ y => by rw [(h a).elim x 0, map_zero, LinearMap.zero_apply]; rfl
  exact subsingleton_of_forall_eq 0 fun x => LinearMap.congr_fun e x

theorem isHomologyIso_of_subsingleton {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Subsingleton M] [Subsingleton N] {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    {g : M →ₗ[R] N} : IsHomologyIso dM dN g :=
  IsHomologyIso.of_bijective (LinearMap.ext fun _ => Subsingleton.elim _ _)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩

/-- Pairings of functors that vanish are h-split. -/
theorem Pairing.isHSplit_of_subsingleton {π : Pairing X X' X''}
    (h : (∀ a, Subsingleton (X.obj a)) ∨ ∀ a, Subsingleton (X'.obj a))
    (h'' : ∀ a, Subsingleton (X''.obj a)) : π.IsHSplit := fun M _ _ => by
  have := subsingleton_coendModule (Φ := M) h''
  have : Subsingleton (coendModule X M ⊗[R] coendModule X' M) := by
    rcases h with h | h
    · have := subsingleton_coendModule (Φ := M) h
      infer_instance
    · have := subsingleton_coendModule (Φ := M) h
      infer_instance
  exact isHomologyIso_of_subsingleton

/-- Derived tensor products with functors that vanish are all the same. -/
theorem hasTor_iff_of_subsingleton (Q : FlatResolution R A) (Q' : FlatResolution R B)
    (h : ∀ a, Subsingleton (X.obj a)) (h' : ∀ b, Subsingleton (Y.obj b)) :
    HasTor X Φ H ↔ HasTor Y Ψ H := by
  have := subsingleton_coendModule (Φ := Q.functor.obj Φ) h
  have := subsingleton_coendModule (Φ := Q'.functor.obj Ψ) h'
  exact (hasTor_iff Q (Q.isFlat Φ) (Q.quasiIso_ε Φ)).trans ((hasHomology_coendTensor_congr (g := 0)
    (fun _ => Submodule.zero_mem _) isHomologyIso_of_subsingleton).trans
      (hasTor_iff Q' (Q'.isFlat Ψ) (Q'.quasiIso_ε Ψ)).symm)

end ChainFactorization.DerivedExtension
