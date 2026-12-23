import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedPushforward
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.RingTheory.Flat.Basic

/-!
# Inverse images of quasi-coherent modules and exactness along flat morphisms

The inverse image restricts to quasi-coherent modules, where it is left adjoint to the direct
image along a quasi-compact quasi-separated morphism; along a flat morphism it is exact.

## Main results

* `RingHom.IsBaseChangeMap.injective_of_flat`
* `Scheme.Modules.qcPullbackPushforwardAdjunction`, `Scheme.Modules.preservesHomology_qcPullback`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits TensorProduct

noncomputable section

namespace RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M N M' N' : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module S M']
  [AddCommGroup N'] [Module S N'] {u : M →+ M'} {v : N →+ N'}

/-- A flat base change of an injective map is injective. -/
theorem injective_of_flat (hφ : φ.Flat) (hu : φ.IsBaseChangeMap u) (hv : φ.IsBaseChangeMap v)
    (a : M →ₗ[R] N) (ha : Function.Injective a) (b : M' →ₗ[S] N')
    (hb : ∀ x, b (u x) = v (a x)) : Function.Injective b := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  let : Module R M' := Module.compHom M' φ
  let : Module R N' := Module.compHom N' φ
  have : IsScalarTower R S M' := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R S N' := .of_algebraMap_smul fun _ _ ↦ rfl
  let ul : M →ₗ[R] M' := { u with map_smul' := hu.map_smul }
  let vl : N →ₗ[R] N' := { v with map_smul' := hv.map_smul }
  have hu' : IsBaseChange S ul := hu.isBaseChange (φ := φ) rfl ul fun _ ↦ rfl
  have hv' : IsBaseChange S vl := hv.isBaseChange (φ := φ) rfl vl fun _ ↦ rfl
  have key : ∀ t, b (hu'.equiv t) = hv'.equiv (a.lTensor S t) := fun t ↦ by
    induction t with
    | zero => simp
    | tmul s m => simp [IsBaseChange.equiv_tmul, ul, vl, hb]
    | add x y hx hy => simp [hx, hy]
  intro x y hxy
  obtain ⟨s, rfl⟩ := hu'.equiv.surjective x
  obtain ⟨t, rfl⟩ := hu'.equiv.surjective y
  rw [key, key] at hxy
  rw [Module.Flat.lTensor_preserves_injective_linearMap a ha (hv'.equiv.injective hxy)]

end RingHom.IsBaseChangeMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The inverse image of quasi-coherent modules. -/
def qcPullback : (qcProp Y).FullSubcategory ⥤ (qcProp X).FullSubcategory :=
  (qcProp X).lift ((qcProp Y).ι ⋙ pullback f) fun M ↦ isQuasicoherent_pullback_obj f M.obj

/-- The inverse image is left adjoint to the direct image on quasi-coherent modules. -/
def qcPullbackPushforwardAdjunction [QuasiCompact f] [QuasiSeparated f] :
    qcPullback f ⊣ qcPushforward f :=
  (pullbackPushforwardAdjunction f).restrictFullyFaithful (qcProp Y).fullyFaithfulι
    (qcProp X).fullyFaithfulι (Iso.refl _) (Iso.refl _)

instance : (qcPullback f).Additive where
  map_add {_ _ φ ψ} := InducedCategory.hom_ext <| by
    have : (pullback f).Additive := (pullbackPushforwardAdjunction f).left_adjoint_additive
    exact (pullback f).map_add (f := φ.hom) (g := ψ.hom)

instance [Flat f] : (qcPullback f).PreservesMonomorphisms where
  preserves {M N} a _ := by
    have : Mono a.hom := inferInstanceAs (Mono ((qcProp Y).ι.map a))
    refine (qcProp X).ι.mono_of_mono_map ?_
    change Mono ((pullback f).map a.hom)
    refine Preadditive.mono_of_cancel_zero _ fun {P} ψ hψ ↦ hom_ext _ _ fun V ↦ ?_
    ext s
    choose W hW hW₁ using fun x : V ↦ show ∃ W : X.Opens, IsAffineOpen W ∧ x.1 ∈ W ∧ W ≤ V ∧
        ∃ U : Y.Opens, IsAffineOpen U ∧ W ≤ f ⁻¹ᵁ U by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x.1)) isOpen_univ
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x.1 ∈ ((V ⊓ f ⁻¹ᵁ U : X.Opens) : Set X) from ⟨x.2, hxU⟩) (V ⊓ f ⁻¹ᵁ U).isOpen
      exact ⟨W, hW, hxW, fun b hb ↦ (hle hb).1, U, hU, fun b hb ↦ (hle hb).2⟩
    let F : TopCat.Sheaf Ab X := ⟨_, ((pullback f).obj M.obj).isSheaf⟩
    refine F.eq_of_locally_eq' W V (fun x ↦ homOfLE (hW₁ x).2.1)
      (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hW₁ ⟨x, hx⟩).1⟩) _ _ fun x ↦ ?_
    obtain ⟨U, hU, hWU⟩ := (hW₁ x).2.2
    change ((pullback f).obj M.obj).res _ (ψ.app V s) =
      ((pullback f).obj M.obj).res (hW₁ x).2.1 ((0 : P ⟶ _).app V s)
    rw [res_app, res_app]
    let b : Γ((pullback f).obj M.obj, W x) →ₗ[Γ(X, W x)] Γ((pullback f).obj N.obj, W x) :=
      { toFun := ((pullback f).map a.hom).app (W x)
        map_add' := map_add _
        map_smul' := Hom.app_smul _ }
    let al : Γ(M.obj, U) →ₗ[Γ(Y, U)] Γ(N.obj, U) :=
      { toFun := a.hom.app U, map_add' := map_add _, map_smul' := Hom.app_smul _ }
    have hinj : Function.Injective b :=
      RingHom.IsBaseChangeMap.injective_of_flat (f.flat_appLE hU (hW x) hWU)
        (isBaseChangeMap_pullbackSection f M.obj hU (hW x) hWU)
        (isBaseChangeMap_pullbackSection f N.obj hU (hW x) hWU)
        al (app_injective_of_mono a.hom U) b fun m ↦ pullbackSection_naturality a.hom hWU m
    apply hinj
    exact congr(($hψ).app (W x) (P.res (hW₁ x).2.1 s)).trans (map_zero b).symm

/-- Inverse image along a flat morphism is exact on quasi-coherent modules. -/
theorem preservesHomology_qcPullback [QuasiCompact f] [QuasiSeparated f] [Flat f] :
    (qcPullback f).PreservesHomology := by
  have := (qcPullbackPushforwardAdjunction f).leftAdjoint_preservesColimits
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

end AlgebraicGeometry.Scheme.Modules
