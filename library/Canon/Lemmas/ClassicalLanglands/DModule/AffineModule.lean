/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.AffineHom
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Module.FinitePresentation

/-!
# Coherent D-modules on an affine scheme from modules over the operators

On a smooth affine scheme every finitely presented module over the global differential operators
is the module of global sections of a coherent D-module: the cokernel of the map of free modules
given by a presentation.

## Main results

* `ClassicalLanglands.exists_hom_app_eq_top`: maps of global sections are induced.
* `ClassicalLanglands.exists_isCoherentDModule_linearEquiv`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- On an affine scheme a linear map of global sections is induced by a map of modules. -/
theorem exists_hom_app_eq_top (hT : IsAffineOpen (⊤ : X.left.Opens))
    (hM : isQuasicoherentDModule X M)
    (φ : sectionsModule X M ⊤ →ₗ[differentialOperatorsOn X ⊤] sectionsModule X N ⊤) :
    ∃ f : M ⟶ N, ∀ m, f.val.app (op ⊤) m = φ m := by
  obtain ⟨s, hs⟩ := exists_overApp_eq hT hM φ
  refine ⟨⟨PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (SheafOfModules.overApp s (le_top : V.unop ≤ ⊤)) (SheafOfModules.overApp_add s _))
      naturality := fun V V' i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m =>
        (SheafOfModules.overApp_map s (le_top : V.unop ≤ ⊤) le_top i.unop.le m).symm) }
    fun V P m => SheafOfModules.overApp_smul s (le_top : V.unop ≤ ⊤) P m⟩, hs⟩

/-- The free D-module on finitely many generators. -/
def freeModule (X : Over (Spec (CommRingCat.of k))) (n : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf X) :=
  ⨁ fun _ : Fin n => SheafOfModules.unit (differentialOperatorSheaf X)

/-- A free module of finite rank is quasi-coherent. -/
theorem isQuasicoherentDModule_freeModule (n : ℕ) :
    isQuasicoherentDModule X (freeModule X n) :=
  (isQuasicoherentDModule X).prop_of_iso (biproduct.isoProduct _).symm
    ((isQuasicoherentDModule X).prop_limit (Discrete.functor _) fun _ =>
      isQuasicoherentDModule_unit)

omit [CharZero k] [Smooth X.hom] in
/-- Maps of modules add on sections. -/
theorem app_sum {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (U : X.left.Opens)
    (y : sectionsModule X M U) :
    (∑ i ∈ s, f i).val.app (op U) y = ∑ i ∈ s, (f i).val.app (op U) y :=
  map_sum (AddMonoidHom.mk' (fun g : M ⟶ N => g.val.app (op U) y) fun _ _ => rfl) f s

/-- The inclusions of the summands of a free module, on sections. -/
def freeSectionsι (X : Over (Spec (CommRingCat.of k))) {n : ℕ} (i : Fin n) (U : X.left.Opens) :
    differentialOperatorsOn X U →ₗ[differentialOperatorsOn X U]
      sectionsModule X (freeModule X n) U :=
  dSectionsMap (biproduct.ι
    (fun _ : Fin n => SheafOfModules.unit (differentialOperatorSheaf X)) i) U

/-- The projections to the summands of a free module, on sections. -/
def freeSectionsπ (X : Over (Spec (CommRingCat.of k))) {n : ℕ} (i : Fin n) (U : X.left.Opens) :
    sectionsModule X (freeModule X n) U →ₗ[differentialOperatorsOn X U]
      differentialOperatorsOn X U :=
  dSectionsMap (biproduct.π
    (fun _ : Fin n => SheafOfModules.unit (differentialOperatorSheaf X)) i) U

/-- The sections on an open of a free module are the tuples of operators there. -/
def freeSections (X : Over (Spec (CommRingCat.of k))) (n : ℕ) (U : X.left.Opens) :
    (Fin n → differentialOperatorsOn X U) ≃ₗ[differentialOperatorsOn X U]
      sectionsModule X (freeModule X n) U :=
  LinearEquiv.ofLinearMap (∑ i, (freeSectionsι X i U).comp (LinearMap.proj i))
    (LinearMap.pi fun i => freeSectionsπ X i U)
    (LinearMap.ext fun y => by
      rw [LinearMap.comp_apply, LinearMap.sum_apply]
      have h := congr(($(biproduct.total (f := fun _ : Fin n => SheafOfModules.unit
        (differentialOperatorSheaf X)))).val.app (op U) y)
      refine Eq.trans ?_ h
      exact (app_sum (X := X) Finset.univ (fun j => biproduct.π (fun _ : Fin n =>
        SheafOfModules.unit (differentialOperatorSheaf X)) j ≫ biproduct.ι (fun _ : Fin n =>
          SheafOfModules.unit (differentialOperatorSheaf X)) j) U y).symm)
    (LinearMap.ext fun c => funext fun j => by
      rw [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, map_sum,
        Finset.sum_eq_single j]
      · exact congr(($(biproduct.ι_π_self (fun _ : Fin n => SheafOfModules.unit
          (differentialOperatorSheaf X)) j)).val.app (op U) (c j))
      · intro i _ hij
        exact congr(($(biproduct.ι_π_ne (fun _ : Fin n => SheafOfModules.unit
          (differentialOperatorSheaf X)) hij)).val.app (op U) (c i))
      · simp)

omit [Smooth X.hom] [CharZero k] in
/-- Over an affine open the kernel of the projection to a cokernel is the range of the map. -/
theorem app_cokernel_π_eq_zero_iff {U : X.left.Opens} (hU : IsAffineOpen U) (ψ : M ⟶ N)
    (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N)
    (x : sectionsModule X N U) :
    (cokernel.π ψ).val.app (op U) x = 0 ↔ ∃ y, ψ.val.app (op U) y = x := by
  refine ⟨fun hx => ?_, ?_⟩
  · let S := (ShortComplex.mk ψ (cokernel.π ψ) (cokernel.condition ψ)).map (forgetAction X)
    have : S.X₁.IsQuasicoherent := hM
    have : S.X₂.IsQuasicoherent := hN
    have : S.X₃.IsQuasicoherent := isQuasicoherentDModule_cokernel ψ hM hN
    exact Scheme.Modules.exists_app_eq_of_exact_of_isAffineOpen hU (S := S)
      ((ShortComplex.exact_cokernel ψ).map (forgetAction X)) x hx
  · rintro ⟨y, rfl⟩
    exact congr(($(cokernel.condition ψ)).val.app (op U) y)

/-- A finitely presented module over the global operators of a smooth affine scheme is the module
of global sections of a coherent D-module. -/
theorem exists_isCoherentDModule_linearEquiv (hT : IsAffineOpen (⊤ : X.left.Opens)) (P : Type u)
    [AddCommGroup P] [Module (differentialOperatorsOn X ⊤) P]
    [Module.FinitePresentation (differentialOperatorsOn X ⊤) P] :
    ∃ L : SheafOfModules.{u} (differentialOperatorSheaf X), IsCoherentDModule L ∧
      Nonempty (P ≃ₗ[differentialOperatorsOn X ⊤] sectionsModule X L ⊤) := by
  obtain ⟨n, m, b, a, hb, hab⟩ :=
    Module.FinitePresentation.exists_fin' (differentialOperatorsOn X ⊤) P
  let eₙ := freeSections X n ⊤
  let eₘ := freeSections X m ⊤
  obtain ⟨ψ, hψ⟩ := exists_hom_app_eq_top hT (isQuasicoherentDModule_freeModule m)
    (eₙ.toLinearMap ∘ₗ a ∘ₗ eₘ.symm.toLinearMap)
  have hL : isQuasicoherentDModule X (cokernel ψ) := isQuasicoherentDModule_cokernel ψ
    (isQuasicoherentDModule_freeModule m) (isQuasicoherentDModule_freeModule n)
  let π := dSectionsMap (cokernel.π ψ) ⊤
  let q := π ∘ₗ eₙ.toLinearMap
  have hq : Function.Surjective q :=
    (app_surjective_of_epi hT (cokernel.π ψ) (isQuasicoherentDModule_freeModule n) hL).comp
      eₙ.surjective
  have hker : LinearMap.ker q = LinearMap.range a := by
    ext c
    refine (app_cokernel_π_eq_zero_iff hT ψ (isQuasicoherentDModule_freeModule m)
      (isQuasicoherentDModule_freeModule n) (eₙ c)).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      exact ⟨eₘ.symm y, eₙ.injective ((hψ y).symm.trans hy)⟩
    · rintro ⟨d, rfl⟩
      exact ⟨eₘ d, (hψ _).trans (congrArg (fun z => eₙ (a z)) (eₘ.symm_apply_apply d))⟩
  have : Module.Finite (differentialOperatorsOn X ⊤) (sectionsModule X (cokernel ψ) ⊤) :=
    Module.Finite.of_surjective q hq
  exact ⟨cokernel ψ, ⟨hL, fun x => ⟨⊤, trivial, hT, this⟩⟩,
    ⟨(b.quotKerEquivOfSurjective hb).symm ≪≫ₗ Submodule.quotEquivOfEq _ _
      (hab.linearMap_ker_eq.trans hker.symm) ≪≫ₗ q.quotKerEquivOfSurjective hq⟩⟩

end ClassicalLanglands
