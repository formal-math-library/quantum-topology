import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Sections
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Support
import Mathlib.RingTheory.Flat.Localization

/-!
# Flatness of a quasi-coherent module through affine sections

The stalk of a quasi-coherent module at a point of an affine open is the localisation of the
sections at the prime of the point. Hence a module is flat over the base exactly when its
sections on the members of an affine cover are flat, and then its sections on every affine open
are.

## Main results

* `AlgebraicGeometry.Scheme.Modules.flat_sections_of_isFlatOver`: sections on affine opens of a
  flat module are flat.
* `AlgebraicGeometry.Scheme.Modules.isFlatOver_of_flat_sections`: flat sections on an affine cover
  give a flat module.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) {M : X.Modules}

/-- The base acts on the sections over an open through `baseToSections`. -/
abbrev sectionsModuleOver (M : X.Modules) (U : X.Opens) : Module A Γ(M, U) :=
  Module.compHom Γ(M, U) (baseToSections f U).hom

/-- The stalk as a module over the sections of an open containing the point. -/
abbrev stalkModuleSections (M : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) :
    Module Γ(X, U) (M.presheaf.stalk x) :=
  letI : Module ↑(X.presheaf.stalk x) ↑(M.presheaf.stalk x) :=
    presheafStalkModule (R := X.presheaf) M.val x
  Module.compHom _ (X.presheaf.germ U x hx).hom

/-- The germ at `x` of sections over `U`, linear over the functions on `U`. -/
def germLinearMap (M : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) :
    letI := stalkModuleSections M hx
    Γ(M, U) →ₗ[Γ(X, U)] M.presheaf.stalk x :=
  letI := stalkModuleSections M hx
  { toFun := M.presheaf.germ U x hx
    map_add' := map_add (M.presheaf.germ U x hx).hom
    map_smul' := fun r s ↦ PresheafOfModules.germ_smul (R := X.presheaf) M.val x U hx r s }

variable [M.IsQuasicoherent]

/-- The stalk of a quasi-coherent module at a point of an affine open is the localisation of the
sections at the prime of the point. -/
theorem isLocalizedModule_germLinearMap {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    letI := stalkModuleSections M hx
    IsLocalizedModule (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (germLinearMap M hx) := by
  let : Module ↑(X.presheaf.stalk x) ↑(M.presheaf.stalk x) :=
    presheafStalkModule (R := X.presheaf) M.val x
  let := stalkModuleSections M hx
  have hloc := isLocalizingOn_of_isAffineOpen (M := M) hU
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun a ↦ ?_, fun {t₁ t₂} h ↦ ?_⟩
  · have hu : IsUnit (X.presheaf.germ U x hx g) :=
      (X.mem_basicOpen g x hx).1 ((notMem_primeIdealOf_iff hU hx g).1 hg)
    rw [Module.End.isUnit_iff]
    exact ⟨fun a b hab ↦ hu.smul_left_cancel.1 hab, fun b ↦ ⟨hu.unit⁻¹.1 • b,
      show X.presheaf.germ U x hx g • hu.unit⁻¹.1 • b = b by
        rw [smul_smul, IsUnit.mul_val_inv, one_smul]⟩⟩
  · obtain ⟨W, hxW, s, rfl⟩ := M.presheaf.exists_germ_eq a
    obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
    obtain ⟨n, t, ht⟩ := hloc.exists_lift g (M.res hgW s)
    have hg := (notMem_primeIdealOf_iff hU hx g).2 hxg
    refine ⟨⟨t, ⟨g ^ n, pow_mem (show g ∈ Ideal.primeCompl _ from hg) n⟩⟩, ?_⟩
    show X.presheaf.germ U x hx (g ^ n) • M.presheaf.germ W x hxW s = M.presheaf.germ U x hx t
    rw [← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (X.basicOpen_le g)) x hxg t,
      ← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE hgW) x hxg s,
      ← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (X.basicOpen_le g)) x hxg (g ^ n),
      map_pow (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom]
    refine ((PresheafOfModules.germ_smul (R := X.presheaf) M.val x _ hxg _ _).symm).trans ?_
    exact congrArg (M.presheaf.germ (X.basicOpen g) x hxg) ht.symm
  · obtain ⟨W, hxW, i, j, he⟩ := M.presheaf.germ_eq x hx hx t₁ t₂ h
    obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
    obtain ⟨n, hn⟩ := hloc.exists_torsion g (t₁ - t₂) (by
      rw [← res_res (show W ≤ U from i.le) hgW]
      have h₁ : M.res (show W ≤ U from i.le) t₁ = M.res (show W ≤ U from i.le) t₂ := he
      have h₂ : M.res (show W ≤ U from i.le) (t₁ - t₂) = 0 :=
        (map_sub (M.presheaf.map _).hom t₁ t₂).trans (sub_eq_zero.2 h₁)
      rw [h₂]
      exact map_zero _)
    have hg := (notMem_primeIdealOf_iff hU hx g).2 hxg
    exact ⟨⟨g ^ n, pow_mem (show g ∈ Ideal.primeCompl _ from hg) n⟩,
      sub_eq_zero.1 ((smul_sub (g ^ n) t₁ t₂).symm.trans hn)⟩

omit [M.IsQuasicoherent] in
/-- The action of the base on a stalk factors through every open containing the point. -/
theorem stalkModuleOver_smul {U : X.Opens} {x : X} (hx : x ∈ U) (a : A)
    (m : M.presheaf.stalk x) :
    letI := stalkModuleOver f M x
    letI := stalkModuleSections M hx
    a • m = baseToSections f U a • m := by
  let : Module ↑(X.presheaf.stalk x) ↑(M.presheaf.stalk x) :=
    presheafStalkModule (R := X.presheaf) M.val x
  show toStalkHom f x a • m = X.presheaf.germ U x hx (baseToSections f U a) • m
  have h := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (le_top : U ≤ ⊤)) x hx
    (baseToSections f ⊤ a)
  rw [baseToSections_res f le_top a] at h
  rw [h]
  congr 1
  simp only [toStalkHom, baseToSections, ConcreteCategory.comp_apply, Scheme.Hom.appTop]
  simp
  rfl

/-- The sections of a flat quasi-coherent module on an affine open are flat over the base. -/
theorem flat_sections_of_isFlatOver (hM : IsFlatOverSpec f M) {U : X.Opens} (hU : IsAffineOpen U) :
    letI := sectionsModuleOver f M U
    Module.Flat A Γ(M, U) := by
  let := sectionsModuleOver f M U
  let : Algebra A Γ(X, U) := (baseToSections f U).hom.toAlgebra
  have : IsScalarTower A Γ(X, U) Γ(M, U) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  refine Module.flat_of_isLocalized_maximal (R := A) Γ(X, U) Γ(M, U)
    (fun P _ ↦ LocalizedModule P.primeCompl Γ(M, U))
    (fun P _ ↦ LocalizedModule.mkLinearMap P.primeCompl Γ(M, U)) fun P hP ↦ ?_
  let p : PrimeSpectrum Γ(X, U) := ⟨P, hP.isPrime⟩
  have hx : hU.fromSpec p ∈ U := by
    have h : hU.fromSpec p ∈ hU.fromSpec.opensRange := ⟨p, rfl⟩
    rwa [hU.opensRange_fromSpec] at h
  have hprime : (hU.primeIdealOf ⟨hU.fromSpec p, hx⟩).asIdeal = P :=
    congrArg PrimeSpectrum.asIdeal
      (hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨hU.fromSpec p, hx⟩))
  let := stalkModuleOver f M (hU.fromSpec p)
  let := stalkModuleSections M hx
  have : IsScalarTower A Γ(X, U) (M.presheaf.stalk (hU.fromSpec p)) :=
    IsScalarTower.of_algebraMap_smul fun a m ↦ (stalkModuleOver_smul f hx a m).symm
  have : IsLocalizedModule P.primeCompl (germLinearMap M hx) := by
    have h := isLocalizedModule_germLinearMap (M := M) hU hx
    simp only [hprime] at h
    exact h
  have := hM (hU.fromSpec p)
  exact Module.Flat.of_linearEquiv
    ((IsLocalizedModule.iso P.primeCompl (germLinearMap M hx)).restrictScalars A)

/-- A quasi-coherent module with flat sections on an affine cover is flat. -/
theorem isFlatOver_of_flat_sections
    (h : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      letI := sectionsModuleOver f M U
      Module.Flat A Γ(M, U)) : IsFlatOverSpec f M := by
  intro x
  obtain ⟨U, hU, hx, hflat⟩ := h x
  let := sectionsModuleOver f M U
  let : Algebra A Γ(X, U) := (baseToSections f U).hom.toAlgebra
  have : IsScalarTower A Γ(X, U) Γ(M, U) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let := stalkModuleOver f M x
  let := stalkModuleSections M hx
  have : IsScalarTower A Γ(X, U) (M.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun a m ↦ (stalkModuleOver_smul f hx a m).symm
  have := isLocalizedModule_germLinearMap (M := M) hU hx
  let T := (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have : Module.Flat A (LocalizedModule T Γ(M, U)) := by
    simp_rw [Module.Flat.iff_lTensor_injectiveₛ, ← TensorProduct.AlgebraTensorModule.coe_lTensor
      (A := Γ(X, U))] at hflat ⊢
    intro P _ _ N
    have hinj := IsLocalizedModule.map_injective T
      (TensorProduct.AlgebraTensorModule.rTensor A N
        (LocalizedModule.mkLinearMap T Γ(M, U)))
      (TensorProduct.AlgebraTensorModule.rTensor A P
        (LocalizedModule.mkLinearMap T Γ(M, U))) _ (hflat N)
    rwa [IsLocalizedModule.map_lTensor] at hinj
  exact Module.Flat.of_linearEquiv
    ((IsLocalizedModule.iso T (germLinearMap M hx)).restrictScalars A).symm

end AlgebraicGeometry.Scheme.Modules
