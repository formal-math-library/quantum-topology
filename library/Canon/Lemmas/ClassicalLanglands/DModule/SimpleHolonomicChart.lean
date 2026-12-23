/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.Inequality
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleSections
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Morphism
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedSupport
import Canon.Lemmas.ClassicalLanglands.LocalFrame.SubspaceSmooth
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# A simple holonomic D-module near a generic point of its support

A simple holonomic D-module on a separated smooth scheme has an affine open with coordinates
adapted to an integral closed subset on which its sections are killed by powers of the equations,
their kernel being a simple module over the operators of the subset, free of finite rank over the
functions.

## Main results

* `ClassicalLanglands.isCompact_inf_of_isAffineOpen`
* `ClassicalLanglands.exists_affineOpen_nontrivial_dSections`
* `ClassicalLanglands.exists_chart_of_isSimpleDModule`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- On a separated scheme two affine opens meet in a quasi-compact set. -/
theorem isCompact_inf_of_isAffineOpen [IsSeparated X.hom] {U V : X.left.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsCompact ((U ⊓ V : X.left.Opens) : Set X.left) := by
  have : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  exact (hU.inf hV).isCompact

variable [CharZero k]

/-- An operator on the functions of an affine open with coordinates as a differential operator
on it. -/
def operatorsOnEquiv {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    differentialOperators k Γ(X.left, U) ≃+* differentialOperatorsOn X U :=
  (AlgEquiv.ofBijective (evalOperators X hU.isCompact)
    (evalOperators_bijective X hU c)).symm.toRingEquiv

/-- Sections on an affine open with coordinates as a module over the operators on the functions. -/
abbrev sectionsOperatorsModule {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Module (differentialOperators k Γ(X.left, U)) (dSections M U) :=
  Module.compHom _ (operatorsOnEquiv hU c).toRingHom

variable [Smooth X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] in
/-- A simple D-module has sections on some affine open with coordinates. -/
theorem exists_affineOpen_nontrivial_dSections (hM : IsSimpleDModule M) :
    ∃ (U : X.left.affineOpens) (n : ℕ) (_ : CoordinateSystem k Γ(X.left, U.1) (Fin n)),
      Nontrivial (dSections M U.1) := by
  by_contra! h
  choose U hxU hU n c using fun x : X.left => exists_isAffineOpen_coordinateSystem X x
  obtain ⟨hqc, hsimple⟩ := hM
  have hz : IsZero M := isZero_of_subsingleton_dSections hqc U hU
    (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩)
    fun x => h ⟨U x, hU x⟩ _ (c x).some
  exact Simple.not_isZero (⟨M, hqc⟩ : DModule X)
    ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (hz.eq_of_src _ _)))

omit [Smooth X.hom] in
/-- Restriction to a basic open subset localises sections as modules over the operators on the
functions. -/
theorem isModuleLocalization_operators (hM : isQuasicoherentDModule X M) {U : X.left.Opens}
    (hU : IsAffineOpen U) {n m : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    (g : Γ(X.left, U)) (c' : CoordinateSystem k Γ(X.left, X.left.basicOpen g) (Fin m)) :
    letI := sectionsOperatorsModule hU c M
    letI := sectionsOperatorsModule (hU.basicOpen g) c' M
    letI := restrictionAlgebra X (X.left.basicOpen_le g)
    DifferentialFrame.IsModuleLocalization (Submonoid.powers g) c.differentialFrame
      (basicOpenCoordinates X hU g c).differentialFrame
      ((operatorsOnEquiv (hU.basicOpen g) c').symm.toRingHom.comp
        ((restrictOperators X (X.left.basicOpen_le g)).toRingHom.comp
          (operatorsOnEquiv hU c).toRingHom))
      (restrictModule X M (X.left.basicOpen_le g) : dSections M U →+ _) := by
  let := sectionsOperatorsModule hU c M
  let := sectionsOperatorsModule (hU.basicOpen g) c' M
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have h := isModuleLocalization_restriction X hU c g M hM
  let σ := operatorsOnEquiv (hU.basicOpen g) c'
  refine
    { isLocalization := h.isLocalization
      map_coeff := fun a => (congrArg σ.symm (restrictOperators_coeff X hU g c a)).trans
        (σ.symm_apply_apply _)
      map_op := fun i => (congrArg σ.symm (restrictOperators_op X hU g c i)).trans
        (σ.symm_apply_apply _)
      map_smul := fun P m => (h.map_smul _ m).trans
        (congrArg (· • restrictModule X M (X.left.basicOpen_le g) m)
          (σ.apply_symm_apply _).symm)
      surj := h.surj
      exists_of_eq_zero := h.exists_of_eq_zero }

omit [Smooth X.hom] in
/-- The bound on the characteristic variety of sections over the operators on the functions. -/
theorem hasCharDimLE_sectionsOperatorsModule {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    (h : (differentialFrameOn X hU c).HasCharDimLE (dSections M U) n) :
    letI := sectionsOperatorsModule hU c M
    c.differentialFrame.HasCharDimLE (dSections M U) n :=
  letI := sectionsOperatorsModule hU c M
  DifferentialFrame.HasCharDimLE.of_ringEquiv (Φ := c.differentialFrame)
    (Ψ := differentialFrameOn X hU c) (operatorsOnEquiv hU c) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) h

/-- The sections of a simple D-module form a simple module over the operators on the functions. -/
theorem isSimpleModule_sectionsOperatorsModule [IsSeparated X.hom] (hM : IsSimpleDModule M)
    {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) [Nontrivial (dSections M U)] :
    letI := sectionsOperatorsModule hU c M
    IsSimpleModule (differentialOperators k Γ(X.left, U)) (dSections M U) := by
  let := sectionsOperatorsModule hU c M
  have : RingHomSurjective (operatorsOnEquiv hU c).toRingHom :=
    ⟨(operatorsOnEquiv hU c).surjective⟩
  have := IsSimpleDModule.isSimpleModule_sectionsModule hU hM
    fun A hA => isCompact_inf_of_isAffineOpen hA hU
  exact (LinearMap.isSimpleModule_iff_of_bijective
    ({ toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      dSections M U →ₛₗ[(operatorsOnEquiv hU c).toRingHom] sectionsModule X M U)
    Function.bijective_id).2 this

/-- A simple module with small characteristic variety has a basic open subset with coordinates
adapted to a prime along which its localisations are torsion with a simple free kernel. -/
theorem exists_adapted_simple {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    [IsNoetherianRing A] {n : ℕ} (c : CoordinateSystem k A (Fin n)) {N : Type u} [AddCommGroup N]
    [Module (differentialOperators k A) N] [Nontrivial N]
    (hN : c.differentialFrame.HasCharDimLE N n) [IsSimpleModule (differentialOperators k A) N] :
    ∃ g : A, ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
      [IsLocalization.Away g B], ∃ (r d : ℕ) (c' : CoordinateSystem k B (Fin r ⊕ Fin d)),
        c'.subspaceIdeal.IsPrime ∧
          ∀ (ψ : differentialOperators k A →+* differentialOperators k B) (N' : Type u)
            [AddCommGroup N'] [Module (differentialOperators k B) N'] (ℓ : N →+ N'),
            DifferentialFrame.IsModuleLocalization (Submonoid.powers g) c.differentialFrame
              (c.localization (Submonoid.powers g) B).differentialFrame ψ ℓ →
            letI := CoordinateSystem.kernelModule c' N'
            Nontrivial N' ∧ c'.slice.IsTorsion N' ∧
              Module.Finite (B ⧸ c'.subspaceIdeal) (c'.slice.kernel N') ∧
              Module.Free (B ⧸ c'.subspaceIdeal) (c'.slice.kernel N') ∧
              IsSimpleModule (differentialOperators k (B ⧸ c'.subspaceIdeal))
                (c'.slice.kernel N') := by
  obtain ⟨p, hp, hpm, hmin⟩ :=
    DifferentialFrame.exists_minimal_prime_support (Φ := c.differentialFrame) (M := N)
  obtain ⟨g, r, d, _, hg, -, -, H⟩ := c.exists_adapted_support hN p hpm hmin
  refine ⟨g, fun B _ _ _ _ _ => ?_⟩
  obtain ⟨c', -, hJ, H'⟩ := H B
  refine ⟨r, d, c', hJ ▸ IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) B p hp
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime _).2 hg), fun ψ N' _ _ ℓ hℓ => ?_⟩
  obtain ⟨hnt, htor, -, hfin, hfree, hs⟩ := H' ψ N' ℓ hℓ
  exact ⟨hnt, htor, hfin, hfree, hs ‹_›⟩

/-- Near a generic point of the support of sections with small characteristic variety on an affine
open with coordinates there are adapted coordinates on which they are a connection. -/
theorem exists_adapted_chart (hM : isQuasicoherentDModule X M) {U : X.left.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    [Nontrivial (dSections M U)]
    (hchar : (differentialFrameOn X hU c).HasCharDimLE (dSections M U) n)
    (hsimple : letI := sectionsOperatorsModule hU c M
      IsSimpleModule (differentialOperators k Γ(X.left, U)) (dSections M U)) :
    ∃ (g : Γ(X.left, U)) (r d : ℕ)
      (c' : CoordinateSystem k Γ(X.left, X.left.basicOpen g) (Fin r ⊕ Fin d)),
      c'.subspaceIdeal.IsPrime ∧
        letI := sectionsOperatorsModule (hU.basicOpen g) (c'.reindex finSumFinEquiv) M
        letI := CoordinateSystem.kernelModule c' (dSections M (X.left.basicOpen g))
        Nontrivial (dSections M (X.left.basicOpen g)) ∧
          c'.slice.IsTorsion (dSections M (X.left.basicOpen g)) ∧
          Module.Finite (Γ(X.left, X.left.basicOpen g) ⧸ c'.subspaceIdeal)
            (c'.slice.kernel (dSections M (X.left.basicOpen g))) ∧
          Module.Free (Γ(X.left, X.left.basicOpen g) ⧸ c'.subspaceIdeal)
            (c'.slice.kernel (dSections M (X.left.basicOpen g))) ∧
          IsSimpleModule (differentialOperators k
              (Γ(X.left, X.left.basicOpen g) ⧸ c'.subspaceIdeal))
            (c'.slice.kernel (dSections M (X.left.basicOpen g))) := by
  let := sectionsOperatorsModule hU c M
  have : IsNoetherianRing Γ(X.left, U) := isNoetherianRing_sections hU
  have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
  obtain ⟨g, H⟩ := exists_adapted_simple c (N := dSections M U)
    (hasCharDimLE_sectionsOperatorsModule hU c hchar)
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have hloc : IsLocalization.Away g Γ(X.left, X.left.basicOpen g) := hU.isLocalization_basicOpen g
  refine (H Γ(X.left, X.left.basicOpen g)).elim fun r h => h.elim fun d h => h.elim fun c' h => ?_
  let := sectionsOperatorsModule (hU.basicOpen g) (c'.reindex finSumFinEquiv) M
  exact ⟨g, r, d, c', h.1, h.2 _ (dSections M (X.left.basicOpen g)) _
    (isModuleLocalization_operators hM hU c g (c'.reindex finSumFinEquiv))⟩

/-- **A simple holonomic D-module near a generic point of its support.** -/
theorem exists_chart_of_isSimpleDModule [IsSeparated X.hom] (hS : IsSimpleDModule M)
    (hhol : IsHolonomicDModule M) :
    ∃ (W : X.left.Opens) (hW : IsAffineOpen W) (r d : ℕ)
      (c : CoordinateSystem k Γ(X.left, W) (Fin r ⊕ Fin d)),
      c.subspaceIdeal.IsPrime ∧ Algebra.Smooth k (Γ(X.left, W) ⧸ c.subspaceIdeal) ∧
        letI := sectionsOperatorsModule hW (c.reindex finSumFinEquiv) M
        letI := CoordinateSystem.kernelModule c (dSections M W)
        Nontrivial (dSections M W) ∧ c.slice.IsTorsion (dSections M W) ∧
          Module.Finite (Γ(X.left, W) ⧸ c.subspaceIdeal) (c.slice.kernel (dSections M W)) ∧
          Module.Free (Γ(X.left, W) ⧸ c.subspaceIdeal) (c.slice.kernel (dSections M W)) ∧
          IsSimpleModule (differentialOperators k (Γ(X.left, W) ⧸ c.subspaceIdeal))
            (c.slice.kernel (dSections M W)) := by
  obtain ⟨U, n, c, hnt⟩ := exists_affineOpen_nontrivial_dSections hS
  obtain ⟨g, r, d, c', hprime, h⟩ := exists_adapted_chart hS.1 U.2 c
    ((isHolonomicDModule_iff.1 hhol).2 U n c) (isSimpleModule_sectionsOperatorsModule hS U.2 c)
  have : Algebra.Smooth k Γ(X.left, X.left.basicOpen g) := smooth_sections (k := k)
    (U.2.basicOpen g)
  exact ⟨X.left.basicOpen g, U.2.basicOpen g, r, d, c', hprime,
    c'.smooth_quotient_subspaceIdeal, h⟩

end ClassicalLanglands
