/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionHolonomic
import Canon.Lemmas.ClassicalLanglands.DModule.ExtensionDual
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleSections
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DualConnection
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityTriangulated
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# The dual of a simple connection is a simple connection

Let `M` be the cohomology in degree zero of the dual of a connection `L`. If over charts with `n`
coordinates its sections are the extensions of degree `n` of those of `L` by the operators, the
functions acting through the transpose, then `M` is a connection. If duality is concentrated in
degree zero and faithful on holonomic modules and `L` is simple and its own bidual, then `M` is
simple.

## Main results

* `ClassicalLanglands.isIntegrableConnection_of_dualExt`
* `ClassicalLanglands.isSimpleDModule_dual`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry TopologicalSpace Opposite Abelian

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {L M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **Sections given by the dual extensions of a connection form a connection.** -/
theorem isIntegrableConnection_of_dualExt (hM : isQuasicoherentDModule X M)
    (hL : IsIntegrableConnection L)
    (h : ∀ (U : X.left.Opens) (hU : IsAffineOpen U) (n : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin n)),
      haveI := hasExt_of_enoughInjectives.{u} (ModuleCat.{u} (differentialOperatorsOn X U))
      ∃ ε : dSections M U ≃+ FilteredAlgebra.DualExt.{u} (dSections L U) n, ∀ a x,
        ε (mulOn X U a • x) = (differentialFrameOn X hU c).transpose.coeff a • ε x) :
    IsIntegrableConnection M := by
  refine isIntegrableConnection_of_finite_charts hM fun U hU n c => ?_
  have := hasExt_of_enoughInjectives.{u} (ModuleCat.{u} (differentialOperatorsOn X U))
  have : IsNoetherianRing Γ(X.left, U) := isNoetherianRing_sections hU
  let Φ := differentialFrameOn X hU c
  let := Module.compHom (dSections L U) (mulOn X U)
  have : Module.Finite Γ(X.left, U) (dSections L U) :=
    Scheme.Modules.IsVectorBundle.moduleFinite hL hU
  have hfin := Φ.finite_dualExt_of_finite (M := dSections L U) fun a m =>
    (congrArg (· • m) (coe_differentialFrameOn_coeff X hU c a)).symm
  let := Module.compHom (FilteredAlgebra.DualExt.{u} (dSections L U) n) Φ.transpose.coeff
  obtain ⟨ε, hε⟩ := h U hU n c
  let : Module Γ(X.left, U) (dSections M U) := Module.compHom _ (mulOn X U)
  have := hfin
  have h := Module.Finite.equiv (({ ε with map_smul' := hε } :
    dSections M U ≃ₗ[Γ(X.left, U)] FilteredAlgebra.DualExt.{u} (dSections L U) n).symm)
  exact h

end ClassicalLanglands

namespace CategoryTheory

variable {C : Type*} [Category C] [Abelian C] {P : ObjectProperty C}

/-- An object whose dual, under a contravariant functor killing no non-zero map, is simple is
itself simple. -/
theorem ObjectProperty.simple_of_simple_dual [HasEqualizers P.FullSubcategory]
    [HasImages P.FullSubcategory] [P.ι.PreservesMonomorphisms] (Hol : ObjectProperty C)
    (F : Cᵒᵖ ⥤ C) [F.PreservesZeroMorphisms]
    (hfaith : ∀ {N N' : C} (g : N ⟶ N'), Hol N → Hol N' → F.map g.op = 0 → g = 0)
    (hF : ∀ N, Hol N → P (F.obj (op N))) {M : C} (hM : P M) (hMH : Hol M)
    (hsub : ∀ {K : C} (f : K ⟶ M) [Mono f], P K → Hol K ∧ Hol (cokernel f))
    {L : P.FullSubcategory} [Simple L] (e : F.obj (op M) ≅ L.obj) :
    Simple (⟨M, hM⟩ : P.FullSubcategory) := by
  refine ⟨fun {K} f hf => ⟨fun _ h0 => ?_, fun hne => ?_⟩⟩
  · have h1 : 𝟙 M = 0 := by
      subst h0
      have h := IsIso.inv_hom_id (0 : K ⟶ (⟨M, hM⟩ : P.FullSubcategory))
      rw [comp_zero] at h
      exact congr(($h).hom).symm
    have h2 : 𝟙 (F.obj (op M)) = 0 := by
      rw [← F.map_id, ← op_id, h1, op_zero, F.map_zero]
    refine id_nonzero L (ObjectProperty.hom_ext _ ?_)
    show 𝟙 L.obj = 0
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, h2, zero_comp, comp_zero]
  · have : Mono f.hom := P.ι.map_mono f
    obtain ⟨hK, hQ⟩ := hsub f.hom K.property
    let π := cokernel.π f.hom
    by_cases hπ : π = 0
    · have : Epi f.hom := Preadditive.epi_of_isZero_cokernel _ (IsZero.of_epi_eq_zero π hπ)
      have : IsIso (P.ι.map f) := isIso_of_mono_of_epi f.hom
      exact isIso_of_reflects_iso f P.ι
    · refine absurd (ObjectProperty.hom_ext _ (hfaith f.hom hK hMH ?_)) hne
      let a : (⟨_, hF _ hQ⟩ : P.FullSubcategory) ⟶ L :=
        ObjectProperty.homMk (F.map π.op ≫ e.hom)
      have ha : a ≠ 0 := fun h => hπ (hfaith π hMH hQ (by
        rw [← cancel_mono e.hom, zero_comp]
        exact congr(($h).hom)))
      have : Epi a := epi_of_nonzero_to_simple ha
      let b : L ⟶ ⟨_, hF _ hK⟩ := ObjectProperty.homMk (e.inv ≫ F.map f.hom.op)
      have h4 : a ≫ b = 0 := ObjectProperty.hom_ext _ (by
        show (F.map π.op ≫ e.hom) ≫ e.inv ≫ F.map f.hom.op = 0
        rw [Category.assoc, e.hom_inv_id_assoc, ← F.map_comp, ← op_comp, cokernel.condition,
          op_zero, F.map_zero])
      have h5 : b = 0 := (cancel_epi a).1 (h4.trans comp_zero.symm)
      rw [← cancel_epi e.inv, comp_zero]
      exact congr(($h5).hom)

end CategoryTheory

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {L M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **The dual of a simple connection is simple.** -/
theorem isSimpleDModule_dual
    (hdeg : ∀ N : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule N →
      ∀ n : ℤ, n ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj N)))))
    (hfaith : ∀ {N N' : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : N ⟶ N'),
      IsHolonomicDModule N → IsHolonomicDModule N' →
        (duality X).map ((DerivedCategory.singleFunctor _ 0).map g).op = 0 → g = 0)
    (hqc : ∀ N : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule N →
      isQuasicoherentDModule X ((DerivedCategory.homologyFunctor _ 0).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj N)))))
    (hM : IsHolonomicDModule M) (hL : IsSimpleDModule L)
    (e : (DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M))) ≅ L) :
    IsSimpleDModule M := by
  obtain ⟨hqcL, hs⟩ := hL
  refine ⟨hM.1.1, ObjectProperty.simple_of_simple_dual (P := isQuasicoherentDModule X)
    IsHolonomicDModule
    ((DerivedCategory.singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).op ⋙
      duality X ⋙ DerivedCategory.homologyFunctor _ 0)
    (fun g hN hN' hg => hfaith g hN hN' ?_) hqc hM.1.1 hM
    (fun f _ hK => have hK' := hM.of_mono f hK
      ⟨hK', isHolonomicDModule_cokernel f hK' hM⟩) (L := ⟨L, hqcL⟩) e⟩
  have := (DerivedCategory.isGE_iff _ 0).2 fun i hi => hdeg _ hN i hi.ne
  have := (DerivedCategory.isLE_iff _ 0).2 fun i hi => hdeg _ hN i hi.ne'
  have := (DerivedCategory.isGE_iff _ 0).2 fun i hi => hdeg _ hN' i hi.ne
  have := (DerivedCategory.isLE_iff _ 0).2 fun i hi => hdeg _ hN' i hi.ne'
  exact DerivedCategory.eq_zero_of_homologyFunctor_map_eq_zero _ hg

end ClassicalLanglands
