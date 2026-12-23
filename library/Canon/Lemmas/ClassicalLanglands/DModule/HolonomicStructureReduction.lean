/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ClassificationConverse
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionDualIso
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageConnection
import Canon.Lemmas.ClassicalLanglands.DModule.DualDirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.DualityConcentration
import Canon.Lemmas.ClassicalLanglands.DModule.HolonomicSerre
import Canon.Lemmas.ClassicalLanglands.DModule.IsoAway
import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.DModule.QuasicoherentHomology
import Canon.Lemmas.ClassicalLanglands.DModule.TransferCharts
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityTriangulated
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The structure theorem from properties of direct images and duality

The inequality of Bernstein, the Serre property, finite length and the classification of simple
holonomic D-modules follow once duality keeps holonomic modules and is given on charts by the
extensions by the operators: direct images of connections along affine immersions are generated
along the subscheme, and biduality holds for coherent modules.

## Main results

* `ClassicalLanglands.isExtensionPair_directImage`
* `ClassicalLanglands.holonomic_structure_of_directImage`
-/

universe w w' u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace
open DerivedCategory (homologyFunctor singleFunctor)

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

variable [IsAlgClosed k] [Smooth Z.hom] [ConnectedSpace Z.left]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

/-- **The extension pair of a simple connection.** -/
theorem isExtensionPair_directImage (f : Z ⟶ X) [IsImmersion f.left] [IsAffineHom f.left]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z))}
    {L L' : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (e : K ≅ (singleFunctor _ 0).obj L')
    (hL : IsIntegrableConnection L) (hLs : IsSimpleDModule L) (hL' : IsIntegrableConnection L')
    (hdual : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule M →
      IsHolonomicDModule ((homologyFunctor _ 0).obj
        ((duality X).obj (op ((singleFunctor _ 0).obj M)))))
    (hgen : ∀ U (hU : IsAffineOpen U) (hV : IsAffineOpen (f.left ⁻¹ᵁ U)) (r d : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)), U ≤ f.left.coborderRange →
      RingHom.ker (preimageSections f U) = c.subspaceIdeal →
        IsGeneratedAlong f ((homologyFunctor _ 0).obj ((duality X).obj
          (op ((directImage f).obj ((singleFunctor _ 0).obj L'))))) L hU hV c) :
    (∀ i : ℤ, i ≠ 0 →
      IsZero ((homologyFunctor _ i).obj ((duality X).obj (op ((directImage f).obj K)))) ∧
        IsZero ((homologyFunctor _ i).obj ((directImage f).obj ((singleFunctor _ 0).obj L)))) ∧
      IsExtensionPair f
        ((homologyFunctor _ 0).obj ((duality X).obj (op ((directImage f).obj K))))
        ((homologyFunctor _ 0).obj ((directImage f).obj ((singleFunctor _ 0).obj L))) := by
  have := irreducibleSpace_of_smooth (X := Z)
  have hf := hasTransferCharts f
  have hpush := fun (M : SheafOfModules.{u} (differentialOperatorSheaf Z))
      (_ : IsIntegrableConnection M) U (hU : IsAffineOpen U) (hV : IsAffineOpen (f.left ⁻¹ᵁ U))
      (r d : ℕ) c hb hc => isGeneratedAlong_pushforwardModules f M hU hV hb (r := r) (d := d) c hc
  let Q := (directImage f).obj ((singleFunctor _ 0).obj L)
  let Q'' := (directImage f).obj ((singleFunctor _ 0).obj L')
  let Q' := (directImage f).obj K
  let eQ : Q' ≅ Q'' := (directImage f).mapIso e
  have hQzero : ∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor _ i).obj Q) := fun i hi =>
    isZero_homology_directImage_of_ne_zero hf hL.isQuasicoherentDModule hi
  have hQqc := isQuasicoherentDModule_homology_directImage hf hL.isQuasicoherentDModule
  have hhol'' := isHolonomicDModule_homology_directImage hf hL' (hpush L' hL')
  have hdeg : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule M →
      ∀ n : ℤ, n ≠ 0 → IsZero ((homologyFunctor _ n).obj
        ((duality X).obj (op ((singleFunctor _ 0).obj M)))) :=
    fun M hM n hn => isZero_homology_duality_single hM hn
  let eH := (homologyFunctor _ 0).mapIso eQ
  have hQ' : ∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor _ i).obj Q') := fun i hi =>
    (isZero_homology_directImage_of_ne_zero hf hL'.isQuasicoherentDModule hi).of_iso
      ((homologyFunctor _ i).mapIso eQ)
  have hhol : IsHolonomicDModule ((homologyFunctor _ 0).obj Q') :=
    (IsHolonomicDModule (X := X)).prop_of_iso eH.symm hhol''
  obtain ⟨a⟩ := DerivedCategory.nonempty_iso_singleFunctor_homology Q' hQ'
  refine isExtensionPair_of_duality f Q Q' hQzero hQ' hhol hdeg hdual ?_
    (fun V => injective_val_map_of_iso eH.symm inf_le_left
      (injective_restriction_homology_directImage hf hL' V))
    hQqc (fun hle hV => bijective_restriction_homology_directImage hf hL hle hV)
    (nontrivial_sectionsModule_homology_directImage hf hL (hpush L hL) hLs)
    (exists_isSimpleModule_sectionsModule_homology_directImage hf hL (hpush L hL) hLs) ?_
  · have := isIso_biduality_app_single _ hhol.1 0
    let b := asIso ((biduality X).app ((singleFunctor _ 0).obj ((homologyFunctor _ 0).obj Q')))
    exact ⟨((duality X).rightOp ⋙ duality X).mapIso a ≪≫ b.symm ≪≫ a.symm⟩
  · let eA := (homologyFunctor _ 0).mapIso ((duality X).mapIso eQ.op.symm)
    obtain ⟨a'⟩ := DerivedCategory.nonempty_iso_singleFunctor_homology Q''
      fun i hi => isZero_homology_directImage_of_ne_zero hf hL'.isQuasicoherentDModule hi
    let eA' := (homologyFunctor _ 0).mapIso ((duality X).mapIso a'.op.symm)
    have hA := (IsHolonomicDModule (X := X)).prop_of_iso eA'.symm
      (hdual _ hhol'')
    have hzeroA : ∀ V : X.left.Opens, f.left ⁻¹ᵁ V = ⊥ →
        Subsingleton (sectionsModule X ((homologyFunctor _ 0).obj ((duality X).obj (op Q''))) V) :=
      fun V hV => by
        have hzero : IsZero (((homologyFunctor _ 0).obj Q'').over V) :=
          (SheafOfModules.isZero_over_iff _).2 fun V' hV' =>
            subsingleton_homology_directImage_of_preimage_eq_bot hf hL'
              (eq_bot_iff.2 ((f.left.preimage_mono hV').trans hV.le))
        exact (SheafOfModules.isZero_over_iff _).1 ((isZero_over_homology_duality_single X hzero 0 0
          ).of_iso ((SheafOfModules.overFunctor _ V).mapIso eA')) V le_rfl
    obtain ⟨i⟩ := nonempty_iso_over_of_isGeneratedAlong hL hLs hA.1.1 hQqc
      (le_refl f.left.coborderRange) (fun V _ hV => hzeroA V hV)
      (fun V _ hV => subsingleton_homology_directImage_of_preimage_eq_bot hf hL hV) hgen
      (isGeneratedAlong_homology_directImage hf hL (hpush L hL))
    exact ⟨(SheafOfModules.overFunctor _ _).mapIso eA ≪≫ i⟩

set_option maxHeartbeats 1000000 in
-- the terms of the derived categories of the schemes `Z` and `Y` are large
/-- **The structure of holonomic D-modules, from properties of direct images and duality.** -/
theorem holonomic_structure_of_directImage {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (n : ℕ) (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom]
    [SmoothOfRelativeDimension n Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]
    (hdual : ∀ (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsSeparated X.hom]
      (M : SheafOfModules.{u} (differentialOperatorSheaf X)), IsHolonomicDModule M →
      IsHolonomicDModule ((homologyFunctor _ 0).obj
        ((duality X).obj (op ((singleFunctor _ 0).obj M)))))
    (hbridge : ∀ (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsSeparated X.hom]
      (M : SheafOfModules.{u} (differentialOperatorSheaf X)), IsHolonomicDModule M →
      IsChartDual ((homologyFunctor _ 0).obj
        ((duality X).obj (op ((singleFunctor _ 0).obj M)))) M) :
    (∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y), IsCoherentDModule M → ¬ IsZero M →
      ∀ C ∈ irreducibleComponents (characteristicVariety M),
        (n : WithBot ℕ∞) ≤ topologicalKrullDim C) ∧
    ((∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y), IsZero M → IsHolonomicDModule M) ∧
      ∀ S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)), S.ShortExact →
        IsCoherentDModule S.X₁ → IsCoherentDModule S.X₂ → IsCoherentDModule S.X₃ →
          (IsHolonomicDModule S.X₂ ↔ IsHolonomicDModule S.X₁ ∧ IsHolonomicDModule S.X₃)) ∧
    (∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y), IsHolonomicDModule M →
      HasFiniteLengthDModule M) ∧
    (∀ (Z : Over (Spec (CommRingCat.of k))) (j : Z ⟶ Y) [Smooth Z.hom] [ConnectedSpace Z.left]
      [IsImmersion j.left] [IsAffineHom j.left]
      (L : SheafOfModules.{u} (differentialOperatorSheaf Z)),
      IsIntegrableConnection L → IsSimpleDModule L →
        let P := (duality Y).obj
          (op ((directImage j).obj ((duality Z).obj (op ((singleFunctor _ 0).obj L)))))
        let Q := (directImage j).obj ((singleFunctor _ 0).obj L)
        (∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor _ i).obj P) ∧
          IsZero ((homologyFunctor _ i).obj Q)) ∧
        ∃ φ : (homologyFunctor _ 0).obj P ⟶ (homologyFunctor _ 0).obj Q,
          IsExtensionMap j φ ∧ IsSimpleDModule (Limits.image φ) ∧
          ∀ ψ : (homologyFunctor _ 0).obj P ⟶ (homologyFunctor _ 0).obj Q,
            IsExtensionMap j ψ →
              ∃ e : (homologyFunctor _ 0).obj Q ≅ (homologyFunctor _ 0).obj Q, φ ≫ e.hom = ψ) ∧
    ∀ S : SheafOfModules.{u} (differentialOperatorSheaf Y),
      IsHolonomicDModule S → IsSimpleDModule S →
        ∃ (Z : Over (Spec (CommRingCat.of k))) (_ : Smooth Z.hom) (j : Z ⟶ Y)
          (L : SheafOfModules.{u} (differentialOperatorSheaf Z))
          (φ : (homologyFunctor _ 0).obj ((duality Y).obj
              (op ((directImage j).obj ((duality Z).obj (op ((singleFunctor _ 0).obj L)))))) ⟶
            (homologyFunctor _ 0).obj ((directImage j).obj ((singleFunctor _ 0).obj L))),
          ConnectedSpace Z.left ∧ IsImmersion j.left ∧ IsAffineHom j.left ∧
          IsIntegrableConnection L ∧ IsSimpleDModule L ∧ IsExtensionMap j φ ∧
          Nonempty (S ≅ Limits.image φ) := by
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have hdeg : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y), IsHolonomicDModule M →
      ∀ n : ℤ, n ≠ 0 → IsZero ((homologyFunctor _ n).obj
        ((duality Y).obj (op ((singleFunctor _ 0).obj M)))) :=
    fun M hM n hn => isZero_homology_duality_single hM hn
  have hfaith : ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (g : M ⟶ N),
      IsHolonomicDModule M → IsHolonomicDModule N →
        (duality Y).map ((singleFunctor _ 0).map g).op = 0 → g = 0 := fun g _ hN h => by
    have := isIso_biduality_app_single _ hN.1 0
    exact DerivedCategory.singleFunctor_map_eq_zero_of_natTrans (biduality Y) g h
  have hmain : ∀ (Z : Over (Spec (CommRingCat.of k))) [Smooth Z.hom] [ConnectedSpace Z.left]
      (j : Z ⟶ Y) [IsImmersion j.left] [IsAffineHom j.left]
      (L : SheafOfModules.{u} (differentialOperatorSheaf Z)),
      IsIntegrableConnection L → IsSimpleDModule L →
      (∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor _ i).obj ((duality Y).obj
          (op ((directImage j).obj ((duality Z).obj (op ((singleFunctor _ 0).obj L))))))) ∧
        IsZero ((homologyFunctor _ i).obj ((directImage j).obj ((singleFunctor _ 0).obj L)))) ∧
      IsExtensionPair j ((homologyFunctor _ 0).obj ((duality Y).obj
          (op ((directImage j).obj ((duality Z).obj (op ((singleFunctor _ 0).obj L)))))))
        ((homologyFunctor _ 0).obj ((directImage j).obj ((singleFunctor _ 0).obj L))) := by
    intro Z _ _ j _ _ L hL hLs
    have : IsSeparated (j.left ≫ Y.hom) := inferInstance
    have : IsSeparated Z.hom := Over.w j ▸ this
    obtain ⟨L', hL', ⟨e⟩⟩ := exists_isIntegrableConnection_iso_duality hL
      (hdual Z L hL.isHolonomicDModule).1.1 (hbridge Z L hL.isHolonomicDModule)
    have := isIso_biduality_app_single _ hL.isHolonomicDModule.1 0
    exact isExtensionPair_directImage j e hL hLs hL' (hdual Y)
      (isGeneratedAlong_homology_duality_directImage (hasTransferCharts j) hL'
        (fun _ hU hV _ _ c hb hc => isGeneratedAlong_pushforwardModules j L' hU hV hb c hc)
        (hbridge Y) (hbridge Z L' hL'.isHolonomicDModule) e)
  refine ⟨fun M hM _ C hC => le_topologicalKrullDim_component_of_pureDimension
      (dimensionLocus_eq_top_of_smoothOfRelativeDimension n) hM hC,
    ⟨fun M hM => isHolonomicDModule_of_isZero hM, fun S hS h1 _ h3 =>
      isHolonomicDModule_iff_of_shortExact hS h1.1 h3.1⟩,
    fun M hM => hM.hasFiniteLengthDModule,
    fun Z j _ _ _ _ L hL hLs => ⟨(hmain Z j L hL hLs).1,
      IsExtensionPair.exists_isExtensionMap_isSimpleDModule_image hdeg hfaith
        (hmain Z j L hL hLs).2⟩,
    fun S hS hSs => exists_isExtensionMap_iso_image_of_isSimpleDModule hdeg hfaith
      (fun {Z} _ j L => (homologyFunctor _ 0).obj ((duality Y).obj
        (op ((directImage j).obj ((duality Z).obj (op ((singleFunctor _ 0).obj L)))))))
      (fun {Z} _ j L => (homologyFunctor _ 0).obj ((directImage j).obj
        ((singleFunctor _ 0).obj L)))
      (fun {Z} _ _ j _ _ L hL hLs => (hmain Z j L hL hLs).2) (fun hU r d c _ _ L hL _ => ?_) hS hSs⟩
  exact exists_kernelEquiv_homology_directImage_quotientImmersion hU c (hasTransferCharts _) hL
    fun _ hU' hV _ _ c' hb hc => isGeneratedAlong_pushforwardModules _ L hU' hV hb c' hc

end ClassicalLanglands
