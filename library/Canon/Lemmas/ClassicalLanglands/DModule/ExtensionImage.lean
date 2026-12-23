/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.ExtensionMap
import Canon.Lemmas.CategoryTheory.IntermediateExtension.Simple
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleOnCover
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# The image of an extension map is simple

Let `φ : A ⟶ B` extend an isomorphism on the locally closed subscheme `f : Z → X`, let `W` avoid
the boundary of `Z`, let the sections of `B` be determined on `W`, where `B` is simple, and let
`A` have no non-zero quotient vanishing on `W`. Then the image of `φ` is simple, and it
is the only simple module with a map to `B` that is non-zero on `W`. These are the properties of
`j_! L → j_* L` for a simple connection `L`.

## Main results

* `ClassicalLanglands.IsExtensionMap.simple_image`
* `ClassicalLanglands.IsExtensionMap.isSimpleDModule_image`
* `ClassicalLanglands.IsExtensionMap.nonempty_iso_image`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))} {f : Z ⟶ X}

/-- The open complement of the boundary of an immersed subscheme. -/
def awayFromBoundary (f : Z ⟶ X) [IsImmersion f.left] : X.left.Opens :=
  ⟨coborder (Set.range f.left), f.left.isLocallyClosed_range.isOpen_coborder⟩

theorem disjoint_awayFromBoundary [IsImmersion f.left] :
    Disjoint (awayFromBoundary f : Set X.left)
      (closure (Set.range f.left) \ Set.range f.left) :=
  disjoint_compl_left

/-- An extension map is an isomorphism away from the boundary. -/
theorem IsExtensionMap.isIso_over {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {φ : M ⟶ N} (h : IsExtensionMap f φ) {W : X.left.Opens}
    (hW : Disjoint (W : Set X.left) (closure (Set.range f.left) \ Set.range f.left)) :
    IsIso ((SheafOfModules.overFunctor (differentialOperatorSheaf X) W).map φ) := by
  let F := SheafOfModules.forget ((differentialOperatorSheaf X).over W) ⋙
    PresheafOfModules.toPresheaf _
  have : ∀ T, IsIso ((F.map ((SheafOfModules.overFunctor (differentialOperatorSheaf X) W).map
      φ)).app T) := fun T =>
    (ConcreteCategory.isIso_iff_bijective _).2
      (h T.unop.left (hW.mono_left (leOfHom T.unop.hom)))
  have : IsIso (F.map ((SheafOfModules.overFunctor (differentialOperatorSheaf X) W).map φ)) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ F

variable {A B : DModule X} {φ : A ⟶ B} (h : IsExtensionMap f φ.hom) {W : X.left.Opens}
  (hW : Disjoint (W : Set X.left) (closure (Set.range f.left) \ Set.range f.left))

include h hW in
/-- **The image of an extension map is simple.** -/
theorem IsExtensionMap.simple_image
    (hinj : ∀ V : X.left.Opens, Function.Injective
      (B.obj.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (hne : ¬ IsZero (B.obj.over W)) {ι : Type*} (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hUW : ∀ i, U i ≤ W) (hcov : W ≤ ⨆ i, U i)
    (hsimple : ∀ i, Nontrivial (sectionsModule X B.obj (U i)) →
      IsSimpleModule (differentialOperatorsOn X (U i)) (sectionsModule X B.obj (U i)))
    (hmeet : ∀ i j, Nontrivial (sectionsModule X B.obj (U i)) →
      Nontrivial (sectionsModule X B.obj (U j)) →
      ∃ V ≤ U i ⊓ U j, Nontrivial (sectionsModule X B.obj V))
    (hA : ∀ (K : DModule X) (g : A ⟶ K) [Epi g], IsZero (K.obj.over W) → g = 0) :
    Simple (image φ) := by
  let res := (isQuasicoherentDModule X).ι ⋙
    SheafOfModules.overFunctor (differentialOperatorSheaf X) W
  have : IsIso (res.map φ) := h.isIso_over hW
  refine simple_image_of_isIso_map (res := res) φ hne
    (fun K s _ hs => epi_of_forall_isSimpleModule s K.property B.property U hU hUW hcov hsimple
      hmeet hs) hA fun K g hK => ?_
  exact ObjectProperty.hom_ext _ (SheafOfModules.eq_zero_of_isZero_over hinj hK g.hom)

/-- The image in all D-modules of a map of quasi-coherent ones. -/
def imageObjIso (φ : A ⟶ B) : (image φ).obj ≅ image φ.hom :=
  have : StrongEpi ((isQuasicoherentDModule X).ι.map (factorThruImage φ)) :=
    strongEpi_of_epi _
  image.isoStrongEpiMono ((isQuasicoherentDModule X).ι.map (factorThruImage φ))
    ((isQuasicoherentDModule X).ι.map (image.ι φ)) (by
      rw [← Functor.map_comp, image.fac]
      rfl)

/-- If the image of a map of quasi-coherent D-modules is simple, so is the image sheaf. -/
theorem isSimpleDModule_image_of_simple (φ : A ⟶ B) [Simple (image φ)] :
    IsSimpleDModule (image φ.hom) := by
  have hq : isQuasicoherentDModule X (image φ.hom) :=
    (isQuasicoherentDModule X).prop_of_iso (imageObjIso φ) (image φ).property
  exact ⟨hq, Simple.of_iso ((isQuasicoherentDModule X).isoMk (imageObjIso φ).symm :
    (⟨image φ.hom, hq⟩ : DModule X) ≅ image φ)⟩

include h hW in
/-- **The image of an extension map is a simple D-module.** -/
theorem IsExtensionMap.isSimpleDModule_image
    (hinj : ∀ V : X.left.Opens, Function.Injective
      (B.obj.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (hne : ¬ IsZero (B.obj.over W)) {ι : Type*} (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hUW : ∀ i, U i ≤ W) (hcov : W ≤ ⨆ i, U i)
    (hsimple : ∀ i, Nontrivial (sectionsModule X B.obj (U i)) →
      IsSimpleModule (differentialOperatorsOn X (U i)) (sectionsModule X B.obj (U i)))
    (hmeet : ∀ i j, Nontrivial (sectionsModule X B.obj (U i)) →
      Nontrivial (sectionsModule X B.obj (U j)) →
      ∃ V ≤ U i ⊓ U j, Nontrivial (sectionsModule X B.obj V))
    (hA : ∀ (K : DModule X) (g : A ⟶ K) [Epi g], IsZero (K.obj.over W) → g = 0) :
    IsSimpleDModule (image φ.hom) := by
  have := h.simple_image hW hinj hne U hU hUW hcov hsimple hmeet hA
  exact isSimpleDModule_image_of_simple φ

include h hW in
/-- The image of an extension map is the only simple module with a map to the target that is
non-zero away from the boundary. -/
theorem IsExtensionMap.nonempty_iso_image [Simple (image φ)]
    {S : SheafOfModules.{u} (differentialOperatorSheaf X)} (hS : IsSimpleDModule S)
    (b : S ⟶ B.obj)
    (hb : (SheafOfModules.overFunctor (differentialOperatorSheaf X) W).map b ≠ 0) :
    Nonempty (S ≅ image φ.hom) := by
  obtain ⟨hqc, hsimple⟩ := hS
  let res := (isQuasicoherentDModule X).ι ⋙
    SheafOfModules.overFunctor (differentialOperatorSheaf X) W
  have : IsIso (res.map φ) := h.isIso_over hW
  obtain ⟨e⟩ := nonempty_iso_image_of_simple (res := res) φ (⟨S, hqc⟩ : DModule X)
    (ObjectProperty.homMk b) hb
  exact ⟨(isQuasicoherentDModule X).ι.mapIso e ≪≫ imageObjIso φ⟩

end ClassicalLanglands
