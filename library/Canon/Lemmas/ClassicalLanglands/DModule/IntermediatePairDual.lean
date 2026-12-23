/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.IntermediatePair

/-!
# Extension pairs from duality

Let `Q` and `Q'` be complexes in degree zero, as `j_* L` and `j_* D L`. If duality keeps holonomic
modules and is an involution on the cohomology of `Q'`, then `H⁰ D Q'` and `H⁰ Q` form an extension
pair once the latter have the properties of direct images and the two agree away from the boundary.

## Main results

* `DerivedCategory.nonempty_iso_singleFunctor_homology`
* `ClassicalLanglands.isExtensionPair_of_duality`
-/

universe w v u

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry TopologicalSpace

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object whose cohomology is in degree zero is its cohomology in degree zero. -/
theorem nonempty_iso_singleFunctor_homology (X : DerivedCategory C)
    (h : ∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor C i).obj X)) :
    Nonempty (X ≅ (singleFunctor C 0).obj ((homologyFunctor C 0).obj X)) := by
  have : X.IsGE 0 := (isGE_iff _ 0).2 fun i hi => h i hi.ne
  have : X.IsLE 0 := (isLE_iff _ 0).2 fun i hi => h i hi.ne'
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
  exact ⟨e ≪≫ (singleFunctor C 0).mapIso (((singleFunctorCompHomologyFunctorIso C 0).app Y).symm ≪≫
    (homologyFunctor C 0).mapIso e.symm)⟩

end DerivedCategory

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (f : Z ⟶ X) [IsImmersion f.left]

/-- **An extension pair from duality.** -/
theorem isExtensionPair_of_duality
    (Q Q' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hQ : ∀ i : ℤ, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ i).obj Q))
    (hQ' : ∀ i : ℤ, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ i).obj Q'))
    (hhol : IsHolonomicDModule ((DerivedCategory.homologyFunctor _ 0).obj Q'))
    (hdeg : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule M →
      ∀ n : ℤ, n ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))))
    (hdual : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule M →
      IsHolonomicDModule ((DerivedCategory.homologyFunctor _ 0).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))))
    (hbidual : Nonempty ((duality X).obj (op ((duality X).obj (op Q'))) ≅ Q'))
    (hB' : ∀ V : X.left.Opens, Function.Injective
      (((DerivedCategory.homologyFunctor _ 0).obj Q').val.map
        (homOfLE (inf_le_left : V ⊓ awayFromBoundary f ≤ V)).op))
    (hqc : isQuasicoherentDModule X ((DerivedCategory.homologyFunctor _ 0).obj Q))
    (hbij : ∀ {V V' : X.left.Opens} (h : V' ≤ V), (V : Set X.left) ∩ Set.range f.left ⊆ V' →
      Function.Bijective (((DerivedCategory.homologyFunctor _ 0).obj Q).val.map (homOfLE h).op))
    (hnon : ∀ U : X.left.Opens, IsAffineOpen U → U ≤ awayFromBoundary f →
      ((U : Set X.left) ∩ Set.range f.left).Nonempty →
        Nontrivial (sectionsModule X ((DerivedCategory.homologyFunctor _ 0).obj Q) U))
    (hsimple : ∀ x ∈ awayFromBoundary f, ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧
      U ≤ awayFromBoundary f ∧
        (Nontrivial (sectionsModule X ((DerivedCategory.homologyFunctor _ 0).obj Q) U) →
          IsSimpleModule (differentialOperatorsOn X U)
            (sectionsModule X ((DerivedCategory.homologyFunctor _ 0).obj Q) U)))
    (hiso : Nonempty
      (((DerivedCategory.homologyFunctor _ 0).obj ((duality X).obj (op Q'))).over
          (awayFromBoundary f) ≅
        ((DerivedCategory.homologyFunctor _ 0).obj Q).over (awayFromBoundary f))) :
    (∀ i : ℤ, i ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj ((duality X).obj (op Q'))) ∧
        IsZero ((DerivedCategory.homologyFunctor _ i).obj Q)) ∧
      IsExtensionPair f ((DerivedCategory.homologyFunctor _ 0).obj ((duality X).obj (op Q')))
        ((DerivedCategory.homologyFunctor _ 0).obj Q) := by
  obtain ⟨a⟩ := DerivedCategory.nonempty_iso_singleFunctor_homology Q' hQ'
  let b := (duality X).mapIso a.op.symm
  have hP : ∀ i : ℤ, i ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj ((duality X).obj (op Q'))) := fun i hi =>
    (hdeg _ hhol i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso b)
  refine ⟨fun i hi => ⟨hP i hi, hQ i hi⟩, hqc, ?_, hbij, hnon, hsimple,
    ⟨(DerivedCategory.homologyFunctor _ 0).obj Q', ?_, hB'⟩, hiso⟩
  · exact (IsHolonomicDModule (X := X)).prop_of_iso
      ((DerivedCategory.homologyFunctor _ 0).mapIso b).symm (hdual _ hhol)
  · obtain ⟨c⟩ := DerivedCategory.nonempty_iso_singleFunctor_homology _ hP
    obtain ⟨d⟩ := hbidual
    exact ⟨(DerivedCategory.homologyFunctor _ 0).mapIso ((duality X).mapIso c.op ≪≫ d)⟩

end ClassicalLanglands
