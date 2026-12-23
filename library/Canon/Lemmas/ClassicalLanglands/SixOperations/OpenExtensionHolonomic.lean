import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageCriterion
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechAcyclic
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Čech complexes of holonomic modules are holonomic

On a smooth scheme over a field of characteristic zero the extension of a holonomic `D_X`-module
from an open with quasi-compact inclusion is holonomic, and so is a finite product of holonomic
modules. On a separated scheme the terms of the Čech complex of a holonomic module for finitely
many affine opens are therefore holonomic: this is how direct images along open immersions
preserve holonomic cohomology.

## Main results

* `ClassicalLanglands.isHolonomicDModule_extendFromOpen`
* `ClassicalLanglands.isHolonomicDModule_cech`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The extension of a holonomic module from an open with quasi-compact inclusion is
holonomic. -/
theorem isHolonomicDModule_extendFromOpen (D : X.left.Opens) [QuasiCompact D.ι]
    (hM : IsHolonomicDModule M) :
    IsHolonomicDModule ((extendFromOpen D (differentialOperatorSheaf X)).obj M) := by
  obtain ⟨hc, hchart⟩ := isHolonomicDModule_iff.1 hM
  have : ((forgetAction X).obj M).IsQuasicoherent := hc.1
  have hq : isQuasicoherentDModule X ((extendFromOpen D (differentialOperatorSheaf X)).obj M) :=
    (SheafOfModules.isQuasicoherent.{u} X.left.ringCatSheaf).prop_of_iso
      (toModulesExtendIso (structureToDifferentialOperatorSheaf X) D M).symm
      (Scheme.Modules.isQuasicoherent_extendOpen D ((forgetAction X).obj M))
  refine isHolonomicDModule_of_injective_restriction hq (W := D) (fun U hU => ?_) (fun U _ => ?_)
    fun x hx => ?_
  · rw [inf_comm, ← Scheme.Modules.image_preimage_ι, Scheme.Hom.coe_image]
    exact (D.ι.isCompact_preimage hU.isCompact).image D.ι.continuous
  · have hle : D ⊓ U ≤ D ⊓ (U ⊓ D) := le_inf inf_le_left (le_inf inf_le_right inf_le_left)
    intro a b hab
    have h1 : ∀ z : M.val.obj (op (D ⊓ U)),
        resHom M hle (resHom M (inf_le_inf_left D inf_le_left : D ⊓ (U ⊓ D) ≤ D ⊓ U) z) = z :=
      fun z => (ConcreteCategory.congr_hom (M.val.presheaf.map_comp _ _) z).symm.trans
        ((ConcreteCategory.congr_hom (congrArg M.val.presheaf.map
          (Subsingleton.elim _ (𝟙 (op (D ⊓ U))))) z).trans
            (ConcreteCategory.congr_hom (M.val.presheaf.map_id _) z))
    exact (h1 a).symm.trans ((congrArg (resHom M hle) hab).trans (h1 b))
  · obtain ⟨U, hUD, hxU, m, ⟨c⟩⟩ := exists_affineOpens_coordinateSystem_le (k := k) hx
    refine ⟨U, m, c, hxU, ?_⟩
    let f : dSections M U.1 →ₗ[differentialOperatorsOn X U.1]
        dSections ((extendFromOpen D (differentialOperatorSheaf X)).obj M) U.1 :=
      { restrictModule X M (inf_le_right : D ⊓ U.1 ≤ U.1) with
        map_smul' := fun P s => restrictModule_smul X M (inf_le_right : D ⊓ U.1 ≤ U.1) P s }
    refine (hchart U m c).of_surjective f fun z => ?_
    refine ⟨resHom M (le_inf hUD le_rfl : U.1 ≤ D ⊓ U.1) z, ?_⟩
    exact (ConcreteCategory.congr_hom (M.val.presheaf.map_comp _ _) z).symm.trans
      ((ConcreteCategory.congr_hom (congrArg M.val.presheaf.map
        (Subsingleton.elim _ (𝟙 (op (D ⊓ U.1))))) z).trans
          (ConcreteCategory.congr_hom (M.val.presheaf.map_id _) z))

instance isClosedUnderFiniteProducts_isHolonomicDModule :
    (IsHolonomicDModule (X := X)).IsClosedUnderFiniteProducts :=
  have : (IsHolonomicDModule (X := X)).IsClosedUnderBinaryProducts := by
    constructor
    rintro _ ⟨p⟩
    exact (IsHolonomicDModule (X := X)).prop_of_iso
      ((BinaryBiproduct.isLimit _ _).conePointUniqueUpToIso
        ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).symm p.isLimit))
      ((IsHolonomicDModule (X := X)).prop_biprod (p.prop_diag_obj ⟨.left⟩)
        (p.prop_diag_obj ⟨.right⟩))
  .mk'

variable {κ : Type} [LinearOrder κ] [Fintype κ] {U : κ → X.left.Opens}

/-- On a separated scheme the terms of the Čech complex of a holonomic module for affine opens
are holonomic. -/
theorem isHolonomicDModule_cech [X.left.IsSeparated] (haff : ∀ i, IsAffineOpen (U i))
    (hM : IsHolonomicDModule M) (n : ℕ) : IsHolonomicDModule ((cech U M).X n) := by
  refine (IsHolonomicDModule (X := X)).prop_product fun s : FinsetComplex.Simplex κ n => ?_
  have haff' : IsAffineOpen (s.1.inf U) :=
    Scheme.Modules.isAffineOpen_finsetInf haff (Finset.card_pos.mp (by have := s.2; omega))
  have : IsAffine (s.1.inf U : X.left.Opens) := haff'
  have : IsAffineHom (s.1.inf U).ι := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) (s.1.inf U).ι (terminal.from X.left) inferInstance inferInstance
  exact isHolonomicDModule_extendFromOpen (s.1.inf U) hM

end ClassicalLanglands
