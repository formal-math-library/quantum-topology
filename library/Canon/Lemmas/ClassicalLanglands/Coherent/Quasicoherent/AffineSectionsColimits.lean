import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DirectImageFinite
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Grothendieck
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationSections

/-!
# Sections over affine opens detect colimits of quasi-coherent modules

Sections over an affine open preserve all colimits of quasi-coherent modules, and those over all
affine opens detect them, as well as finite limits and quasi-isomorphisms.

## Main results

* `Scheme.Modules.preservesColimits_affineSections`
* `Scheme.Modules.preservesColimitsOfShape_of_affineSections`,
  `Scheme.Modules.preservesFiniteLimits_of_affineSections`
-/

universe v u u'

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Sections over an affine open preserve colimits of quasi-coherent modules. -/
theorem preservesColimits_qcModuleSections {W : X.Opens} (hW : IsAffineOpen W) :
    PreservesColimitsOfSize.{u, u} ((qcProp X).ι ⋙ openModuleSections W) :=
  have : HasCoproducts.{u} (qcProp X).FullSubcategory := fun _ ↦ inferInstance
  have := preservesHomology_qcModuleSections hW
  have : ((qcProp X).ι ⋙ openModuleSections W).Additive :=
    inferInstanceAs ((qcProp X).ι ⋙ openModuleSections W).Additive
  have := Functor.preservesFiniteColimits_of_preservesHomology
    ((qcProp X).ι ⋙ openModuleSections W)
  have (J : Type u) : PreservesColimitsOfShape (Discrete J)
      ((qcProp X).ι ⋙ openModuleSections W) :=
    have (f : J → (qcProp X).FullSubcategory) : PreservesColimit (Discrete.functor f)
        ((qcProp X).ι ⋙ openModuleSections W) :=
      have (j : J) : ((f j).obj).IsQuasicoherent := (f j).property
      have : PreservesColimit (Discrete.functor f ⋙ (qcProp X).ι) (openModuleSections W) :=
        have : PreservesColimit (Discrete.functor
            ((Discrete.functor f ⋙ (qcProp X).ι).obj ∘ Discrete.mk)) (openModuleSections W) :=
          preservesColimit_moduleSections (fun j ↦ (f j).obj) hW
        preservesColimit_of_iso_diagram (openModuleSections W)
          (Discrete.natIsoFunctor (F := Discrete.functor f ⋙ (qcProp X).ι)).symm
      comp_preservesColimit _ _
    preservesColimitsOfShape_of_discrete _
  preservesColimits_of_preservesCoequalizers_and_coproducts _

/-- Sections over an affine open, as abelian groups, preserve colimits of quasi-coherent
modules. -/
theorem preservesColimits_affineSections {W : X.Opens} (hW : IsAffineOpen W) :
    PreservesColimitsOfSize.{u, u} (affineSections W) :=
  have := preservesColimits_qcModuleSections hW
  have : HasColimitsOfSize.{u, u} AddCommGrpCat.{u} := inferInstance
  have : PreservesColimitsOfSize.{u, u} (forget₂ (ModuleCat.{u} Γ(X, W)) AddCommGrpCat.{u}) :=
    ⟨fun {J} _ => ModuleCat.forget₂PreservesColimitsOfShape Γ(X, W) J⟩
  comp_preservesColimits ((qcProp X).ι ⋙ openModuleSections W)
    (forget₂ (ModuleCat.{u} Γ(X, W)) AddCommGrpCat.{u})

variable {D : Type u'} [Category.{v} D] (T : D ⥤ (qcProp X).FullSubcategory)

/-- A functor to quasi-coherent modules preserves colimits if its sections over affine opens
do. -/
theorem preservesColimitsOfShape_of_affineSections (J : Type u) [Category.{u} J]
    (h : ∀ W : X.Opens, IsAffineOpen W → PreservesColimitsOfShape J (T ⋙ affineSections W)) :
    PreservesColimitsOfShape J T :=
  have : PreservesColimitsOfShape J (baseSections (𝟙 X)) :=
    preservesColimitsOfShape_of_evaluation _ J fun W ↦
      have := preservesColimits_affineSections (W.as.2.preimage (𝟙 X))
      inferInstanceAs (PreservesColimitsOfShape J (affineSections ((𝟙 X) ⁻¹ᵁ W.as.1)))
  have : HasColimitsOfShape J (qcProp X).FullSubcategory := inferInstance
  have := reflectsColimitsOfShape_of_reflectsIsomorphisms (G := baseSections (𝟙 X)) (J := J)
  have : PreservesColimitsOfShape J (T ⋙ baseSections (𝟙 X)) :=
    preservesColimitsOfShape_of_evaluation _ J fun W ↦ h _ (W.as.2.preimage (𝟙 X))
  preservesColimitsOfShape_of_reflects_of_preserves T (baseSections (𝟙 X))

/-- A functor to quasi-coherent modules preserves finite limits if its sections over affine opens
do. -/
theorem preservesFiniteLimits_of_affineSections
    (h : ∀ W : X.Opens, IsAffineOpen W → PreservesFiniteLimits (T ⋙ affineSections W)) :
    PreservesFiniteLimits T :=
  ⟨fun J _ _ ↦
    have := reflectsLimitsOfShape_of_reflectsIsomorphisms (G := baseSections (𝟙 X)) (J := J)
    have : PreservesLimitsOfShape J (T ⋙ baseSections (𝟙 X)) :=
      preservesLimitsOfShape_of_evaluation _ J fun W ↦
        have := h _ (W.as.2.preimage (𝟙 X))
        inferInstanceAs (PreservesLimitsOfShape J (T ⋙ affineSections ((𝟙 X) ⁻¹ᵁ W.as.1)))
    preservesLimitsOfShape_of_reflects_of_preserves T (baseSections (𝟙 X))⟩

end AlgebraicGeometry.Scheme.Modules
