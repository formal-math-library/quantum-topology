/-
A scheme of finite presentation over a ring comes from a finitely generated subring.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.Models
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.SubringDiagram
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Schemes of finite presentation descend to finitely generated subrings

A quasi-compact, quasi-separated scheme locally of finite presentation over `Spec A` is the base
change of one over the spectrum of a finitely generated, hence Noetherian, subring of `A`: for
affine schemes by the coefficients of a finite presentation, in general by gluing.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace GLCoherent

variable {A : CommRingCat.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The spectrum of a finitely presented algebra descends to a finitely generated subring. -/
theorem hasStageModel_spec {B : CommRingCat.{u}} (φ : A ⟶ B) (hφ : φ.hom.FinitePresentation) :
    HasStageModel (subringDiagram A) (subringCone A) (Spec.map φ) := by
  let : Algebra A B := φ.hom.toAlgebra
  have : Algebra.FinitePresentation A B := hφ
  let P := Algebra.Presentation.ofFinitePresentation A B
  let S : FGSubalgebra A := ⟨P.core, Subalgebra.fg_def.mpr ⟨_, P.finite_coeffs, rfl⟩⟩
  have : P.HasCoeffs P.core := ⟨by
    rw [Subalgebra.algebraMap_eq]
    intro x hx
    exact ⟨⟨x, P.coeffs_subset_core hx⟩, rfl⟩⟩
  let M := P.ModelOfHasCoeffs P.core
  let e := P.tensorModelOfHasCoeffsEquiv P.core
  refine ⟨.op S, Spec (CommRingCat.of M),
    Spec.map (CommRingCat.ofHom (algebraMap P.core M)),
    Spec.map (CommRingCat.ofHom
      (e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)), ?_, inferInstance,
    inferInstance, ?_⟩
  · rw [LocallyOfFinitePresentation.SpecMap_iff]
    exact (RingHom.finitePresentation_algebraMap (A := P.core) (B := M)).mpr inferInstance
  · refine isPullback_SpecMap_of_isPushout _ _ φ _ ?_
    refine ((CommRingCat.isPushout_tensorProduct P.core A M)).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) e.toRingEquiv.toCommRingCatIso rfl rfl ?_ rfl
    ext (x : A)
    exact (e.commutes x).trans rfl

/-- A scheme of finite presentation over `Spec A` descends to a finitely generated subring. -/
theorem hasStageModel_subring {X : Scheme.{u}} (f : X ⟶ Spec A) [LocallyOfFinitePresentation f]
    [QuasiCompact f] [QuasiSeparated f] :
    HasStageModel (subringDiagram A) (subringCone A) f := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  refine hasStageModel_of_forall_affine (isLimitSubringCone A) f fun U hU => ?_
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hU.fromSpec ≫ f)
  refine HasStageModel.of_iso (f := Spec.map φ) hU.isoSpec ?_ (hasStageModel_spec φ ?_)
  · rw [hφ, IsAffineOpen.isoSpec_hom]
    exact hU.toSpecΓ_fromSpec_assoc f
  · rw [← LocallyOfFinitePresentation.SpecMap_iff, hφ]
    infer_instance

end GLCoherent
