import Canon.Lemmas.ClassicalLanglands.VectorField.Displacement
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.IsTensorProduct

/-!
# Functions on a product of affine opens, as a base change

For affine opens `U ⊆ A` and `E ⊆ Y` of schemes over a field, the functions on `U × E` are the
base change to `Γ(E, O)` of the vector space `Γ(U, O)`.

## Main results

* `ClassicalLanglands.isBaseChange_pullSection_fst`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
  DerivedGeometry TensorProduct

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {A Y : Over (Spec (CommRingCat.of k))}
  {U : A.left.Opens} {E : Y.left.Opens} {W : (A ⊗ Y).left.Opens}

/-- The functions on a product of affine opens are the base change of those on the first. -/
theorem isBaseChange_pullSection_fst (hU : IsAffineOpen U) (hE : IsAffineOpen E)
    (hW : W = (fst A Y).left ⁻¹ᵁ U ⊓ (snd A Y).left ⁻¹ᵁ E) :
    letI := (pullSection (snd A Y) (hW.le.trans inf_le_right)).toAlgebra
    haveI : IsScalarTower k Γ(Y.left, E) Γ((A ⊗ Y).left, W) :=
      .of_algebraMap_eq fun c => (pullSection_algebraMap _ _ c).symm
    IsBaseChange Γ(Y.left, E)
      (pullSectionAlgHom (fst A Y) (hW.le.trans inf_le_left)).toLinearMap := by
  let := (pullSection (snd A Y) (hW.le.trans inf_le_right)).toAlgebra
  let := (pullSection (fst A Y) (hW.le.trans inf_le_left)).toAlgebra
  have : IsScalarTower k Γ(Y.left, E) Γ((A ⊗ Y).left, W) :=
    .of_algebraMap_eq fun c => (pullSection_algebraMap _ _ c).symm
  have : IsScalarTower k Γ(A.left, U) Γ((A ⊗ Y).left, W) :=
    .of_algebraMap_eq fun c => (pullSection_algebraMap _ _ c).symm
  have H : IsPullback (fst A Y).left (snd A Y).left A.hom Y.hom :=
    IsPullback.of_hasPullback _ _
  have hiso := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := E) (UX := U) (UY := W)
    le_top le_top hW (isAffineOpen_top _) hE hU
  have hpo := (isIso_pushoutSection_iff H le_top le_top hW).1 hiso
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).symm
  have hpush : Algebra.IsPushout k Γ(A.left, U) Γ(Y.left, E) Γ((A ⊗ Y).left, W) :=
    CommRingCat.isPushout_iff_isPushout.1 <|
      hpo.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          ext x
          exact congrArg _ (e.inv_hom_id_apply x).symm)
        (by
          ext x
          exact congrArg _ (e.inv_hom_id_apply x).symm) rfl rfl
  exact hpush.symm.out

end ClassicalLanglands

end
