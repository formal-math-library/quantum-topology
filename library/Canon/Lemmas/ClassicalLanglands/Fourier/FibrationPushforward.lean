import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.BaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedAdjunction

/-!
# Direct images of quasi-coherent modules along affine morphisms

The direct image along an affine morphism is exact on quasi-coherent modules, so along a flat
affine morphism it is right adjoint to the inverse image on derived categories degree by degree,
and it commutes with every change of base.

## Main results

* `Scheme.Modules.preservesHomology_qcPushforward_of_isAffineHom`: exactness.
* `Scheme.Modules.derivedAffinePushforwardAdjunction`: the adjunction on derived categories.
* `Scheme.Modules.affineBaseChangeIso`: base change.
-/

universe w w' u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- Direct image along an affine morphism is exact on quasi-coherent modules. -/
theorem preservesHomology_qcPushforward_of_isAffineHom : (qcPushforward f).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS ↦
    exact_of_exact_affineSections (fun _ : Unit ↦ (⊤ : Y.Opens)) ciSup_const fun _ hW _ ↦
      exact_affineSections (hW.preimage f) hS

instance : PreservesFiniteLimits (qcPushforward f) := by
  have := preservesHomology_qcPushforward_of_isAffineHom f
  exact Functor.preservesFiniteLimits_of_preservesHomology _

instance : PreservesFiniteColimits (qcPushforward f) := by
  have := preservesHomology_qcPushforward_of_isAffineHom f
  exact Functor.preservesFiniteColimits_of_preservesHomology _

/-- Along a flat affine morphism inverse image is left adjoint to direct image on derived
categories of quasi-coherent modules. -/
def derivedAffinePushforwardAdjunction [Flat f]
    [HasDerivedCategory.{w} (qcProp X).FullSubcategory]
    [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory] :
    (qcPullback f).mapDerivedCategory ⊣ (qcPushforward f).mapDerivedCategory :=
  (qcPullbackPushforwardAdjunction f).mapDerived

variable {Y' X' : Scheme.{u}} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- Affine base change on quasi-coherent modules. -/
def affineBaseChangeIso [IsAffineHom f'] (H : IsPullback f' g' g f) :
    qcPushforward f ⋙ qcPullback g ≅ qcPullback g' ⋙ qcPushforward f' :=
  haveI (M : (qcProp X).FullSubcategory) :
      IsIso ((qcBaseChangeMap f g f' g' H.w.symm).app M) := by
    have : IsIso ((qcProp Y').ι.map ((qcBaseChangeMap f g f' g' H.w.symm).app M)) :=
      isIso_pushforwardBaseChangeMap_app H M.obj
    exact isIso_of_fully_faithful (qcProp Y').ι _
  haveI := NatIso.isIso_of_isIso_app (qcBaseChangeMap f g f' g' H.w.symm)
  asIso (qcBaseChangeMap f g f' g' H.w.symm)

end AlgebraicGeometry.Scheme.Modules
