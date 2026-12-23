/-
The tensor product of quasi-coherent modules is associative.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# Associativity of the tensor product of quasi-coherent modules

Over an affine open set the sections of the sheaf associated with a presheaf of modules that
localizes are those of the presheaf. So the products of three quasi-coherent modules have there the
products of the sections, and they are isomorphic.

## Main results

* `AlgebraicGeometry.Scheme.Modules.tensorAssoc`: associativity.
-/

universe u

open CategoryTheory TopologicalSpace Opposite TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Sections of a presheaf of modules as a module over the functions. -/
local instance (P : X.PresheafOfModules) (U : X.Opens) : Module Γ(X, U) (P.presheaf.obj (op U)) :=
  (P.obj (op U)).isModule

/-- Products of localizing presheaves are localizing. -/
theorem IsLocalizingPresheaf.tensorObj {P Q : X.PresheafOfModules} (hP : IsLocalizingPresheaf P)
    (hQ : IsLocalizingPresheaf Q) :
    IsLocalizingPresheaf (_root_.PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P Q) :=
  fun U hU f => RingHom.IsBaseChangeMap.tensorProduct (hP U hU f) (hQ U hU f) fun _ _ => rfl

/-- A map of localizing presheaves that is bijective on affine open sets gives an isomorphism of the
associated sheaves. -/
theorem isIso_sheafifyHom {P Q : Presheaves X} (hP : IsLocalizingPresheaf (X := X) P)
    (hQ : IsLocalizingPresheaf (X := X) Q) (φ : P ⟶ Q)
    (h : ∀ U : X.Opens, IsAffineOpen U → Function.Bijective (φ.app (op U))) :
    IsIso (sheafifyHom φ) := by
  refine isIso_of_bijective_app_affine _ IsAffineOpen (fun x U hx => ?_) fun U hU => ?_
  · obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
    exact ⟨V, hV, hxV, hVU⟩
  · refine (Function.Bijective.of_comp_iff _ (bijective_sheafificationSection hP hU)).1 ?_
    have e : (sheafifyHom φ).app U ∘ sheafificationSection (X := X) P U =
        sheafificationSection (X := X) Q U ∘ φ.app (op U) := funext fun x =>
      (congrArg ((sheafifyHom φ).app U)
        (ClassicalLanglands.CurveBridge.toSheafify_app_eq P U x).symm).trans
          ((map_toSheafify φ U x).trans (ClassicalLanglands.CurveBridge.toSheafify_app_eq Q U _))
    exact e ▸ (bijective_sheafificationSection hQ hU).comp (h U hU)

/-- Sections of a localizing presheaf over an affine open set are those of the associated sheaf. -/
theorem bijective_toSheafify {P : Presheaves X} (hP : IsLocalizingPresheaf (X := X) P)
    {U : X.Opens} (hU : IsAffineOpen U) : Function.Bijective ((toSheafify P).app (op U)) := by
  have e : ⇑((toSheafify P).app (op U)) = sheafificationSection (X := X) P U :=
    funext (ClassicalLanglands.CurveBridge.toSheafify_app_eq P U)
  exact e ▸ bijective_sheafificationSection hP hU

variable (M N P : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] [P.IsQuasicoherent]

/-- A quasi-coherent module localizes. -/
theorem isLocalizingPresheaf_val : IsLocalizingPresheaf (X := X) M.val :=
  fun _ hU f => isBaseChangeMap_res_basicOpen M hU f

/-- The sections of the tensor product of quasi-coherent modules over an affine open set. -/
def tensorSectionsEquiv {U : X.Opens} (hU : IsAffineOpen U) :
    (MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val).obj (op U) ≃ₗ[Γ(X, U)]
      (tensorObj M N).val.obj (op U) :=
  .ofBijective ((toSheafify (MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val)).app
    (op U)).hom
    (bijective_toSheafify ((isLocalizingPresheaf_val M).tensorObj (isLocalizingPresheaf_val N)) hU)

/-- **The tensor product of quasi-coherent modules is associative.** -/
def tensorAssoc : tensorObj (tensorObj M N) P ≅ tensorObj M (tensorObj N P) :=
  have := isQuasicoherent_tensorObj M N
  have := isQuasicoherent_tensorObj N P
  have : IsIso (tensorLeftComparison M N P) :=
    isIso_sheafifyHom (((isLocalizingPresheaf_val M).tensorObj
      (isLocalizingPresheaf_val N)).tensorObj (isLocalizingPresheaf_val P))
      ((isLocalizingPresheaf_val (tensorObj M N)).tensorObj (isLocalizingPresheaf_val P)) _
      fun _ hU => ((tensorSectionsEquiv M N hU).rTensor _).bijective
  have : IsIso (tensorRightComparison M N P) :=
    isIso_sheafifyHom ((isLocalizingPresheaf_val M).tensorObj
      ((isLocalizingPresheaf_val N).tensorObj (isLocalizingPresheaf_val P)))
      ((isLocalizingPresheaf_val M).tensorObj (isLocalizingPresheaf_val (tensorObj N P))) _
      fun _ hU => ((tensorSectionsEquiv N P hU).lTensor _).bijective
  (asIso (tensorLeftComparison M N P)).symm ≪≫
    (_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (MonoidalCategory.associator (C := Presheaves X) M.val N.val P.val) ≪≫
    asIso (tensorRightComparison M N P)

end AlgebraicGeometry.Scheme.Modules
