import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Restriction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Quasi-coherent D-modules along an open immersion

Restriction along an open immersion `j : V ⟶ Y` and, for affine `j`, direct image commute with
forgetting the action, so they are adjoint exact functors between the categories of quasi-coherent
D-modules, with invertible counit.

## Main definitions

* `ClassicalLanglands.restrictQuasicoherentDModules`,
  `ClassicalLanglands.pushforwardQuasicoherentDModules`: the two functors;
* `ClassicalLanglands.restrictQuasicoherentDModulesAdjunction`: their adjunction.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

attribute [local instance] sectionsAlgebra

/-- Pulling back multiplication by a function gives multiplication by its pullback. -/
theorem pullOperators_mulOn {V₀ : V.left.Opens} {U : Y.left.Opens} (h : j.left ''ᵁ V₀ ≤ U)
    (h' : V₀ ≤ j.left ⁻¹ᵁ U) (a : Γ(Y.left, U)) :
    pullOperators j h (mulOn Y U a) = mulOn V V₀ (pullbackSections j h' a) := by
  refine Subtype.ext (funext fun T => LinearMap.ext fun s => ?_)
  have hW : j.left ''ᵁ T.1 ≤ U := (j.left.image_mono T.2).trans h
  let e := sectionsAlgEquiv j (j.left.image_le_opensRange T.1) (eq_preimage_image j T.1)
  obtain ⟨t, rfl⟩ := e.surjective s
  refine (pullOperators_apply j h _ hW (j.left.image_le_opensRange T.1) T
    (eq_preimage_image j T.1) t).trans ?_
  change e (restrictSections Y hW a * t) =
    restrictSections V T.2 (pullbackSections j h' a) * e t
  refine (map_mul e _ _).trans (congrArg (· * e t) ?_)
  exact ((restrict_pullbackSections j h' T.2 a).trans
    (pullbackSections_restrict j (eq_preimage_image j T.1).le hW a)).symm

/-- Pushing multiplication by a function to the image gives multiplication by the same
function. -/
theorem pushOperators_mulOn (W : V.left.Opens) (a : Γ(V.left, W)) :
    pushOperators j (j.left.image_le_opensRange W) (j.left.preimage_image_eq W).le (mulOn V W a) =
      mulOn Y (j.left ''ᵁ W) ((j.left.appIso W).inv a) := by
  have h : pullbackSections j (eq_preimage_image j W).le ((j.left.appIso W).inv a) = a :=
    (ConcreteCategory.congr_hom (j.left.appIso_inv_appLE (eq_preimage_image j W).le) a).trans
      (restrictSections_self V W a)
  exact (congrArg (fun b => pushOperators j _ (j.left.preimage_image_eq W).le (mulOn V W b))
      h).symm.trans
    ((congrArg (pushOperators j _ _) (pullOperators_mulOn j le_rfl _ _).symm).trans
      (pushOperators_pullOperators j _ _ _ _))

/-- Restricting and forgetting the action commute. -/
def forgetActionRestrictIso :
    restrictDModules j ⋙ forgetAction V ≅ forgetAction Y ⋙ Scheme.Modules.restrictFunctor j.left :=
  NatIso.ofComponents fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso
    { hom := PresheafOfModules.homMk
        { app := fun W => AddCommGrpCat.ofHom
            (AddMonoidHom.id (M.val.obj (op (j.left ''ᵁ W.unop)))) }
        fun W (a : Γ(V.left, W.unop)) (x : M.val.obj (op (j.left ''ᵁ W.unop))) =>
          congrArg (fun P : (differentialOperatorSheaf Y).obj.obj (op (j.left ''ᵁ W.unop)) => P • x)
            (pushOperators_mulOn j W.unop a)
      inv := PresheafOfModules.homMk
        { app := fun W => AddCommGrpCat.ofHom
            (AddMonoidHom.id (M.val.obj (op (j.left ''ᵁ W.unop)))) }
        fun W (a : Γ(V.left, W.unop)) (x : M.val.obj (op (j.left ''ᵁ W.unop))) =>
          congrArg (fun P : (differentialOperatorSheaf Y).obj.obj (op (j.left ''ᵁ W.unop)) => P • x)
            (pushOperators_mulOn j W.unop a).symm }

/-- Direct image and forgetting the action commute. -/
def forgetActionPushforwardIso :
    pushforwardDModules j ⋙ forgetAction Y ≅ forgetAction V ⋙ Scheme.Modules.pushforward j.left :=
  NatIso.ofComponents fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso
    { hom := PresheafOfModules.homMk
        { app := fun W => AddCommGrpCat.ofHom
            (AddMonoidHom.id (M.val.obj (op (j.left ⁻¹ᵁ W.unop)))) }
        fun W (a : Γ(Y.left, W.unop)) (x : M.val.obj (op (j.left ⁻¹ᵁ W.unop))) =>
          congrArg (fun P : (differentialOperatorSheaf V).obj.obj (op (j.left ⁻¹ᵁ W.unop)) => P • x)
            ((pullOperators_mulOn j (j.left.image_preimage_le W.unop) le_rfl a).trans
              (congrArg (mulOn V _) (ConcreteCategory.congr_hom
                (j.left.app_eq_appLE (U := W.unop)).symm a)))
      inv := PresheafOfModules.homMk
        { app := fun W => AddCommGrpCat.ofHom
            (AddMonoidHom.id (M.val.obj (op (j.left ⁻¹ᵁ W.unop)))) }
        fun W (a : Γ(Y.left, W.unop)) (x : M.val.obj (op (j.left ⁻¹ᵁ W.unop))) =>
          congrArg (fun P : (differentialOperatorSheaf V).obj.obj (op (j.left ⁻¹ᵁ W.unop)) => P • x)
            ((pullOperators_mulOn j (j.left.image_preimage_le W.unop) le_rfl a).trans
              (congrArg (mulOn V _) (ConcreteCategory.congr_hom
                (j.left.app_eq_appLE (U := W.unop)).symm a))).symm }

/-- The restriction of a quasi-coherent D-module is quasi-coherent. -/
theorem isQuasicoherentDModule_restrictDModules
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : isQuasicoherentDModule Y M) :
    isQuasicoherentDModule V ((restrictDModules j).obj M) :=
  haveI : ((forgetAction Y).obj M).IsQuasicoherent := hM
  (SheafOfModules.isQuasicoherent.{u} V.left.ringCatSheaf).prop_of_iso
    ((forgetActionRestrictIso j).app M).symm
    (inferInstanceAs (((forgetAction Y).obj M).restrict j.left).IsQuasicoherent)

/-- The direct image of a quasi-coherent D-module along a quasi-compact open immersion is
quasi-coherent. -/
theorem isQuasicoherentDModule_pushforwardDModules [QuasiCompact j.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf V)} (hM : isQuasicoherentDModule V M) :
    isQuasicoherentDModule Y ((pushforwardDModules j).obj M) :=
  haveI : ((forgetAction V).obj M).IsQuasicoherent := hM
  (SheafOfModules.isQuasicoherent.{u} Y.left.ringCatSheaf).prop_of_iso
    ((forgetActionPushforwardIso j).app M).symm
    (Scheme.Modules.isQuasicoherent_pushforward_obj (M := (forgetAction V).obj M) j.left)

/-- Restriction of quasi-coherent D-modules along an open immersion. -/
abbrev restrictQuasicoherentDModules : DModule Y ⥤ DModule V :=
  (isQuasicoherentDModule V).lift ((isQuasicoherentDModule Y).ι ⋙ restrictDModules j)
    fun M => isQuasicoherentDModule_restrictDModules j M.property

variable [QuasiCompact j.left]

/-- Direct image of quasi-coherent D-modules along a quasi-compact open immersion. -/
abbrev pushforwardQuasicoherentDModules : DModule V ⥤ DModule Y :=
  (isQuasicoherentDModule Y).lift ((isQuasicoherentDModule V).ι ⋙ pushforwardDModules j)
    fun M => isQuasicoherentDModule_pushforwardDModules j M.property

/-- Restriction of quasi-coherent D-modules is left adjoint to their direct image. -/
def restrictQuasicoherentDModulesAdjunction :
    restrictQuasicoherentDModules j ⊣ pushforwardQuasicoherentDModules j :=
  (restrictDModulesAdjunction j).restrictFullyFaithful
    (isQuasicoherentDModule Y).fullyFaithfulι (isQuasicoherentDModule V).fullyFaithfulι
    ((isQuasicoherentDModule V).liftCompιIso _ _).symm
    ((isQuasicoherentDModule Y).liftCompιIso _ _).symm

instance full_pushforwardQuasicoherentDModules : (pushforwardQuasicoherentDModules j).Full :=
  haveI : (pushforwardDModules j).Full :=
    (restrictDModulesAdjunction j).fullyFaithfulROfIsIsoCounit.full
  inferInstance

instance faithful_pushforwardQuasicoherentDModules :
    (pushforwardQuasicoherentDModules j).Faithful :=
  haveI : (pushforwardDModules j).Faithful :=
    (restrictDModulesAdjunction j).fullyFaithfulROfIsIsoCounit.faithful
  inferInstance

/-- The direct image restricts back to the module. -/
instance isIso_counit_restrictQuasicoherentDModulesAdjunction :
    IsIso (restrictQuasicoherentDModulesAdjunction j).counit :=
  inferInstance

end ClassicalLanglands
