import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension

/-!
# Extension from a quasi-compact open keeps quasi-coherence

The extension `j_* j^*` of modules over the structure sheaf from a quasi-compact open, given
sectionwise, agrees with the Čech term of the open and so preserves quasi-coherence.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_extendFromOpen`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ClassicalLanglands

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (D : X.Opens) [QuasiCompact D.ι] (M : X.Modules) [M.IsQuasicoherent]

/-- The extension from a quasi-compact open of a quasi-coherent module is quasi-coherent. -/
theorem isQuasicoherent_extendFromOpen :
    (show X.Modules from (extendFromOpen D X.ringCatSheaf).obj M).IsQuasicoherent := by
  let e : (extendFromOpen D X.ringCatSheaf).obj M ≅ extendOpen D M :=
    { hom := homOfSections (fun W => (extendEquiv D M W).symm.toAddMonoidHom)
        (fun {_ _} h x => (extendEquiv D M _).injective
          ((AddEquiv.apply_symm_apply _ _).trans ((extendEquiv_res h _).trans
            (congrArg (fun z => M.res (inf_le_inf_left D h) z) (AddEquiv.apply_symm_apply _ _))).symm))
        (fun W r x => (extendEquiv D M W).injective
          ((AddEquiv.apply_symm_apply _ _).trans ((extendEquiv_smul (M := M) r _).trans
            (congrArg (fun z => X.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op r • z)
              (AddEquiv.apply_symm_apply _ _))).symm))
      inv := homOfSections (fun W => (extendEquiv D M W).toAddMonoidHom)
        (fun h x => extendEquiv_res h x) (fun W r x => extendEquiv_smul (M := M) r x)
      hom_inv_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <|
        LinearMap.ext fun x => (extendEquiv D M W.unop).apply_symm_apply x
      inv_hom_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <|
        LinearMap.ext fun x => (extendEquiv D M W.unop).symm_apply_apply x }
  exact (Scheme.Modules.qcProp X).prop_of_iso e.symm (isQuasicoherent_extendOpen D M)

end AlgebraicGeometry.Scheme.Modules

end
