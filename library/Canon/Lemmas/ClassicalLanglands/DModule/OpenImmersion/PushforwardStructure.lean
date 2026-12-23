import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.PushforwardModules
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.TransferLeft

/-!
# The pushforward of D-modules along an isomorphism

Along an open immersion the pushforward through the transfer bimodule is the pushforward of
sections; along a surjective one, so along an isomorphism, it takes functions to functions.

## Main results

* `ClassicalLanglands.pushforwardDModuleOpenIso`
* `ClassicalLanglands.nonempty_iso_pushforwardDModule_structureModule`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {V Y : Over (Spec (CommRingCat.of k))}
  [Smooth V.hom] [Smooth Y.hom] (j : V ⟶ Y) [IsOpenImmersion j.left]

attribute [local instance] sectionsAlgebra

/-- Along an open immersion the pushforward through the transfer bimodule is the pushforward of
sections. -/
def pushforwardDModuleOpenIso : pushforwardDModule j ≅ pushforwardDModules j :=
  Functor.isoWhiskerRight (sheafTensorTransferLeftIso j) _ ≪≫
    Functor.isoWhiskerLeft (toGermModules j) (pushforwardModulesOpenIso j).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (@asIso _ _ _ _ (pushforwardIsoAdjunction (operatorsGermsIso j).symm).unit
            (isIso_unit_pushforwardIsoAdjunction _)).symm _ ≪≫
          (pushforwardDModules j).leftUnitor

/-- Along a surjective open immersion functions go to functions. -/
theorem nonempty_iso_pushforwardDModule_structureModule (hj : j.left.opensRange = ⊤) :
    Nonempty ((pushforwardDModule j).obj (structureModule V) ≅ structureModule Y) := by
  have hle : ∀ W : Y.left.Opens, W ≤ j.left.opensRange := fun W => by rw [hj]; exact le_top
  let f : structureModule Y ⟶ (pushforwardDModules j).obj (structureModule V) :=
    ⟨PresheafOfModules.homMk
      { app := fun W => AddCommGrpCat.ofHom
          (sectionsAlgEquiv j (hle W.unop) rfl).toAlgHom.toRingHom.toAddMonoidHom
        naturality := fun W W' i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s =>
          (restrict_sectionsAlgEquiv j (hle W.unop) rfl (hle W'.unop) rfl i.unop.le
            ((Opens.map j.left.base).map i.unop).le s).symm) }
      fun W P s => (pullOperators_apply j (j.left.image_preimage_le W.unop) P le_rfl
        (hle W.unop) ⟨_, le_rfl⟩ rfl s).symm⟩
  have : ∀ W, IsIso (f.val.app W) := fun W => (ConcreteCategory.isIso_iff_bijective _).2
    (sectionsAlgEquiv j (hle W.unop) rfl).bijective
  have : IsIso ((SheafOfModules.forget _).map f) :=
    (PresheafOfModules.isoMk (fun W => asIso (f.val.app W))
      fun {_ _} i => f.val.naturality i).isIso_hom
  have : IsIso f := isIso_of_reflects_iso f (SheafOfModules.forget _)
  exact ⟨(pushforwardDModuleOpenIso j).app _ ≪≫ (asIso f).symm⟩

end ClassicalLanglands
