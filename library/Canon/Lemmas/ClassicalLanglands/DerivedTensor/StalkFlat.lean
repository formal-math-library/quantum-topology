import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SheafTensorOnSheaves
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorTensor
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian

/-!
# Tensoring with a bimodule flat on stalks is exact

If at every point the stalk of `T` is flat over the stalk of the ring acting from the right, then
`M ↦ T ⊗ M` keeps monomorphisms of sheaves of modules; being a left adjoint it is then exact.

## Main results

* `ClassicalLanglands.RelativeBimodule.IsStalkFlat.preservesHomology_sheafTensorOnSheaves`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (moduleStalk)

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)

/-- The stalks of `T` are flat over the stalks of the ring acting from the right. -/
def IsStalkFlat : Prop :=
  ∀ (x : X) {N N' : ModuleCat.{u} (DerivedTensor.ringStalk R.obj (f x))} (g : N ⟶ N'),
    Function.Injective g.hom → Function.Injective ((T.stalkTensor x).map g).hom

instance additive_sheafHom : T.sheafHom.Additive :=
  haveI : (SheafOfModules.forget R ⋙ T.tensor ⋙
      PresheafOfModules.sheafification (𝟙 S.obj)).Additive :=
    inferInstanceAs (SheafOfModules.forget R ⋙ T.sheafTensor).Additive
  T.sheafTensorAdjunction.right_adjoint_additive

variable {T} (hT : T.IsStalkFlat)

include hT

/-- Tensoring with a bimodule flat on stalks keeps monomorphisms. -/
theorem IsStalkFlat.mono_map {M M' : SheafOfModules.{u} R} (g : M ⟶ M') [Mono g] :
    Mono (T.sheafTensorOnSheaves.map g) := by
  have hx : ∀ x, Mono ((SheafOfModules.stalkAb S x).map (T.sheafTensorOnSheaves.map g)) :=
    fun x => by
      have := DerivedTensor.preservesHomology_moduleStalk (R := R.obj) (y := f x)
      have hg : Function.Injective
          ((moduleStalk R.obj (f x)).map ((SheafOfModules.forget R).map g)).hom :=
        (ModuleCat.mono_iff_injective _).1 inferInstance
      have := (AddCommGrpCat.mono_iff_injective _).2 (hT x _ hg)
      exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
        (Arrow.isoMk ((T.sheafTensorStalkIso x).app _) ((T.sheafTensorStalkIso x).app _)
          ((T.sheafTensorStalkIso x).hom.naturality ((SheafOfModules.forget R).map g)).symm)).2 this
  exact Preadditive.mono_of_cancel_zero _ fun h hh => SheafOfModules.hom_ext_stalkAb fun x => by
    have := hx x
    rw [Functor.map_zero, ← cancel_mono ((SheafOfModules.stalkAb S x).map
      (T.sheafTensorOnSheaves.map g)), zero_comp, ← Functor.map_comp, hh, Functor.map_zero]

/-- Tensoring with a bimodule flat on stalks is exact. -/
theorem IsStalkFlat.preservesHomology_sheafTensorOnSheaves :
    T.sheafTensorOnSheaves.PreservesHomology := by
  have : T.sheafTensorOnSheaves.IsLeftAdjoint := T.sheafTensorAdjunction.isLeftAdjoint
  have : T.sheafTensorOnSheaves.PreservesMonomorphisms := ⟨fun g _ => hT.mono_map g⟩
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels T.sheafTensorOnSheaves

theorem IsStalkFlat.preservesFiniteLimits_sheafTensorOnSheaves :
    PreservesFiniteLimits T.sheafTensorOnSheaves := by
  have := hT.preservesHomology_sheafTensorOnSheaves
  exact Functor.preservesFiniteLimits_of_preservesHomology T.sheafTensorOnSheaves

theorem IsStalkFlat.preservesFiniteColimits_sheafTensorOnSheaves :
    PreservesFiniteColimits T.sheafTensorOnSheaves := by
  have := hT.preservesHomology_sheafTensorOnSheaves
  exact Functor.preservesFiniteColimits_of_preservesHomology T.sheafTensorOnSheaves

end ClassicalLanglands.RelativeBimodule
