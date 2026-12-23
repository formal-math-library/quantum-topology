/-
A 2-morphism of BrFus that is free of rank one on both sides on one generator is invertible.
-/
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.BimoduleData
import Canon.BraidedDualizability.Base.Proofs.DualInverse
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FreeEndofunctors
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Compact

/-!
# Free bimodule categories of rank one are invertible

Let `M` be a finite semisimple centered bimodule category from `C` to `D` with an object `g` on
which both actions are equivalences. Its dual, the category of module functors to `C`, is an
inverse: evaluation and right action are the two comparisons.

* `BraidedDualizability.LevelOne.exists_inverse_of_generator`: the inverse, in `BrFus`.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 7.12.
-/

universe u w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

section

open Canon

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular TensorCatBimodule.isBilinearAction
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'
  TensorCat.isBilinearAction TensorCat.preservesColimits_actionLeft
  TensorCat.preservesColimits_actionRight TensorCat.preservesColimits_actionRight'

variable {k : Type w} [Field k] [CharZero k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D : CentralAlgebra A B} (M : CenteredBimodule C D) (g : M.carrier)
  [(MonoidalLeftAction.actionRight C.carrier g : C.carrier ⥤ M.carrier).IsEquivalence]
  [(MonoidalRightAction.actionLeft D.carrier g : D.carrier ⥤ M.carrier).IsEquivalence]

include g in
/-- A finite semisimple centred bimodule with a two-sided generator has an inverse. -/
theorem exists_isComposite_inverse (hC : C.IsMultifusion) (hM : M.IsFiniteSemisimple) :
    ∃ N : CenteredBimodule D C, N.IsFiniteSemisimple ∧
      M.IsComposite N C.identityBimodule ∧ N.IsComposite M D.identityBimodule := by
  have := hM.locallySmall hC C.carrier
  have := hM.locallySmall hC M.carrier
  have := hM.isLocallyPresentable_dual hC
  have := isEquivalence_actionRight_idObj (k := k) (C := C.carrier) (D := D.carrier)
    M.isCocontinuousLinear_left' g
  exact ⟨M.dual, CenteredBimodule.IsFiniteSemisimple.dual hM hC,
    isComposite_dual_of_isEquivalence M hC hM (exists_retract_unit (k := k) (C := C.carrier)
      M.isCocontinuousLinear_left' g C.isCocontinuousLinear_tensorRight)⟩

end

open PrTensor Canon.Bridge.PrTensorCells

variable {k : Type u} [Field k] [CharZero k] {S : SubBrTens k} {X Y : S.Obj}

/-- A 2-morphism of `BrFus` with an object on which both actions are equivalences has an inverse
2-morphism, the composites being presented by the two identities. -/
theorem exists_inverse_of_generator (hS : S.IsBrFus) {C D : S.One X Y} (M : S.Two C D)
    (g : M.1.carrier)
    (hl : ((MonoidalLeftAction.curriedAction C.1.carrier M.1.carrier).flip.obj g).IsEquivalence)
    (hr : ((MonoidalRightAction.curriedAction D.1.carrier M.1.carrier).flip.obj g).IsEquivalence) :
    ∃ N : S.Two D C,
      Nonempty (CenteredBimod.Composite M.1 N.1 (CenteredBimod.regular C.1)) ∧
        Nonempty (CenteredBimod.Composite N.1 M.1 (CenteredBimod.regular D.1)) := by
  obtain ⟨-, -, hone, htwo, -⟩ := hS
  have : (MonoidalLeftAction.actionRight (alg C.1).carrier (D := (centered M.1).carrier) g :
      (alg C.1).carrier ⥤ (centered M.1).carrier).IsEquivalence := hl
  have : (MonoidalRightAction.actionLeft (alg D.1).carrier (D := (centered M.1).carrier) g :
      (alg D.1).carrier ⥤ (centered M.1).carrier).IsEquivalence := hr
  obtain ⟨U, hU, h₁, h₂⟩ := exists_isComposite_inverse (centered M.1) g
    ((Closure.isOne_iff C.1).1 ((hone C.1).1 C.2))
    (Closure.exists_isIndFiniteSemisimple ((htwo M.1).1 M.2))
  obtain ⟨N, rfl⟩ := BimoduleAdjoints.exists_centered_eq U
  rw [← centered_regular] at h₁ h₂
  exact ⟨⟨N, (htwo (C := D) (D := C) N).2 (Closure.isFiniteSemisimple_of_ind hU)⟩,
    nonempty_centeredComposite_of_isComposite h₁, nonempty_centeredComposite_of_isComposite h₂⟩

end BraidedDualizability.LevelOne
