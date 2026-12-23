import Canon.BraidedDualizability.Base.Proofs.DualInverse
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.FiniteEquivalence
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.UnitEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Compact

/-!
# A Morita criterion with finite semisimple inverse

A finite semisimple bimodule between multifusion central algebras that satisfies the Morita
criterion is inverse to its dual, and the dual is finite semisimple.

* `BraidedDualizability.Objects.areFiniteEquivalent_of_morita`

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Theorem 7.12.11 and
Proposition 7.17.5.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.Objects

open Canon

universe w

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular TensorCatBimodule.isBilinearAction
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'
  TensorCat.isBilinearAction TensorCat.preservesColimits_actionLeft
  TensorCat.preservesColimits_actionRight TensorCat.preservesColimits_actionRight'

variable {k : Type w} [Field k] [CharZero k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D : CentralAlgebra A B} (M : CenteredBimodule C D)

/-- A finite semisimple bimodule between multifusion algebras whose right action sees the
morphisms of compact objects and the compact-preserving endofunctors, and which reaches the unit
of the left algebra, is a finite equivalence, with inverse its dual. -/
theorem areFiniteEquivalent_of_morita (hC : C.IsMultifusion) (hD : D.IsMultifusion)
    (hM : M.IsFiniteSemisimple)
    (hhom : ∀ d d' : D.carrier, IsFinitelyPresentable.{w} d → IsFinitelyPresentable.{w} d' →
      ∀ α : MonoidalRightAction.actionRight M.carrier d ⟶
          MonoidalRightAction.actionRight M.carrier d',
        (∀ (c : C.carrier) (m : M.carrier),
          (BimoduleCategory.middle k c m d).hom ≫ c ⊴ₗ α.app m =
            α.app (c ⊙ₗ m) ≫ (BimoduleCategory.middle k c m d').hom) →
        ∃! f : d ⟶ d', ∀ m, α.app m = m ⊴ᵣ f)
    (hend : ∀ F : CocontinuousModuleFunctor k C.carrier M.carrier M.carrier,
      IsCompactPreserving F.obj.functor → ∃ d : D.carrier,
        Nonempty (Retract F (d ⊙ₗ CocontinuousModuleFunctor.idObj k C.carrier M.carrier)))
    (hunit : ∃ (φ : CocontinuousModuleFunctor k C.carrier M.carrier C.carrier) (m : M.carrier),
      Nonempty (Retract (𝟙_ C.carrier) (φ.obj.functor.obj m))) :
    AreFiniteEquivalent C D := by
  have := hM.locallySmall hC C.carrier
  have := hM.locallySmall hC M.carrier
  have := hM.isLocallyPresentable_dual hC
  have := hM.isLocallyPresentable_moduleFunctors hM hC
  have hMd := hM.dual hC
  suffices h : M.IsComposite M.dual C.identityBimodule ∧
      M.dual.IsComposite M D.identityBimodule from ⟨⟨M, M.dual, h.1, h.2⟩, hM, hMd⟩
  have hC' := hC
  have hM' := hM
  obtain ⟨⟨iC, hC⟩, ⟨iD, hD⟩, ⟨iM, hM⟩⟩ := And.intro hC (And.intro hD hM)
  let _ := iC.abelian
  let _ := iD.abelian
  let _ := iM.abelian
  have : HasColimitsOfSize.{w, w} D.carrier := IsIndFiniteSemisimple.hasColimits k
  obtain ⟨g, U, adj, ⟨hg, hUc⟩, hU, htau, hsplit⟩ :=
    exists_splitGenerator (k := k) M.isCocontinuousLinear_left' M.isCocontinuousLinear_left
  obtain ⟨s, hl, hr, hs⟩ := InternalEnd.exists_bimodule_section M.isCocontinuousLinear_left'
    M.isCocontinuousLinear_left adj hU hUc hsplit
  have hgd : ∀ d : D.carrier, IsFinitelyPresentable.{w} d →
      IsFinitelyPresentable.{w} (g ⊙ᵣ d) := fun d hd ↦
    have := hd
    isCompactPreserving_actionRight M.isCocontinuousLinear_right d g hg
  have hfree : ∀ x : M.carrier, ∃ (ι : Type w) (S : ι → M.carrier) (c : Cofan S),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ x) ∧ ∀ i, ∃ d : D.carrier, Nonempty (Retract
        (CocontinuousModuleFunctor.free adj hU M.isCocontinuousLinear_left' (S i))
        (d ⊙ₗ CocontinuousModuleFunctor.idObj k C.carrier M.carrier)) := fun x ↦ by
    obtain ⟨ι, S, c, hS, hc, e⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) x
    refine ⟨ι, S, c, hc, e, fun i ↦ hend _ fun m hm ↦ ?_⟩
    have := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hS i)
    have := hUc m hm
    exact isFinitelyPresentable_actionObj (k := k) M.isCocontinuousLinear_left (U.obj m) (S i)
  have := CocontinuousModuleFunctor.isEquivalence_actionRight_idObj adj hsplit hgd hhom hU
    M.isCocontinuousLinear_left' hl hr hs hfree
  exact isComposite_dual_of_isEquivalence M hC' hM' hunit

end BraidedDualizability.Objects
