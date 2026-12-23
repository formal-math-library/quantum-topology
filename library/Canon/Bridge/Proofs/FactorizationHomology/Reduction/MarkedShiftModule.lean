/-
The shift into the category at a marked point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftData
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointLinear

/-!
# The attachments of a looped action and the shift at a marked point

A looped action on `E` and a braided module category `M` are a pair of attachments, and the
bifunctor into the category at a marked point is a shift for them.  A shift for them gives a loop
balanced bifunctor.

* `FactorizationHomology.Bridge.moduleAttachments`: the pair.
* `FactorizationHomology.Bridge.loopTensorShift`: the shift into the category at a marked point.
* `FactorizationHomology.Bridge.MarkedShift.toLoopBalanced`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Canon Canon.RightActionEnd

noncomputable section

namespace FactorizationHomology.Bridge

universe w v u u' uE uT

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {E : Type uE} [Category.{v} E] (M : Type u') [Category.{v} M] [MonoidalLeftAction A M]
  [Canon.BraidedModuleCategory A M]

attribute [local instance] endofunctorMonoidalCategory

variable {act : A ⥤ E ⥤ E} [act.Monoidal] (L : LoopedAction act)

/-- The pair of attachments of a looped action and a braided module category. -/
@[simps mul one braid out into]
def moduleAttachments : AttachmentPair A E M where
  mul := MonoidalCategory.curriedTensor A
  one := 𝟙_ A
  braid := β_
  out := act
  into := MonoidalLeftAction.curriedAction A M
  assocOut P a b := (Functor.Monoidal.μIso act a b).app P
  assocIn m a b := (αₗ b a m).symm ≪≫ (MonoidalLeftAction.actionRight A m).mapIso (β_ b a)
  unitOut P := (Functor.Monoidal.εIso act).symm.app P
  unitIn m := λₗ[A] m
  loopOut P a := (L.loop a).app P
  loopIn m a := BraidedModuleCategory.loop a m

variable {M} {L}

section Balanced

variable {k : Type w} [CommRing k] [Preadditive E] [Linear k E] [Preadditive M] [Linear k M]
  {T : Type uT} [Category.{v} T] [Preadditive T] [Linear k T]

/-- A shift for a looped action and a braided module category is loop balanced. -/
def MarkedShift.toLoopBalanced (Q : MarkedShift (moduleAttachments M L) k T) (O : E) :
    LoopBalanced M O L T where
  functor := Q.functor
  shift := Q.shift
  shift_natural_left g a m := Q.shift_natural_left g a m
  shift_natural_middle P {_ _} h m := Q.shift_natural_middle P h m
  shift_natural_right P a {_ _} f := Q.shift_natural_right P a f
  shift_tensor a b m := by
    refine (Q.shift_tensor O a b m).trans (congrArg (fun t => (Q.functor.obj O).map t ≫ _) ?_)
    change ((αₗ a b m).inv ≫ (β_ a b).hom ⊵ₗ m) ≫ (β_ a b).inv ⊵ₗ m = _
    simp
  shift_unit m := Q.shift_unit O m
  shift_loop P a m := Q.shift_loop P a m

end Balanced

variable {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G) (c : CoendCowedge A)
  (μB : c.pt ⟶ (algebra adj).X) (hA : RightDualFamily.{v} A) [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)] [∀ P a, IsIso (tau adj P a)]
  [IsFinitelyAccessibleCategory.{v} A]
  (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction O V))
  (hdual : ∀ V : A, IsFinitelyPresentable.{v} V → Nonempty (HasRightDual V))
  {k : Type w} [CommRing k] [Preadditive A] [Linear k A] [Preadditive E] [Linear k E]
  [G.Additive] [G.Linear k] [PreservesColimitsOfSize.{v, v} G] [Preadditive M] [Linear k M]
  [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]
  [∀ m : M, (actionRight A m).Additive] [∀ m : M, (actionRight A m).Linear k]

/-- The shift into the category at a marked point. -/
def loopTensorShift : MarkedShift (moduleAttachments M L) k (LoopModule M c μB) where
  functor := loopTensor adj M c μB hA
  bilinear := loopTensor_isCocontinuousBilinear adj c μB hA
  shift := loopShift adj c μB hA
  shift_natural_left g a m := loopShift_natural_left adj c μB hA g a m
  shift_natural_middle P {_ _} h m := loopShift_natural_middle adj c μB hA P h m
  shift_natural_right P a {_ _} f := loopShift_natural_right adj c μB hA P a f
  shift_tensor P a b m := by
    refine (loopShift_tensor adj c μB hA P a b m).trans
      (congrArg (fun t => ((loopTensor adj M c μB hA).obj P).map t ≫ _) ?_)
    change _ = ((αₗ a b m).inv ≫ (β_ a b).hom ⊵ₗ m) ≫ (β_ a b).inv ⊵ₗ m
    simp
  shift_unit P m := loopShift_unit adj c μB hA P m
  shift_loop P a m := loopTensor_loop adj c μB hA L hμ hdual P a m

end FactorizationHomology.Bridge

end
