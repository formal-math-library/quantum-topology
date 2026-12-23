/-
Universal shifts into presentable linear categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Fibres
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftEndomorphisms
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointCategory

/-!
# Universal shifts

A shift is universal when every shift into a presentable linear category factors through it by a
cocontinuous linear functor and such an endofunctor which fixes it is the identity.  A universal
shift for a looped action and a braided module category gives the object inserted at `N` the
endomorphisms that it has in the category at the marked point.

* `FactorizationHomology.Bridge.MarkedShift.IsUniversal`
* `FactorizationHomology.Bridge.MarkedShift.nonempty_algEquiv_end_of_isUniversal`
-/

universe w uA uE uM uT

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Canon Canon.RightActionEnd

noncomputable section

namespace FactorizationHomology.Bridge

namespace MarkedShift

variable {k : Type w} [CommRing k] {A : Type uA} [Category.{w} A] {E : Type uE} [Category.{w} E]
  [Preadditive E] [Linear k E] {M : Type uM} [Category.{w} M] [Preadditive M] [Linear k M]
  {d : AttachmentPair A E M} {T : Type uT} [Category.{w} T] [Preadditive T] [Linear k T]

/-- Every shift into a presentable linear category factors through the shift by a cocontinuous
linear functor, and such an endofunctor which fixes it is isomorphic to the identity. -/
def IsUniversal (Q : MarkedShift d k T) : Prop :=
  (∀ (T' : Pr.{w, w, w + 1} k) (Q' : MarkedShift d k T'.carrier),
      ∃ (Φ : T ⥤ T'.carrier) (_ : IsCocontinuousLinear k Φ)
        (e : Q.functor ⋙ (Functor.whiskeringRight M _ _).obj Φ ≅ Q'.functor),
        ∀ (P : E) (a : A) (m : M),
          Φ.map (Q.shift P a m).hom ≫ (e.hom.app ((d.out.obj a).obj P)).app m =
            (e.hom.app P).app ((d.into.obj a).obj m) ≫ (Q'.shift P a m).hom) ∧
    ∀ Θ : T ⥤ T, IsCocontinuousLinear k Θ →
      ∀ ζ : Q.functor ⋙ (Functor.whiskeringRight M _ _).obj Θ ≅ Q.functor,
        (∀ (P : E) (a : A) (m : M),
          Θ.map (Q.shift P a m).hom ≫ (ζ.hom.app ((d.out.obj a).obj P)).app m =
            (ζ.hom.app P).app ((d.into.obj a).obj m) ≫ (Q.shift P a m).hom) →
        Nonempty (Θ ≅ 𝟭 T)

end MarkedShift

section Endomorphisms

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k]
  {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A] [BraidedCategory A] [Preadditive A]
  [Linear k A] [IsFinitelyAccessibleCategory.{w} A]
  (hdual : ∀ x : A, IsFinitelyPresentable.{w} x → Nonempty (HasRightDual x))
  {E : Type (w + 1)} [Category.{w} E] [HasCoequalizers E] [Preadditive E] [Linear k E]
  {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)
  [∀ P a, IsIso (tau adj P a)] [G.ReflectsIsomorphisms] [G.Additive] [G.Linear k]
  [PreservesColimitsOfSize.{w, w} G] [PreservesColimitsOfShape WalkingParallelPair G]
  {L : LoopedAction act} (c : CoendCowedge A) (μB : c.pt ⟶ (algebra adj).X)
  (hA : RightDualFamily.{w} A)
  (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction O V))
  {M : Type (w + 1)} [Category.{w} M] [MonoidalLeftAction A M]
  [Canon.BraidedModuleCategory A M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{w} M]
  [HasColimitsOfSize.{w, w} M]
  [∀ X : A, PreservesColimitsOfSize.{w, w} (actionLeft M X)]
  [∀ m : M, PreservesColimitsOfSize.{w, w} (actionRight A m)]
  [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]
  [∀ m : M, (actionRight A m).Additive] [∀ m : M, (actionRight A m).Linear k]
  {D : Type (w + 1)} [Category.{w} D] [Preadditive D] [Linear k D] [HasCoequalizers D]
  {Q : MarkedShift (moduleAttachments M L) k D} (hQ : Q.IsUniversal)
  (N : M) {X : D} (iX : (Q.functor.obj O).obj N ≅ X)

include hdual hμ hQ iX in
/-- Through a universal shift an inserted object has the endomorphisms of the object inserted in the
category at the marked point. -/
theorem MarkedShift.nonempty_algEquiv_end_of_isUniversal :
    Nonempty (End (((loopTensor adj M c μB hA).obj O).obj N) ≃ₐ[k] End X) := by
  obtain ⟨Φ, ⟨hadd, hlin, hΦ⟩, e, he⟩ := hQ.1 (toPr (loopModuleCategory M c μB hA k))
    (loopTensorShift (k := k) adj c μB hA hμ hdual)
  let Φ' : D ⥤ LoopModule M c μB := Φ
  have : PreservesColimitsOfSize.{w, w} Φ' := hΦ
  have : Φ'.Additive := hadd
  have : Φ'.Linear k := hlin
  exact Q.nonempty_algEquiv_end adj c μB hA hμ Φ' e he hQ.2 N iX

end Endomorphisms

end FactorizationHomology.Bridge

end
