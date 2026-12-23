/-
Endomorphisms of inserted objects from a universal shift.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftModule

/-!
# Endomorphisms from a universal shift

A shift into a category through which the shift into the category at a marked point factors, and
out of which endofunctors that fix the shift are identities, gives every inserted object the same
algebra of endomorphisms.

* `FactorizationHomology.Bridge.MarkedShift.nonempty_algEquiv_end`
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Canon Canon.RightActionEnd

noncomputable section

namespace FactorizationHomology.Bridge

universe w v u u' uE uT

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [Preadditive A]
  [Linear k A]
  {E : Type uE} [Category.{v} E] [HasCoequalizers E] [Preadditive E] [Linear k E]
  {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)
  [∀ P a, IsIso (tau adj P a)] [G.ReflectsIsomorphisms]
  [PreservesColimitsOfShape WalkingParallelPair G]
  {L : LoopedAction act} (c : CoendCowedge A) (μB : c.pt ⟶ (algebra adj).X)
  (hA : RightDualFamily.{v} A)
  (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction O V))
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M]
  [Canon.BraidedModuleCategory A M] [Preadditive M] [Linear k M] [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)]
  [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]
  {D : Type uT} [Category.{v} D] [Preadditive D] [Linear k D] [HasCoequalizers D]
  (Q : MarkedShift (moduleAttachments M L) k D) (Φ : D ⥤ LoopModule M c μB)
  [PreservesColimitsOfSize.{v, v} Φ] [Φ.Additive] [Φ.Linear k]
  (e : Q.functor ⋙ (Functor.whiskeringRight M _ _).obj Φ ≅ loopTensor adj M c μB hA)
  (he : ∀ (P : E) (a : A) (m : M),
    Φ.map (Q.shift P a m).hom ≫ (e.hom.app ((act.obj a).obj P)).app m =
      (e.hom.app P).app (a ⊙ₗ m) ≫ (loopShift adj c μB hA P a m).hom)
  (hD : ∀ Θ : D ⥤ D, IsCocontinuousLinear k Θ →
    ∀ ζ : Q.functor ⋙ (Functor.whiskeringRight M _ _).obj Θ ≅ Q.functor,
    (∀ (P : E) (a : A) (m : M),
      Θ.map (Q.shift P a m).hom ≫ (ζ.hom.app ((act.obj a).obj P)).app m =
        (ζ.hom.app P).app (a ⊙ₗ m) ≫ (Q.shift P a m).hom) →
    Nonempty (Θ ≅ 𝟭 D))
  (N : M) {X : D} (iX : (Q.functor.obj O).obj N ≅ X)

include hμ he hD iX in
/-- Through a universal shift an inserted object has the endomorphisms of the object inserted in the
category at the marked point. -/
theorem MarkedShift.nonempty_algEquiv_end :
    Nonempty (End (((loopTensor adj M c μB hA).obj O).obj N) ≃ₐ[k] End X) := by
  have : PreservesColimitsOfSize.{v, v} ((Q.toLoopBalanced O).functor.obj O) :=
    (Q.bilinear.cocontinuousLinear_left O).preservesColimits
  have : ((Q.toLoopBalanced O).functor.obj O).Additive :=
    (Q.bilinear.cocontinuousLinear_left O).additive
  have : ((Q.toLoopBalanced O).functor.obj O).Linear k :=
    (Q.bilinear.cocontinuousLinear_left O).linear
  have (m : M) : PreservesColimitsOfShape WalkingParallelPair
      ((Q.toLoopBalanced O).functor.flip.obj m) := by
    have : PreservesColimitsOfSize.{v, v} ((Q.toLoopBalanced O).functor.flip.obj m) :=
      (Q.bilinear.cocontinuousLinear_right m).preservesColimits
    have := preservesSmallestColimits_of_preservesColimits
      ((Q.toLoopBalanced O).functor.flip.obj m)
    infer_instance
  obtain ⟨g⟩ := nonempty_algEquiv_end_loopTensor adj c μB hA (Q.toLoopBalanced O) Φ hμ e he hD
    (k := k) O N
  have e₁ : Linear.homCongr k iX iX (𝟙 _) = 𝟙 X := by simp [Linear.homCongr_apply]
  have e₂ (f h : End ((Q.functor.obj O).obj N)) : Linear.homCongr k iX iX (h ≫ f) =
      Linear.homCongr k iX iX h ≫ Linear.homCongr k iX iX f := by simp [Linear.homCongr_apply]
  exact ⟨AlgEquiv.trans (show _ ≃ₐ[k] End ((Q.functor.obj O).obj N) from g)
    (AlgEquiv.ofLinearEquiv (Linear.homCongr k iX iX) e₁ e₂)⟩

end FactorizationHomology.Bridge

end
