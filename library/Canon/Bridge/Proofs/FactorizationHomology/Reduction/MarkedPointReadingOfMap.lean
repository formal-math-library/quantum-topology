/-
The reading at a marked point from a universal shift and a comparison of pairs of attachments.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ClosedPointReadings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftTransfer

/-!
# The reading at a marked point from a comparison of pairs

A universal shift for a pair of attachments, and a map to it by equivalences from the looped action
and the braided module category, read the marked point.

* `FactorizationHomology.Bridge.markedPointReading_of_map`
-/

universe w uE' uM'

open CategoryTheory MonoidalCategory
open Canon (IsCocontinuousLinear)

noncomputable section

namespace FactorizationHomology.Bridge

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E]
  {act : A.carrier ⥤ E ⥤ E} [act.Monoidal] (L : Canon.LoopedAction act) (O : E)
  {𝕄 : Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier 𝕄.carrier]
  (EM : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier) {D : Pr.{w, w, w + 1} k}
  (i : 𝕄.carrier ⥤ D.carrier) {E' : Type uE'} [Category.{w} E'] [Preadditive E'] [Linear k E']
  {M' : Type uM'} [Category.{w} M'] [Preadditive M'] [Linear k M']
  {d : AttachmentPair A.carrier E' M'}

/-- A universal shift for a pair to which the looped action and the braided module category map by
equivalences reads the marked point, when it takes the inserted objects to the pushforwards. -/
theorem markedPointReading_of_map {Q : MarkedShift d k D.carrier} (hQ : Q.IsUniversal)
    (φ : letI := leftActionOfRight A.carrier 𝕄.carrier
      letI := loopsOfRight EM
      (moduleAttachments 𝕄.carrier L).Map d)
    [φ.left.IsEquivalence] [φ.right.IsEquivalence] (hl : IsCocontinuousLinear k φ.left)
    (hr : IsCocontinuousLinear k φ.right)
    (hOut : ∀ {P P' : E'} (g : P ⟶ P') (a b : A.carrier),
      (d.out.obj b).map ((d.out.obj a).map g) ≫ (d.assocOut P' a b).hom =
        (d.assocOut P a b).hom ≫ (d.out.obj _).map g)
    (hIn : ∀ {m m' : M'} (g : m ⟶ m') (a b : A.carrier),
      (d.into.obj b).map ((d.into.obj a).map g) ≫ (d.assocIn m' a b).hom =
        (d.assocIn m a b).hom ≫ (d.into.obj _).map g)
    (uOut : ∀ {P P' : E'} (g : P ⟶ P'),
      (d.out.obj d.one).map g ≫ (d.unitOut P').hom = (d.unitOut P).hom ≫ g)
    (uIn : ∀ {m m' : M'} (g : m ⟶ m'),
      (d.into.obj d.one).map g ≫ (d.unitIn m').hom = (d.unitIn m).hom ≫ g)
    (lOut : ∀ {P P' : E'} (g : P ⟶ P') (a : A.carrier),
      (d.out.obj a).map g ≫ (d.loopOut P' a).hom = (d.loopOut P a).hom ≫ (d.out.obj a).map g)
    (lIn : ∀ {m m' : M'} (g : m ⟶ m') (a : A.carrier),
      (d.into.obj a).map g ≫ (d.loopIn m' a).hom = (d.loopIn m a).hom ≫ (d.into.obj a).map g)
    (hi : Nonempty (φ.right ⋙ Q.functor.obj (φ.left.obj O) ≅ i)) :
    MarkedPointReading L O EM D i :=
  let := leftActionOfRight A.carrier 𝕄.carrier
  let := loopsOfRight EM
  ⟨Q.comap φ (isCocontinuousBilinear_whiskered Q.bilinear hl hr),
    hQ.comap φ hl hr hOut hIn uOut uIn lOut lIn, hi⟩

end FactorizationHomology.Bridge

end
