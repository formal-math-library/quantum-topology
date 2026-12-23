/-
The balanced functor of a chain on a zigzag frame is a relative Deligne–Kelly product.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.ChainUniversal.Slots
import Canon.Lemmas.BraidedDualizability.BopDual.Universal

/-!
# Universality of a chain on a zigzag frame

`ZigzagChain.isRelativeDeligneKellyProduct`: a balanced functor whose functor of two variables
is that of a chain exhibits the braided tensor category as the relative Deligne–Kelly product
of the two algebras of the frame over their middle category.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory PrTensor TensDual

universe u

variable {k : Type u} [Field k] {A X : BrTensCat k} {I : CentralAlg A X} {J : CentralAlg X A}

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
  CentralAlg.leftAction CentralAlg.rightAction

/-- A balanced functor with the functor of a chain is a relative Deligne–Kelly product. -/
theorem ZigzagChain.isRelativeDeligneKellyProduct {fr : ZigzagFrame A X I J}
    (ch : ZigzagChain fr)
    (B : TensorCat.BalancedFunctor k X.carrier I.carrier J.carrier A.carrier)
    (hB : B.functor = ch.functor) : PrTensor.IsRelativeDeligneKellyProduct k B := by
  have : IsLocallyPresentable.{u} A.carrier := A.isPrTensor.locallyPresentable
  obtain ⟨ι, hι, ⟨e⟩, ⟨γ⟩⟩ := exists_frameSection fr fr.middle_outer
  obtain ⟨F, hF₁, b, hb₁, hb₂, hb₃⟩ := B
  subst hB
  have hs : IsCocontinuousLinear k
      (Prod.sectL A.carrier (frameSlots fr e γ hι).d₀ ⋙ fr.first) :=
    IsCocontinuousLinear.of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
      (fr.first_universal.isCocontinuousBilinear.2 (𝟙_ A.carrier))
  exact (frameSlots fr e γ hι).isRelativeDeligneKellyProduct fr.middle_dense
    ((isCocontDense_product fr.first_universal).of_iso
      (Functor.currying.counitIso.app fr.first))
    (CentralAlg.rightAction_isCocontinuousBilinear I)
    (PrTensorLemmas.leftAction_isCocontinuousBilinear J)
    ⟨ch.functor, hF₁, b, hb₁, hb₂, hb₃⟩ ch.isCocontinuousBilinear hs
    (fun a => ch.slotIso.app a)
    (fun f => by
      have h := ch.slotIso.hom.naturality f
      simp [Functor.uncurry, Prod.sectL] at h
      exact h)

end BraidedDualizability.BrDual
