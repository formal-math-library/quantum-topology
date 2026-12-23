import Canon.HigherFusion.Condensation.Envelope.Proofs
import Canon.FurtherTheorems.CondensationCompletion.Statements

/-!
# The completion of a condensation complete category: proof

Any fully faithful functor into a condensation complete higher category whose objects are
condensates of its values is the canonical one into the condensation completion, up to equivalence.
For a condensation complete category the identity is such a functor.
-/

universe u

open CategoryTheory HigherCat HigherFusion

namespace FurtherTheorems

/-! The statement is read with the arrows of the category structure of complete Segal spaces. -/

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- **The completion of a condensation complete category is equivalent to it.**

Route: condensation monads and bimodules are not unpacked. That the completion exists, that the
canonical functor is fully faithful and that the completion is an n-category are parts of
`HigherFusion.condensationCompletion_idempotent_proved`. If `C` is condensation complete, its
identity is fully faithful and exhausted by condensates, so it agrees with the canonical functor up
to an equivalence of the targets (`HigherFusion.Condensation.isIso_of_isCondensationEnvelope`);
behind this is that restriction along such functors is an equivalence into condensation complete
targets (`HigherFusion.Condensation.restrictionEquivalence`). -/
theorem isIso_condensationCompletion_proved {n : ℕ} (C : InftyNCat.{u} (n + 1))
    (hC : IsNCategory C.obj) (hloc : IsLocallyCondensationComplete C.obj) :
    (∃ (K : InftyNCat.{u} (n + 1)) (ι : C ⟶ K), IsFullyFaithful ι.hom ∧
        IsCondensationEnvelope ((HigherCat.levelwiseWeakEquivalences (n + 1)).Q.map ι)) ∧
      ∀ (K : InftyNCat.{u} (n + 1))
        (ι : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
          (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K),
        IsCondensationEnvelope ι →
          IsNCategory K.obj ∧ (IsCondensationComplete C.obj → IsIso ι) :=
  have h := condensationCompletion_idempotent_proved C hC hloc
  ⟨h.1, fun K ι hι => ⟨(h.2 K ι hι).1, fun cC => Condensation.isIso_of_isCondensationEnvelope
    (Condensation.restrictionEquivalence n) cC hι⟩⟩

end FurtherTheorems
