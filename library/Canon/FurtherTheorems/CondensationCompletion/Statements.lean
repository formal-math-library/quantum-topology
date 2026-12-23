import Canon.HigherCat.NCategory
import Canon.HigherFusion.Condensation.Envelope

/-!
# Statements: the completion of a condensation complete category

The canonical functor of an n-category into its condensation completion, and when it is an
equivalence.
-/

universe u

open CategoryTheory HigherCat HigherFusion

namespace FurtherTheorems

/-- **The completion of a condensation complete category is equivalent to it.** Let `C` be an
(n+1)-category all of whose n-categories of morphisms are condensation complete. Then the
completion `Kar(C)` exists, it is an (n+1)-category, and the canonical functor `C ⟶ Kar(C)`,
which sends an object to its identity monad, is fully faithful. If moreover every condensation
monad in `C` splits, so that `C` is condensation complete, then this functor is an equivalence.

Catalogue: qt-thm-w-part-condensation-completion-1
See more: gaiotto-johnson-freyd-condensations-higher-categories p.19
See more: gaiotto-johnson-freyd-condensations-higher-categories p.20
Convention: n-categories are the complete n-fold Segal spaces satisfying `IsNCategory`; an equivalence is an isomorphism of the homotopy category of complete n-fold Segal spaces. -/
theorem isIso_condensationCompletion {n : ℕ} (C : InftyNCat.{u} (n + 1))
    (hC : IsNCategory C.obj) (hloc : IsLocallyCondensationComplete C.obj) :
    (∃ (K : InftyNCat.{u} (n + 1)) (ι : C ⟶ K), IsFullyFaithful ι.hom ∧
        IsCondensationEnvelope ((HigherCat.levelwiseWeakEquivalences (n + 1)).Q.map ι)) ∧
      ∀ (K : InftyNCat.{u} (n + 1))
        (ι : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
          (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K),
        IsCondensationEnvelope ι →
          IsNCategory K.obj ∧ (IsCondensationComplete C.obj → IsIso ι) := sorry

end FurtherTheorems
