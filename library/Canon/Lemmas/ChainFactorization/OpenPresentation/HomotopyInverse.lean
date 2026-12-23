/-
The category of a theory and the theory of a category are homotopy inverse.
-/
import Canon.ChainFactorization.HomotopyEquivalence
import Canon.ChainFactorization.TCFT.ExtendedCategory
import Canon.Lemmas.ChainFactorization.OpenPresentation.CategoryRoundTrip
import Canon.Lemmas.ChainFactorization.OpenPresentation.TheoryRoundTrip

/-!
# Open theories and extended categories are homotopy inverse

An open theory is evaluated on the generators of the category of open surfaces; an extended
category gives back a theory by the values of chains of cells, and both composites are
quasi-isomorphic to the identities.

## Main results

* `ChainFactorization.areHomotopyInverse_extendedCategory`: the two functors are homotopy
  inverse.
* `ChainFactorization.exists_areHomotopyInverse_extendedCategory`: the first has an inverse.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory TheoryCalabiYau

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The category of a theory keeps quasi-isomorphisms: the map at a sequence of intervals is the
component at that object. -/
theorem isHomotopical_extendedCategory :
    (extendedCategory K d L).IsHomotopical (theoryQuasiIso K (Open K d L))
      UnitalExtendedCalabiYau.quasiIso :=
  fun _ _ _ hφ α => hφ (TheoryCalabiYau.openObject α)

/-- The category of a theory and the theory of a category are homotopy inverse. -/
theorem areHomotopyInverse_extendedCategory :
    AreHomotopyInverse (theoryQuasiIso.{u, u, u, u} K (Open K d L))
      (UnitalExtendedCalabiYau.quasiIso :
        MorphismProperty (UnitalExtendedCalabiYau.{u, u, u} K L d))
      (extendedCategory K d L) (calabiYauToOpenTCFT K d L) := by
  have hF := isHomotopical_extendedCategory K d L
  have hG := isHomotopical_calabiYauToOpenTCFT K d L
  exact ⟨hF, hG,
    .rel _ _ ⟨fun _ _ f hf => hF _ (hG f hf), fun _ _ _ hf => hf, categoryRoundTrip K d L,
      fun Φ => quasiIso_categoryRoundTrip Φ⟩,
    .rel _ _ ⟨fun _ _ f hf => hG _ (hF f hf), fun _ _ _ hf => hf, theoryRoundTrip K d L,
      fun Φ => quasiIso_theoryRoundTrip Φ⟩⟩

/-- The category of a theory is one half of a quasi-equivalence. -/
theorem exists_areHomotopyInverse_extendedCategory :
    ∃ G, AreHomotopyInverse (theoryQuasiIso.{u, u, u, u} K (Open K d L))
      (UnitalExtendedCalabiYau.quasiIso :
        MorphismProperty (UnitalExtendedCalabiYau.{u, u, u} K L d))
      (extendedCategory K d L) G :=
  ⟨_, areHomotopyInverse_extendedCategory K d L⟩

end ChainFactorization

end
