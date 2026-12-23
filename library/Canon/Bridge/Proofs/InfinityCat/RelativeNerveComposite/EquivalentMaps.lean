import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration

/-!
# Natural equivalences and equivalent maps

Two maps to a quasicategory are naturally equivalent exactly when they are equivalent vertices of the
quasicategory of maps.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory Limits

namespace InfinityCat

/-- Naturally equivalent maps are equivalent. -/
theorem AreNaturallyEquivalent.areEquivalentMaps {A X : SSet.{u}} [Quasicategory X] {f g : A ⟶ X}
    (h : AreNaturallyEquivalent f g) : AreEquivalentMaps f g :=
  (areNaturallyEquivalent_iff.1 h).elim fun H hH => .of_homotopy H hH

/-- Equivalent maps into a quasicategory are naturally equivalent. -/
theorem areNaturallyEquivalent_of_areEquivalentMaps {A X : SSet.{u}} [Quasicategory X]
    {f g : A ⟶ X} (h : AreEquivalentMaps f g) : AreNaturallyEquivalent f g :=
  areNaturallyEquivalent_iff.2 h.exists_homotopy

end InfinityCat
