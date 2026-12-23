import Canon.Braid.ShortCircuit
import Canon.Knot.ConnectedSum

/-!
# Goussarov groups of knots: statements

The connected sum makes the set of classes of knots up to γ_n-equivalence an abelian group.
-/

open scoped Manifold

namespace Braid

/-- The theorem of Goussarov and Habiro on the classes of knots up to γ_n-equivalence, for a
positive integer `n`. First, the γ_n-equivalence of knots is an equivalence relation. Second, the
connected sum is compatible with it: connected sums of γ_n-equivalent knots are γ_n-equivalent.
Third, the connected sum makes the set of classes an abelian group: the set of classes carries
the structure of an abelian group in which the product of the classes of any two knots is the
class of a connected sum of the two knots, and so, by the second part, of each of their connected
sums.

Catalogue: qt-thm-goussarov-habiro-theorem-on-n-equivalence-classes-of-knots
First proved or stated (we believe): Goussarov (1994), On n-equivalence of knots and invariants of finite degree; Stanford (1998), Vassiliev invariants and knots modulo pure braid subgroups [for closures of braids]; Habiro (2000), Claspers and finite type invariants of links. -/
theorem gammaEquivalent_classes_commGroup (n : ℕ) (hn : 0 < n) :
    Equivalence (GammaEquivalent n) ∧
      (∀ K₁ K₂ K K₁' K₂' K' :
          Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        GammaEquivalent n K₁ K₁' → GammaEquivalent n K₂ K₂' →
          Knot.IsConnectedSum K₁ K₂ K → Knot.IsConnectedSum K₁' K₂' K' →
            GammaEquivalent n K K') ∧
        ∃ G : CommGroup (Quot (GammaEquivalent n)),
          ∀ K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
              Knot.IsConnectedSum K₁ K₂ K ∧
                G.mul (Quot.mk (GammaEquivalent n) K₁) (Quot.mk (GammaEquivalent n) K₂) =
                  Quot.mk (GammaEquivalent n) K := sorry

end Braid
