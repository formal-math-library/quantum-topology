import Canon.Lemmas.Braid.GammaGroup.Inverse
import Canon.Lemmas.Knot.SumQuotient

/-!
# The group of the classes of knots for the relation `R_n`

The relation `R_n` between knots (`Braid.ClosureGammaRel n`) holds between isotopic knots, is a
congruence for the connected sum, and every knot has an inverse up to it.  Hence its classes
form an abelian group under the connected sum.

* `Braid.ClosureGammaRel.exists_commGroup`: the group of the classes.
-/

open scoped Manifold

namespace Braid

/-- **The classes of knots for `R_n` form an abelian group under the connected sum**: the
product of the classes of two knots is the class of their connected sums. -/
theorem ClosureGammaRel.exists_commGroup (n : ℕ) :
    ∃ G : CommGroup (Quot (ClosureGammaRel n)),
      ∀ K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          Knot.IsConnectedSum K₁ K₂ K ∧
            G.mul (Quot.mk (ClosureGammaRel n) K₁) (Quot.mk (ClosureGammaRel n) K₂) =
              Quot.mk (ClosureGammaRel n) K := by
  obtain ⟨G, -, hG⟩ := Knot.exists_commGroup_quot
    (fun _ _ h => ClosureGammaRel.of_isotopic n h)
    (fun _ _ _ _ _ _ h₁ h₂ h h' => ClosureGammaRel.isConnectedSum n h₁ h₂ h h')
    (ClosureGammaRel.exists_inverse n)
  refine ⟨G, fun K₁ K₂ => ?_⟩
  obtain ⟨K, hK⟩ := Knot.exists_isConnectedSum K₁ K₂
  exact ⟨K, hK, hG _ _ _ hK⟩

end Braid
