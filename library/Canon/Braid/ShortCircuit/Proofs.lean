import Canon.Braid.ShortCircuit.Statements
import Canon.Lemmas.Braid.GammaGroup.Bridge

/-!
# Goussarov groups of knots: proof

The connected sum makes the set of classes of knots up to γ_n-equivalence an abelian group.
-/

open scoped Manifold

/- The statement is elaborated with the charts of a normed space on itself; the lemma files
imported here bring in another instance for the same charts, which would otherwise be chosen. -/
attribute [local instance 2000] chartedSpaceSelf

namespace Braid

/-- The theorem of Goussarov and Habiro on the classes of knots up to γ_n-equivalence, for a
positive integer `n`. First, the γ_n-equivalence of knots is an equivalence relation. Second, the
connected sum is compatible with it: connected sums of γ_n-equivalent knots are γ_n-equivalent.
Third, the connected sum makes the set of classes an abelian group: the set of classes carries
the structure of an abelian group in which the product of the classes of any two knots is the
class of a connected sum of the two knots, and so, by the second part, of each of their connected
sums.

Route: the source obtains the theorem from the existence of inverses (its Proposition 12.5.4),
which it proves with the shifting endomorphisms of `P_∞` (Lemma 12.5.3) and the double cosets of
the short-circuit closure (Section 12.4), and it leaves the compatibility with the connected sum
as an exercise. Departure: neither the shifting endomorphisms nor the double cosets are used
here; the proof goes through the closures of braids. Two knots are related by
`Braid.ClosureGammaRel` when they are closures of braids `b` and `p * b` on the same number of
strands, with `p` in the term `γ_n` of the lower central series of the pure braid group. This
relation is an equivalence relation (`Braid.ClosureGammaRel.equivalence`: reflexive by
Alexander's theorem `Vassiliev.exists_isClosure_knot`, transitive by Markov's theorem
`Braid.markovEquiv_of_equivalent_closures` and the confluence of conjugations and
stabilisations, `Braid.GrowthStep.diamond`); it is a congruence for the connected sum
(`Braid.ClosureGammaRel.isConnectedSum`), because the closure of two blocks joined by a crossing
is a connected sum of the closures of the blocks
(`Braid.isConnectedSum_of_isClosure_blockCrossing`); every knot has an inverse up to it
(`Braid.ClosureGammaRel.exists_inverse`, in the place of Proposition 12.5.4, by a descending
induction along the lower central series with the product `Braid.telescope`); so its classes form
an abelian group under the connected sum (`Braid.ClosureGammaRel.exists_commGroup`). The relation
is the γ_n-equivalence (`Braid.gammaEquivalent_eq_closureGammaRel`). Knots related by it are
γ_n-equivalent (`Braid.ClosureGammaRel.gammaEquivalent`), because the closures of braids are
short-circuit closures, through homomorphisms of pure braid groups
(`Braid.exists_cycle_hom_isShortCircuitClosure`). Conversely
(`Braid.GammaEquivalent.closureGammaRel`) the class of a knot is an additive invariant, hence a
Vassiliev invariant of order less than `n` (`Braid.ClosureGammaRel.isVassilievOfOrderLE`:
Stanford's relators for closed braids, `Braid.closureSum_relator`), and such an invariant takes
one value on γ_n-equivalent knots (`Braid.GammaEquivalent.eq_of_isVassilievOfOrderLE'`: the
closing arcs of a knot in short-circuit position do not matter,
`Braid.IsShortCircuitClosure.InPosition.isotopic`, and braids which differ by an element of the
term `γ_n` give knots with the same value, `Braid.BoxFamily.eq_of_mem_lowerCentralSeries`). -/
theorem gammaEquivalent_classes_commGroup_proved (n : ℕ) (hn : 0 < n) :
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
                  Quot.mk (GammaEquivalent n) K := by
  rw [gammaEquivalent_eq_closureGammaRel hn]
  exact ⟨ClosureGammaRel.equivalence n,
    fun K₁ K₂ K K₁' K₂' K' h₁ h₂ h h' => ClosureGammaRel.isConnectedSum n h₁ h₂ h h',
    ClosureGammaRel.exists_commGroup n⟩

end Braid
