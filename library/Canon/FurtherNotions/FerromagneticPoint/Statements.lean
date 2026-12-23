import Canon.ToricCode.RandomBond.FerromagneticPoint

/-!
# The threshold of the toric code and the magnetisation: statement
-/

namespace ComparisonTheorems.RandomBond

/-- On the Nishimori line the critical point of the random-bond Ising model that is read from the
mean squared magnetisation is the one that is read from the domain walls around the torus; hence it
is the optimal threshold of the toric code with perfect syndromes.  More precisely, for `p` in
`(0, 1 / 2)`: if the domain walls order the model at `p`, its mean squared magnetisation does not
tend to zero there; and if the magnetisation does not tend to zero at `p`, the domain walls order
the model at every `q` in `(0, p)`.

Catalogue: qt-thm-w-std-bridge-1-22-optimal-threshold-eq-nishimori-critical-point -/
theorem ferromagneticCriticalPoint_eq_nishimoriCriticalPoint :
    ferromagneticCriticalPoint = ToricCode.nishimoriCriticalPoint ∧
      ToricCode.optimalThreshold = ferromagneticCriticalPoint ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2), ToricCode.IsNishimoriOrdered p →
        IsFerromagneticallyOrdered (ToricCode.nishimoriCoupling p) p) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
        IsFerromagneticallyOrdered (ToricCode.nishimoriCoupling p) p →
          ∀ q ∈ Set.Ioo (0 : ℝ) p, ToricCode.IsNishimoriOrdered q :=
  sorry

end ComparisonTheorems.RandomBond
