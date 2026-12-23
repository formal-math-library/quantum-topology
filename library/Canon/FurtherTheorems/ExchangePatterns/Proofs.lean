/-
The Laurent phenomenon for exchange patterns, proved.
-/
import Canon.Lemmas.FurtherTheorems.ExchangePattern.Laurent
import Canon.FurtherTheorems.ExchangePatterns.Statements

/-!
# The Laurent phenomenon for exchange patterns: proof

* `FurtherTheorems.ExchangePatterns.isLaurentPolynomial_cluster_proved`.
-/

open ClusterAlgebra

universe u v

namespace FurtherTheorems.ExchangePatterns

/-- **The Laurent phenomenon for exchange patterns.**

Route: the induction of Fomin and Zelevinsky on the length of the path
(`Cluster.LaurentPhenomenon.Path.mem_range`); their Lemma 3.3 on three mutations is
`Cluster.LaurentPhenomenon.Seed.exists_coprime_of_three_steps`. Departures: the pattern is not
replaced by one with indeterminates for all coefficients; instead it is compared with a pattern
whose coefficients are normalised by a choice and which has a frozen variable for every label
(`FurtherTheorems.ExchangePatterns.isLaurentPolynomial_cluster_foldl`), and coprimality is seen from a
grading (`AddMonoidAlgebra.dvd_of_dvd_mul_of_homog_of_topUnit`), without unique factorisation. -/
theorem isLaurentPolynomial_cluster_proved {P : Type u} [CommGroup P] [IsMulTorsionFree P]
    {I : Type v} [Finite I] [DecidableEq I] (M : ExchangePattern P I) (t t' : RegularTree I)
    (i : I) : IsLaurentPolynomial M t (M.cluster t' i) := by
  cases nonempty_fintype I
  obtain ⟨w, rfl⟩ := exists_foldl_step t t'
  exact isLaurentPolynomial_cluster_foldl M t w i

end FurtherTheorems.ExchangePatterns
