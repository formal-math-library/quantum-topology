import Canon.FurtherTheorems.ExchangePatterns

/-!
# The Laurent phenomenon for exchange patterns

* `FurtherTheorems.ExchangePatterns.isLaurentPolynomial_cluster`: in the cluster algebra of any
  exchange pattern, every cluster variable is a Laurent polynomial in every cluster.
-/

open ClusterAlgebra

universe u v

namespace FurtherTheorems.ExchangePatterns

/-- **The Laurent phenomenon for exchange patterns.** Let `P` be an abelian group without torsion
and `M` an exchange pattern with coefficients in `P` on the regular tree with edges labelled by
the finite set `I`. Every cluster variable `x_i(t')` is a Laurent polynomial, with coefficients in
the group ring `ℤP`, in the cluster `x(t)` of any vertex `t`.

Catalogue: qt-thm-w-part-fomin-zelevinsky-laurent-finite-type-1 -/
theorem isLaurentPolynomial_cluster {P : Type u} [CommGroup P] [IsMulTorsionFree P] {I : Type v}
    [Finite I] [DecidableEq I] (M : ExchangePattern P I) (t t' : RegularTree I) (i : I) :
    IsLaurentPolynomial M t (M.cluster t' i) := sorry

end FurtherTheorems.ExchangePatterns
