import Canon.Cluster.LogCanonical
import Canon.Cluster.NonnegativeLaurent
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Positivity for skew-symmetric cluster algebras

The theorem of Lee and Schiffler that, in a cluster algebra of geometric type with skew-symmetric
exchange matrix, the Laurent expansion of every cluster variable in every seed has non-negative
integer coefficients.
-/

open MvPolynomial

namespace Cluster

/-- **Lee–Schiffler positivity.** Let `B` be an integer matrix with rows labelled by `1, …, m` and
columns labelled by a set `ex` of these labels, whose principal part is skew-symmetric. Take the
cluster algebra of geometric type in `ℚ(X 0, …, X (m - 1))` whose initial seed is the family of
the variables with the matrix `B`. For every two reachable seeds `S` and `T` and every
exchangeable label `j`, the cluster variable `T.1 j` is a Laurent polynomial in the extended
cluster `S.1` with non-negative integer coefficients.

Catalogue: qt-thm-w-leeschiffler-positivity-for-skew-symmetric-clust
First proved or stated (we believe): Lee, Schiffler (2015), Positivity for cluster algebras. -/
theorem clusterVariable_eq_sum_monomial_nat {m : ℕ} {ex : Finset (Fin m)} (hex : ex.Nonempty)
    (B : Matrix (Fin m) ex ℤ) (hB : (principalPart B).transpose = -principalPart B)
    (S T : (Fin m → FractionRing (MvPolynomial (Fin m) ℚ)) × Matrix (Fin m) ex ℤ)
    (hS : SkewSymmetrizableSeed.LabelledReachable
      (fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) (X i),
        B) S)
    (hT : SkewSymmetrizableSeed.LabelledReachable
      (fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) (X i),
        B) T)
    (j : ex) :
    T.1 j ∈ nonnegativeLaurent S.1 := sorry

end Cluster
