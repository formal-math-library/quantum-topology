import Canon.Cluster.LogCanonical
import Canon.RingTheory.ClusterAlgebra.Geometric
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Poisson brackets compatible with a cluster algebra

The theorems of Gekhtman, Shapiro and Vainshtein on the Poisson brackets that are log-canonical
in every extended cluster of a cluster algebra of geometric type with an exchange matrix of full
rank.  The field of the cluster algebra is the field of rational functions in the variables
`X 0, …, X (m - 1)`, which form the initial extended cluster, and the columns of the exchange
matrix are labelled by the set `ex` of the exchangeable labels among `Fin m`.
-/

open MvPolynomial

namespace Cluster

/-- **Existence of compatible Poisson brackets.** Let `B` be an `m × n` integer matrix of rank
`n ≥ 1` with skew-symmetrizable principal part. The field `ℚ(X 0, …, X (m - 1))` carries a
nonzero Poisson bracket that is log-canonical in every extended cluster of the cluster algebra
of `B`.

Catalogue: qt-thm-w-existence-of-nonzero-poisson-brackets-that-are-l
First proved or stated (we believe): Gekhtman, Shapiro, Vainshtein (2003), Cluster algebras and Poisson geometry. -/
theorem exists_ne_zero_isClusterCompatible {m : ℕ} {ex : Finset (Fin m)} (hex : ex.Nonempty)
    (B : Matrix (Fin m) ex ℤ) (hB : (principalPart B).IsSkewSymmetrizable)
    (hrank : (B.map (fun b : ℤ => (b : ℚ))).rank = ex.card) :
    ∃ P : PoissonAlgebra ℚ (FractionRing (MvPolynomial (Fin m) ℚ)),
      P.bracket ≠ 0 ∧
        P.IsClusterCompatible
          (fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ))
            (X i)) B := sorry

/-- **The characterisation of compatible Poisson brackets.** Let `B` be an `m × n` integer
matrix of rank `n ≥ 1` with skew-symmetrizable principal part, and let `P` be a Poisson bracket
on `ℂ(X 0, …, X (m - 1))` that is log-canonical in the initial extended cluster with coefficient
matrix `Ω`. Then `P` is compatible with the cluster algebra of `B` if and only if `Bᵀ * Ω` is
`[D | 0]` for a diagonal complex matrix `D`.

Catalogue: qt-thm-w-gekhtmanshapirovainshtein-characterisation-of-co
First proved or stated (we believe): Gekhtman, Shapiro, Vainshtein (2003), Cluster algebras and Poisson geometry. -/
theorem isClusterCompatible_iff_exists_diagonal {m : ℕ} {ex : Finset (Fin m)}
    (hex : ex.Nonempty) (B : Matrix (Fin m) ex ℤ) (hB : (principalPart B).IsSkewSymmetrizable)
    (hrank : (B.map (fun b : ℤ => (b : ℂ))).rank = ex.card)
    (P : PoissonAlgebra ℂ (FractionRing (MvPolynomial (Fin m) ℂ))) (Ω : Matrix (Fin m) (Fin m) ℂ)
    (hΩ : P.IsLogCanonicalWith
      (fun i => algebraMap (MvPolynomial (Fin m) ℂ) (FractionRing (MvPolynomial (Fin m) ℂ))
        (X i)) Ω) :
    P.IsClusterCompatible
        (fun i => algebraMap (MvPolynomial (Fin m) ℂ) (FractionRing (MvPolynomial (Fin m) ℂ))
          (X i)) B ↔
      ∃ D : ex → ℂ, ∀ (j : ex) (i : Fin m),
        ((B.map (fun b : ℤ => (b : ℂ))).transpose * Ω) j i = if i = (j : Fin m) then D j else 0 :=
  sorry

end Cluster
