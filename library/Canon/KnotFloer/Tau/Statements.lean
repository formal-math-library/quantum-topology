/-
The concordance invariant τ of Ozsváth and Szabó: statements.
-/
import Canon.Knot.Concordance
import Canon.Knot.ConcordanceGroup
import Canon.Knot.FourBallGenus
import Canon.Knot.SphereConnectedSum
import Canon.Knot.SphereMirror
import Canon.Knot.Torus
import Canon.KnotFloer.Tau

/-!
# The concordance invariant τ

The invariant `τ` of an oriented knot of the three-sphere is the relation `KnotFloer.IsTau`
between knots and integers.  Each statement says that a single integer is related to the knot,
which is the existence of `τ` and its independence of the Heegaard diagram and of the analytic
choices, and then makes its claim for this integer.

The inverse `-K` of a knot in the concordance group is `K.sphereMirror.reverse`, the mirror image
with the opposite orientation.

## Main statements

* `KnotFloer.existsUnique_isTau_and_eq_of_concordant`
* `KnotFloer.isTau_additive_and_exists_addMonoidHom`
* `KnotFloer.abs_tau_le_fourBallGenus`
* `KnotFloer.isTau_torusKnot`
-/

namespace KnotFloer

open scoped Manifold
open Metric

universe u

/-- **Concordance invariance of `τ`.**  Every oriented knot in the three-sphere has exactly one
integer `τ`, whatever doubly pointed diagram it is read from, and two smoothly concordant knots
have the same `τ`.

Catalogue: qt-thm-w-concordance-invariance-of-the-ozsvathszabo-invar
First proved or stated (we believe): Ozsváth, Szabó (2003), Knot Floer homology and the four-ball genus; Rasmussen (2003), Floer homology and knot complements (independent definition of the invariant). -/
theorem existsUnique_isTau_and_eq_of_concordant :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∃! m : ℤ, IsTau K m) ∧
      ∀ (K₀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m₀ m₁ : ℤ),
        Knot.Concordant K₀ K₁ → IsTau K₀ m₀ → IsTau K₁ m₁ → m₀ = m₁ :=
  sorry

/-- **Additivity of `τ`.**  Every oriented knot in the three-sphere has exactly one `τ`, and
(i) any two knots have a connected
sum and `τ(K₁ # K₂) = τ(K₁) + τ(K₂)` for every connected sum; (ii) `τ(-K) = -τ(K)`, where `-K` is the
mirror image of `K` with the opposite orientation; (iii) the concordance group exists, the class
of `-K` is the inverse of the class of `K`, and there is a homomorphism from the group to the
integers whose value on the class of every knot is its `τ`.

Catalogue: qt-thm-w-tau-is-additive-and-induces-a-homomorphism-on-th
First proved or stated (we believe): Ozsváth, Szabó (2003), Knot Floer homology and the four-ball genus; Rasmussen (2003), Floer homology and knot complements [independently, additivity and change of sign]. -/
theorem isTau_additive_and_exists_addMonoidHom :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∃! m : ℤ, IsTau K m) ∧
      (∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        ∃ K, Knot.IsSphereConnectedSum K₁ K₂ K) ∧
      (∀ (K₁ K₂ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m₁ m₂ : ℤ),
        Knot.IsSphereConnectedSum K₁ K₂ K → IsTau K₁ m₁ → IsTau K₂ m₂ → IsTau K (m₁ + m₂)) ∧
      (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ),
        IsTau K m → IsTau K.sphereMirror.reverse (-m)) ∧
      (∃ (G : Type) (_ : AddCommGroup G)
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c) ∧
      ∀ (G : Type u) [AddCommGroup G]
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c →
          (∀ K, c K.sphereMirror.reverse = -c K) ∧
            ∃ f : G →+ ℤ, ∀ K, IsTau K (f (c K)) :=
  sorry

/-- **The four-ball genus bound.**  An oriented knot `K` in the three-sphere has exactly one `τ`,
and its absolute value is at most the smooth four-ball genus of `K`.

Catalogue: qt-thm-w-four-ball-genus-bound-for-the-ozsvathszabo-tau-i
First proved or stated (we believe): Ozsváth, Szabó (2003), Knot Floer homology and the four-ball genus; Rasmussen (2003), Floer homology and knot complements [the invariant itself, independently]. -/
theorem abs_tau_le_fourBallGenus
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃! m : ℤ, IsTau K m) ∧ ∀ m : ℤ, IsTau K m → |m| ≤ (Knot.fourBallGenus K : ℤ) :=
  sorry

/-- **`τ` of positive torus knots.**  For coprime positive integers `p` and `q` the positive,
right-handed torus knot `T(p, q)` has exactly one `τ`, and twice this integer is
`(p - 1) (q - 1)`.

Catalogue: qt-thm-w-ozsvathszabo-tau-of-positive-torus-knots

Convention: the value `(p - 1)(q - 1)/2` is stated as `2 τ = (p - 1)(q - 1)`; the right-handed knot is `Knot.torusKnot p q` with positive parameters.
First proved or stated (we believe): Ozsváth, Szabó (2003), Knot Floer homology and the four-ball genus. -/
theorem isTau_torusKnot (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (h : Int.gcd p q = 1) :
    (∃! m : ℤ, IsTau (Knot.torusKnot p q h) m) ∧
      ∀ m : ℤ, IsTau (Knot.torusKnot p q h) m → 2 * m = (p - 1) * (q - 1) :=
  sorry

end KnotFloer
