/-
Rasmussen's invariant and the τ-invariant of twisted Whitehead doubles: statements.
-/
import Canon.Knot.RasmussenInvariant
import Canon.Knot.Concordance
import Canon.Knot.Torus
import Canon.Knot.WhiteheadDouble
import Canon.KnotFloer.GridTau
import Canon.KnotFloer.Tau
import Canon.Manifold.Orientation.Sphere

/-!
# The invariants `s` and `τ` of twisted Whitehead doubles

The statements below are the theorem of Hedden and Ording: the 2-twisted positive Whitehead double
of the right-handed trefoil has `τ = 0` and `s = 2`, so that `s` and `2τ` are different.

The invariant `τ` of a knot is `KnotFloer.IsTau`, read from the knot filtration of the Heegaard
Floer complex of the three-sphere; its combinatorial form is `KnotFloer.IsGridTau`, read from grid
diagrams.

* `Knot.isHatTau_whiteheadDouble_trefoil`: `τ(D₊(T, 2)) = 0`, in both forms;
* `Knot.rasmussenInvariant_whiteheadDouble_trefoil`: `s(D₊(T, 2)) = 2`;
* `Knot.exists_whiteheadDouble_rasmussenInvariant_ne_two_mul_tau`: `s` and `2τ` differ.
-/

open scoped Manifold

namespace Knot

/-- **Hedden and Ording: `τ` vanishes on the 2-twisted positive Whitehead double of the trefoil.**
The Ozsváth–Szabó invariant `τ` is read from the knot filtration of the Heegaard Floer complex of
the three-sphere.  It is normalised so that on a positive torus knot `T(p, q)` it is the genus
`(p - 1) (q - 1) / 2`; on the right-handed trefoil `T = T(2, 3)` it is `1`.

The trefoil `T` has a 2-twisted positively clasped Whitehead double.  If the knot `D`, or `D` with
the opposite orientation, is such a double, then `τ(D) = 0`: the integer `0`, and no other, is the
invariant of `D`, and every grid diagram of `D` gives the same value.

Catalogue: qt-thm-w-heddenording-vanishes-on-the-2-twisted-positive
Convention: the sphere has the orientation in which `Knot.torusKnot 2 3` is right-handed; the twist is the linking number of the framing longitude with the companion; τ is that of `KnotFloer.IsTau`, with the combinatorial one of `KnotFloer.IsGridTau` beside it.
First proved or stated (we believe): Hedden, Ording (2005), The Ozsváth-Szabó and Rasmussen concordance invariants are not equal [τ of the double]; Ozsváth, Szabó (2003), On knot Floer homology and lens space surgeries [τ of torus knots]. -/
theorem isHatTau_whiteheadDouble_trefoil (h : Int.gcd 2 3 = 1) :
    (∀ (p q : ℤ) (hpq : Int.gcd p q = 1), 0 < p → 0 < q →
      ∀ n : ℤ, KnotFloer.IsTau (torusKnot p q hpq) n ↔ 2 * n = (p - 1) * (q - 1)) ∧
    (∃ D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D) ∧
    ∀ D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D ∨
        IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D.reverse →
      (∀ n : ℤ, KnotFloer.IsTau D n ↔ n = 0) ∧ KnotFloer.IsGridTau D 0 :=
  sorry

/-- **Rasmussen's invariant of the 2-twisted positive Whitehead double of the trefoil is `2`.**
The right-handed trefoil `T(2, 3)` has a 2-twisted positively clasped Whitehead double, and
every such double `D` has `s(D) = 2`.

Catalogue: qt-thm-w-rasmussen-invariant-of-the-2-twisted-positive-wh
Convention: the sphere has the orientation in which `Knot.torusKnot 2 3` is right-handed; the twist is the linking number of the image of the longitude with the companion.
First proved or stated (we believe): Hedden, Ording (2005), The Ozsváth-Szabó and Rasmussen concordance invariants are not equal. -/
theorem rasmussenInvariant_whiteheadDouble_trefoil (h : Int.gcd 2 3 = 1) :
    (∃ D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D) ∧
    ∀ D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D →
      rasmussenInvariant D = 2 :=
  sorry

/-- **Rasmussen's `s` differs from `2τ`.**  The Ozsváth–Szabó invariant is an integer-valued
function `τ` on knots.  Both `τ` and `s` are invariants of concordance, `s` is even, and `s = 2τ`
on every torus knot.  Nevertheless there are a knot `J`, an integer `t`, a
clasp sign and a `t`-twisted Whitehead double `K` of `J` with that clasp such that
`s(K) ≠ 2τ(K)`; in particular `τ` and `s/2` are different functions.

Catalogue: qt-thm-w-rasmussen-s-s-differs-from-twice-ozsvathszabo-s
Convention: knots are smooth knots of the unit sphere of ℝ⁴ with its standard orientation; τ is the combinatorial one of `KnotFloer.IsGridTau`, so there is only one such function.
First proved or stated (we believe): Hedden, Ording (2005), The Ozsváth-Szabó and Rasmussen concordance invariants are not equal. -/
theorem exists_whiteheadDouble_rasmussenInvariant_ne_two_mul_tau :
    ∃ τ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℤ,
      (∀ K, KnotFloer.IsGridTau K (τ K)) ∧
      (∀ K K', Concordant K K' → τ K = τ K' ∧ rasmussenInvariant K = rasmussenInvariant K') ∧
      (∀ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        Even (rasmussenInvariant K)) ∧
      (∀ (p q : ℤ) (h : Int.gcd p q = 1),
        rasmussenInvariant (torusKnot p q h) = 2 * τ (torusKnot p q h)) ∧
      ∃ (J K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℤ) (b : Bool),
        IsWhiteheadDouble (Manifold.sphereOrientation 3) J t b K ∧
          rasmussenInvariant K ≠ 2 * τ K :=
  sorry

end Knot
