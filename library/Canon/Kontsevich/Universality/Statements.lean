/-
Universality of the final Kontsevich integral among the Vassiliev invariants of knots.
-/
import Canon.Kontsevich.Normalized
import Canon.Vassiliev.Symbol
import Canon.ChordDiagram.WeightFunctional
import Canon.ChordDiagram.DiagramClass

/-!
# Universality of the Kontsevich integral

Two statements on the final Kontsevich integral `I(K) = Z(K) / Z(H) ^ (c / 2)` of Morse knots in
`ℝ³ = ℂ × ℝ`, where `H` is the hump and `c` the number of critical points of `K`:

* `I` is a knot invariant; an unframed weight system of order `n`, applied to its term of degree
  `n`, gives a Vassiliev invariant of order at most `n`; and these invariants span the finite
  type invariants;
* the term of degree `n` of `I` is itself a Vassiliev invariant of order at most `n`, with values
  in the space of unframed chord diagrams of order `n`, and its symbol sends every chord diagram
  to its own class; hence an unframed weight system `w` of order `n`, composed with it, gives
  an invariant of order at most `n` with symbol `w`, of order exactly `n` if `w` is not zero.

The integral is given by its formula for Morse knots only. Each statement therefore speaks of
the function on all knots that is invariant under isotopy and is given by the formula on the
Morse knots; every knot is isotopic to a Morse knot, so there is at most one such function.
-/

open scoped Manifold

namespace Kontsevich

open ChordDiagram Knot

/-- **Universality of the Kontsevich integral.** Let `I(K) = Z(K) / Z(H) ^ (c / 2)` be the final
Kontsevich integral of a Morse knot `K` in `ℝ³` with `c` critical points, `H` being the hump. It
is a knot invariant: there is a function `J` on all knots, with values in the completed space of
unframed chord diagrams on a circle over the complex numbers, that takes the value `I(K)` at
every Morse knot `K` and the same value at isotopic knots. Moreover:

(1) for every `n` and every complex unframed weight system `w` of order `n`, the numerical knot
invariant `K ↦ w(J(K))`, obtained by applying `w`, extended linearly, to the term of degree `n`
of `J(K)`, is a Vassiliev invariant of order at most `n`;

(2) these invariants, for all `n` and all unframed weight systems `w` of order `n`, span the
space of the complex finite type invariants of knots: a complex function on knots is a Vassiliev
invariant of some order exactly when it is a linear combination of them.

Catalogue: qt-thm-kontsevich-s-theorem-universality-of-the-kontsevich-integral
First proved or stated (we believe): Kontsevich (1993), Vassiliev's knot invariants. -/
theorem finalIntegral_universal :
    ∃ J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Completed ℂ 1,
      (∀ K, K.IsMorse → J K = finalIntegral K) ∧
      (∀ K K', K.IsotopicB K' → J K = J K') ∧
      (∀ (n : ℕ) (w : unframedWeightSystem ℂ n),
        Link.IsVassilievOfOrderLE n fun K => weightFunctional ℂ n w (J K n)) ∧
      ∀ u : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ,
        (∃ d, Link.IsVassilievOfOrderLE d u) ↔
          u ∈ Submodule.span ℂ {v | ∃ (n : ℕ) (w : unframedWeightSystem ℂ n),
            v = fun K => weightFunctional ℂ n w (J K n)} :=
  sorry

/-- **The term of degree `n` of the Kontsevich integral and its symbol.** Let `I` be the final
Kontsevich integral of Morse knots in `ℝ³` and `n` a natural number. There is a function `v` on
all knots, with values in the space of unframed chord diagrams of order `n` over the complex
numbers, such that:

(1) `v K` is the term of degree `n` of `I(K)` for every Morse knot `K`, and `v` is a Vassiliev
invariant of order at most `n`;

(2) the symbol of `v` is the identity: for every chord diagram `D` with `n` chords, the extension
of `v` by the Vassiliev skein relation takes, on every singular knot with chord diagram `D`, the
value the class of `D`;

(3) for every complex unframed weight system `w` of order `n`, the invariant `K ↦ w(v K)` is a
Vassiliev invariant of order at most `n` whose symbol is `w`; and if `w` is not zero, then it is
of order exactly `n`: it is not zero, and it is not of order at most `m` for any `m < n`.

Catalogue: qt-thm-newst-085
First proved or stated (we believe): Kontsevich (1993), Vassiliev's knot invariants. -/
theorem exists_finalIntegral_degree_isSymbol (n : ℕ) :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
        ReducedSpace.degree ℂ 1 n,
      (∀ K, K.IsMorse → v K = finalIntegral K n) ∧
      Link.IsVassilievOfOrderLE n v ∧
      Vassiliev.IsSymbol n v (unframedClass ℂ n) ∧
      ∀ w : unframedWeightSystem ℂ n,
        Link.IsVassilievOfOrderLE n (fun K => weightFunctional ℂ n w (v K)) ∧
        Vassiliev.IsSymbol n (fun K => weightFunctional ℂ n w (v K)) w.1 ∧
        (w ≠ 0 → (fun K => weightFunctional ℂ n w (v K)) ≠ 0 ∧
          ∀ m, m < n → ¬ Link.IsVassilievOfOrderLE m fun K => weightFunctional ℂ n w (v K)) :=
  sorry

end Kontsevich
