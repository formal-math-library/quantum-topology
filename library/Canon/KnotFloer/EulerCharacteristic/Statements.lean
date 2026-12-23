/-
The Euler characteristic of knot Floer homology and the Alexander–Conway polynomial: statement.
-/
import Canon.Algebra.GradedEulerChar
import Canon.Diagram.Presents
import Canon.LinkPoly.SymmetrizedAlexander
import Canon.FurtherNotions.KnotFloer.LinkHatHomology
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Euler characteristic of knot Floer homology

The graded Euler characteristic of the hat knot Floer homology of an oriented link `L` with `n ≥ 1`
components in the three-sphere is `(T^(-1/2) - T^(1/2))^(n - 1)` times the Alexander–Conway
polynomial `Δ_L(T) = ∇_L(T^(1/2) - T^(-1/2))`, where `∇_L` is the Conway polynomial.

The knot Floer homology is that of Ozsváth and Szabó, counted by holomorphic disks
(`FurtherNotions.KnotFloer.IsLinkHatHomology`); for more than one component it is the knot Floer
homology of the knot that `L` becomes in the connected sum of `n - 1` copies of `S² × S¹`.  The
Alexander–Conway polynomial is read off a diagram of the link (`LinkPoly.symmetrizedAlexander`).

## Main statements

* `KnotFloer.gradedEulerChar_hatHomology`: the groups `HFK-hat_d(L, i)` are finitely generated,
  only finitely many of them are non-zero, and their graded Euler characteristic is
  `(T^(-1/2) - T^(1/2))^(n - 1) * Δ_L(T)`.
-/

open scoped Manifold

open LaurentPolynomial FurtherNotions.KnotFloer

namespace KnotFloer

/-- Let `L` be an oriented link in the three-sphere with `n = m + 1` components, and let the
coefficients be a Noetherian domain `R`, such as the integers or a field.  The link has a hat knot
Floer homology and an oriented diagram.  Let the modules `H d i` be its hat knot Floer homology
`HFK-hat_d(L, i; R)`, with Maslov grading `d` in `m / 2 + ℤ` and Alexander grading `i`.  Each of
them is finitely generated, and only finitely many are not zero.

The graded Euler characteristic `χ(T) = ∑ (-1) ^ (d + m / 2) * rank HFK-hat_d(L, i) * T ^ i`, a
Laurent polynomial in `T`, is `(T^(-1/2) - T^(1/2)) ^ m * Δ_L(T)`, where
`Δ_L(T) = ∇(T^(1/2) - T^(-1/2))` is the Alexander–Conway polynomial of `L`, read off any oriented
diagram `(D, o)` of `L`, and `∇` is the Conway polynomial.  The identity is written in the variable
`t = T^(1/2)`: the left side is `χ` with all exponents doubled, the right side is `(t⁻¹ - t) ^ m`
times `Δ_L`, which in this variable is `∇(t - t⁻¹)`.  The sum for `χ` runs over the integers
`e = d + m / 2` and `i`.  For a knot, `χ` is moreover unchanged by `T ↦ T⁻¹` and takes the value `1`
at `T = 1`.

Catalogue: qt-thm-newst-084

Convention: `Δ_L` is `LinkPoly.symmetrizedAlexander` of a diagram of `L`, in t = T^(1/2); such diagrams exist, and the claim is made for all of them.
First proved or stated (we believe): Ozsváth, Szabó (2002), Holomorphic disks and knot invariants; independently for knots, Rasmussen (2003), Floer homology and knot complements. -/
theorem gradedEulerChar_hatHomology (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {m : ℕ} (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) :
    (∃ H, IsLinkHatHomology R L H) ∧
      (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L) ∧
      ∀ H, IsLinkHatHomology R L H →
        (∀ (d : ℚ) (i : ℤ), Module.Finite R (H d i)) ∧
          {p : ℚ × ℤ | Nontrivial (H p.1 p.2)}.Finite ∧
          ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L →
            AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i)
                (Module.gradedEulerChar R fun e i : ℤ => H ((e : ℚ) - (m : ℚ) / 2) i) =
              (T (-1) - T 1 : ℤ[T;T⁻¹]) ^ m * LinkPoly.symmetrizedAlexander D o ∧
            (m = 0 →
              LaurentPolynomial.invert
                  (Module.gradedEulerChar R fun e i : ℤ => H ((e : ℚ) - (m : ℚ) / 2) i) =
                Module.gradedEulerChar R (fun e i : ℤ => H ((e : ℚ) - (m : ℚ) / 2) i) ∧
              LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
                (Module.gradedEulerChar R fun e i : ℤ => H ((e : ℚ) - (m : ℚ) / 2) i) = 1) :=
  sorry

end KnotFloer
