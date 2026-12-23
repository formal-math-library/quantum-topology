import Canon.LawrenceKrammer.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Braid groups are linear

The theorem of Bigelow and Krammer: the Lawrence–Krammer representation of the braid group on
`n` strands, by invertible matrices of size `n (n - 1) / 2`, is faithful. It is stated for the
matrix form `LawrenceKrammer.rep` of the representation, over the ring of Laurent polynomials
in two variables with integer coefficients, over the field of real rational functions in two
variables, and over the real numbers at algebraically independent parameters.
-/

namespace LawrenceKrammer

/-- **Braid groups are linear** (Bigelow, Krammer). Let `n ≥ 1` and `N = n (n - 1) / 2`.

* There are a field `K` and an injective homomorphism `f` from the braid group `B_n` to
  `GL (Fin N) K`; in particular `B_n` is isomorphic to a subgroup of `GL (Fin N) K`; and `f` can
  be chosen to be a Lawrence–Krammer representation over `K`, written in matrices of size `N`
  through a bijection `e` between the pairs `(j, k)`, `j < k < n`, and `Fin N`.
* Over the ring `ℤ[q^{±1}, t^{±1}]` of Laurent polynomials, here the group ring of `ℤ × ℤ` over
  `ℤ` with `q` and `t` the monomials of exponents `(1, 0)` and `(0, 1)`, the Lawrence–Krammer
  representation is faithful.
* It is faithful over the field `ℝ(q, t)` of rational functions, here the fraction field of the
  polynomial ring in two variables over `ℝ`, with `q` and `t` the two variables.
* There are real numbers `q` and `t` that are algebraically independent over the rationals, and
  the representation is faithful over `ℝ` for every such pair of parameters, so that `K` may be
  taken to be `ℝ`.

Catalogue: qt-thm-braid-groups-are-linear
First proved or stated (we believe): Bigelow (2001), Braid groups are linear; Krammer (2002), Braid groups are linear [later, different proof]. -/
theorem braidGroup_linear (n : ℕ) (hn : 1 ≤ n) :
    (∃ (K : Type) (_ : Field K) (f : Braid.BraidGroup n →* GL (Fin (n * (n - 1) / 2)) K),
        Function.Injective f ∧
        (∃ H : Subgroup (GL (Fin (n * (n - 1) / 2)) K), Nonempty (Braid.BraidGroup n ≃* H)) ∧
        ∃ (q t : Kˣ) (e : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin (n * (n - 1) / 2)),
          ∀ b : Braid.BraidGroup n,
            (f b : Matrix (Fin (n * (n - 1) / 2)) (Fin (n * (n - 1) / 2)) K) =
              Matrix.reindex e e (rep q t n b : Matrix _ _ K)) ∧
    (∃ q t : (AddMonoidAlgebra ℤ (ℤ × ℤ))ˣ,
        (q : AddMonoidAlgebra ℤ (ℤ × ℤ)) = AddMonoidAlgebra.single (1, 0) 1 ∧
        (t : AddMonoidAlgebra ℤ (ℤ × ℤ)) = AddMonoidAlgebra.single (0, 1) 1 ∧
        Function.Injective (rep q t n)) ∧
    (∃ q t : (FractionRing (MvPolynomial (Fin 2) ℝ))ˣ,
        (q : FractionRing (MvPolynomial (Fin 2) ℝ)) =
          algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
            (MvPolynomial.X 0) ∧
        (t : FractionRing (MvPolynomial (Fin 2) ℝ)) =
          algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
            (MvPolynomial.X 1) ∧
        Function.Injective (rep q t n)) ∧
    (∃ q t : ℝˣ, AlgebraicIndependent ℚ ![(q : ℝ), (t : ℝ)]) ∧
    ∀ q t : ℝˣ, AlgebraicIndependent ℚ ![(q : ℝ), (t : ℝ)] → Function.Injective (rep q t n) :=
  sorry

end LawrenceKrammer
