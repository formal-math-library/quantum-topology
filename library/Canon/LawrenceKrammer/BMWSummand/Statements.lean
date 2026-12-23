import Canon.BMW.Algebra
import Canon.LawrenceKrammer.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Lawrence–Krammer representation is a summand of the Birman–Murakami–Wenzl algebra

Zinno's theorem: over the field `ℚ(κ, t)`, the Lawrence–Krammer representation of the braid
group on `n ≥ 2` strands with `q = -κ⁻²` is irreducible, and it is isomorphic to a direct summand
of the Birman–Murakami–Wenzl algebra with parameters `l = -κ³ / t` and `m = κ + κ⁻¹`, on which
the braid group acts by left multiplication through `σ i ↦ κ⁻¹ g i`.
-/

namespace LawrenceKrammer

/-- **Zinno's theorem.** Let `n ≥ 2`, and let `F = ℚ(κ, t)` be the field of fractions of the
polynomial ring in two variables over `ℚ`. The two variables `κ` and `t`, and `m = κ + κ⁻¹`, are
units of `F`, and there are

* a representation `ρL` of the braid group `B_n` over `F`, the Lawrence–Krammer representation
  with parameters `q = -κ⁻²` and `t`, in which a braid `b` acts on the vectors with coordinates
  indexed by the pairs `(j, k)`, `j < k < n`, by its matrix `rep q t n b`, and
* a representation `ρC` of `B_n` on the Birman–Murakami–Wenzl algebra `C_n` over `F` with
  parameters `l = -κ³ / t` and `m`, in which each Artin generator `σ i` acts by left
  multiplication by `κ⁻¹ g i`,

such that `ρL` is irreducible and `C_n` is the direct sum of two subrepresentations `W` and
`W'` of `ρC` with `ρL` isomorphic to `W` as a representation of `B_n` over `F`. The units and
both representations are determined by the conditions stated, as the `σ i` generate `B_n`.

Catalogue: qt-thm-equivalence-of-the-lawrence-krammer-representation-and-a-sum
First proved or stated (we believe): Zinno (2001), On Krammer's representation of the braid group; Jones (c. 2000) [independent proof]. -/
theorem isIrreducible_and_summand_bmw (n : ℕ) (hn : 2 ≤ n) :
    ∃ κ t m : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ,
      (κ : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 0) ∧
      (t : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 1) ∧
      (m : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        (κ : FractionRing (MvPolynomial (Fin 2) ℚ)) +
          (κ⁻¹ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) ∧
      ∃ (ρL : Representation (FractionRing (MvPolynomial (Fin 2) ℚ)) (Braid.BraidGroup n)
          ({p : Fin n × Fin n // p.1 < p.2} → FractionRing (MvPolynomial (Fin 2) ℚ)))
        (ρC : Representation (FractionRing (MvPolynomial (Fin 2) ℚ)) (Braid.BraidGroup n)
          (BMWAlgebraB (FractionRing (MvPolynomial (Fin 2) ℚ)) (-(κ ^ 3 / t)) m n)),
        (∀ b v, ρL b v =
          (rep (-(κ ^ 2)⁻¹) t n b : Matrix _ _ (FractionRing (MvPolynomial (Fin 2) ℚ))).mulVec
            v) ∧
        (∀ i x, ρC (Braid.BraidGroup.σ i) x =
          ((κ⁻¹ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
              FractionRing (MvPolynomial (Fin 2) ℚ)) •
            ((BMWAlgebraB.g (-(κ ^ 3 / t)) m i : BMWAlgebraB _ (-(κ ^ 3 / t)) m n) * x)) ∧
        ρL.IsIrreducible ∧
        ∃ W W' : Subrepresentation ρC,
          IsCompl W W' ∧ Nonempty (ρL.Equiv W.toRepresentation) :=
  sorry

end LawrenceKrammer
