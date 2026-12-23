import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.SkewPolynomial.Basic
import Mathlib.Data.ENat.Lattice

noncomputable section

open Multiplicative

universe u v

namespace RestrictedLieAlgebra

variable {L : Type v} [Zero L]

/-- The *height* of an element `z` with respect to the `p`-th power operation (restriction)
`ξ : L → L` of a restricted Lie algebra: the least `s` with `ξ^s(z) = 0`, and `∞` if
`ξ^m(z) ≠ 0` for every `m`. So `ht(z) = s` when `ξ^s(z) = 0` but `ξ^(s-1)(z) ≠ 0`, and `ht(0) = 0`.

Original citation: May, Ponto, More Concise Algebraic Topology, §23.4.
See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 4, proof of
Theorem 4.6.
Catalogue: ht-def-height-of-an-element-of-a-restricted-lie-algebra. -/
def height (ξ : L → L) (z : L) : ℕ∞ :=
  ⨅ (s : ℕ) (_ : ξ^[s] z = 0), (s : ℕ∞)

end RestrictedLieAlgebra

/-- The *Frobenius-twisted polynomial ring* `P[t]` over a commutative ring `R` of (exponential)
characteristic `p`: polynomials `∑ rᵢ tⁱ` with coefficients on the left, multiplied according to the
twisted commutation relation `t · r = r ^ p · t`. Over `𝔽_p` it is the ordinary polynomial ring.

Original citation: May, Ponto, More Concise Algebraic Topology, §23.4.
See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 4, proof of
Theorem 4.6.
Catalogue: ht-con-twisted-polynomial-algebra-p-t-over-a-perfect-ring-of-charac. -/
def FrobeniusTwistedPolynomial (R : Type u) [CommRing R] (p : ℕ) [ExpChar R p] : Type u :=
  SkewPolynomial R

namespace FrobeniusTwistedPolynomial

variable (R : Type u) [CommRing R] (p : ℕ) [ExpChar R p]

/-- The twisting endomorphism of `P[t]`: the Frobenius `r ↦ r ^ p`, so that `t · r = twist r · t`.

Original citation: May, Ponto, More Concise Algebraic Topology, §23.4.
See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 4, proof of
Theorem 4.6.
Catalogue: ht-con-twisted-polynomial-algebra-p-t-over-a-perfect-ring-of-charac. -/
def twist : R →+* R :=
  frobenius R p

/-- The action of `Multiplicative ℕ` on `R` by powers of the twist, `ofAdd n • r = twist^n r`,
which fixes the multiplication of `SkewPolynomial R` underlying `P[t]`.

Original citation: May, Ponto, More Concise Algebraic Topology, §23.4.
See more: May, Hopf algebra notes, Ch. 4, proof of Theorem 4.6; Lorensen–Öinert, The rank condition
and strong rank conditions for Ore extensions, arXiv:2505.21030.
Catalogue: ht-con-twisted-polynomial-algebra-p-t-over-a-perfect-ring-of-charac. -/
abbrev frobeniusAction : MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom R (powersHom (R →+* R) (twist R p))

/-- The ring structure of `P[t]`: the skew polynomial ring for the Frobenius twist.

Original citation: May, Ponto, More Concise Algebraic Topology, §23.4.
See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 4, proof of
Theorem 4.6.
Catalogue: ht-con-twisted-polynomial-algebra-p-t-over-a-perfect-ring-of-charac. -/
instance instRing : Ring (FrobeniusTwistedPolynomial R p) :=
  letI := frobeniusAction R p
  inferInstanceAs (Ring (SkewPolynomial R))

/-- The constant twisted polynomials, as a ring map `R → P[t]`.

Original citation: May, Ponto, More Concise Algebraic Topology, §23.4.
See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 4, proof of
Theorem 4.6.
Catalogue: ht-con-twisted-polynomial-algebra-p-t-over-a-perfect-ring-of-charac. -/
def C : R →+* FrobeniusTwistedPolynomial R p :=
  letI := frobeniusAction R p
  SkewPolynomial.CRingHom

/-- The indeterminate `t` of `P[t]`.

Original citation: May, Ponto, More Concise Algebraic Topology, §23.4.
See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 4, proof of
Theorem 4.6.
Catalogue: ht-con-twisted-polynomial-algebra-p-t-over-a-perfect-ring-of-charac. -/
def t : FrobeniusTwistedPolynomial R p :=
  SkewPolynomial.X

variable {R p} {L : Type v} [AddCommGroup L] [Module R L]

/-- The ring map `P[t] → End(L)`, `r tⁿ ↦ r • ξⁿ`, attached to an additive `p`-semilinear
operation `ξ` on an `R`-module `L` (`ξ (r • x) = r ^ p • ξ x`), e.g. the restriction of an abelian
restricted Lie algebra.

Original citation: May, Ponto, More Concise Algebraic Topology, §23.4.
See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 4, proof of
Theorem 4.6.
Catalogue: ht-con-twisted-polynomial-algebra-p-t-over-a-perfect-ring-of-charac. -/
def toAddMonoidEnd (ξ : L →+ L) (hξ : ∀ (r : R) (x : L), ξ (r • x) = twist R p r • ξ x) :
    FrobeniusTwistedPolynomial R p →+* AddMonoid.End L :=
  letI := frobeniusAction R p
  have key : ∀ (n : ℕ) (r : R) (x : L), (⇑ξ)^[n] (r • x) = (⇑(twist R p))^[n] r • (⇑ξ)^[n] x := by
    intro n
    induction n with
    | zero => intro r x; rfl
    | succ n ih => intro r x; simp only [Function.iterate_succ_apply', ih, hξ]
  { toFun := SkewMonoidAlgebra.liftNC (Module.toAddMonoidEnd R L : R →+ AddMonoid.End L)
      (powersHom (AddMonoid.End L) ξ)
    map_one' := SkewMonoidAlgebra.liftNC_one (Module.toAddMonoidEnd R L)
      (powersHom (AddMonoid.End L) ξ)
    map_mul' := fun a b => SkewMonoidAlgebra.liftNC_mul (Module.toAddMonoidEnd R L)
      (powersHom (AddMonoid.End L) ξ) a b fun {x y} _ => by
        ext v
        exact (key (toAdd y) (b.coeff x) v).symm
    map_zero' := map_zero _
    map_add' := map_add _ }

/-- An abelian restricted Lie algebra, i.e. an `R`-module `L` with an additive restriction `ξ`
satisfying `ξ (r • x) = r ^ p • ξ x`, as a module over `P[t]` with `t • x = ξ x`.

Original citation: May, Ponto, More Concise Algebraic Topology, §23.4.
See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 4, proof of
Theorem 4.6.
Catalogue: ht-con-twisted-polynomial-algebra-p-t-over-a-perfect-ring-of-charac. -/
@[instance_reducible]
def moduleOfRestriction (ξ : L →+ L) (hξ : ∀ (r : R) (x : L), ξ (r • x) = twist R p r • ξ x) :
    Module (FrobeniusTwistedPolynomial R p) L :=
  Module.compHom L (toAddMonoidEnd ξ hξ)

end FrobeniusTwistedPolynomial
