import Canon.Braid.BlackboardClosure
import Canon.CGP.SphereLinkInvariant
import Canon.ColoredJones.FramedNormalized
import Canon.Knot.SelfLinking
import Canon.QuantumGroup.UnrolledSimple
import Canon.RibbonDiagram.BraidClosure

/-!
# The invariant of links coloured by the Kashaev module and the coloured Jones polynomial

Statement of the relation between the invariant `N_r` of Costantino, Geer and Patureau-Mirand
on the links in the 3-sphere whose components are coloured by the module `V_0` of the unrolled
quantum group of `sl(2)` at `q = exp (π i / r)`, the module of Kashaev, and the coloured Jones
polynomial for the irreducible representation of dimension `r`, evaluated at `q`.
-/

namespace CGP

open CategoryTheory QuantumGroup UnrolledSl2 LaurentPolynomial

/-- Let `r ≥ 2` be an integer not divisible by `4` and `q = exp (π i / r)`.  Let `L` be an
oriented link with `n + 1 ≥ 1` components, each with the framing `0`, all coloured by the module
`V_0` of the unrolled quantum group of `sl(2)`, and let `ω` be the cohomology class of the
complement of `L` with values in `ℂ / 2ℤ` that sends every meridian to the degree of `V_0`.
Then

`N_r(S³, L, ω) = (-1) ^ ((r - 1) (n + 1)) J_r(L; q)`,

where `J_r(L; q)` is the coloured Jones invariant of the framed link `L` for the `r`-dimensional
representation of quantum `sl(2)`, divided by its value on the unknot with the framing `0`: a
Laurent polynomial in `q ^ (1 / 2)`, evaluated at `q ^ (1 / 2) = exp (π i / (2 r))`.

The link is a framed oriented link `K` in `ℝ³` with `n + 1` components; each component, taken
with its field as a framed knot, has self-linking number `0`, which is the framing `0`.  The
first part says that `K` is the closure, with the blackboard framing, of the braid of some word
on `m + 1` strands; the second that the equality holds for every such word `w`, from which both
sides are computed.

The invariant `N_r(S³, L, ω)` is `CGP.IsSphereLinkValue`, taken on the diagram of the closure
of `w` with all strands coloured `V_0`: the triple is presented by the empty surgery link, and
the value is computed with the modified dimension `d(0) = (-1) ^ (r - 1)`.

The coloured Jones invariant `J_r(L; q)` is `ColoredJones.framedNormalized r (m + 1) w`, the
quantum trace of the closed braid with the framing of its diagram, without correction by linking
numbers, divided among Laurent polynomials by that of the unknot, with its variable `T` replaced
by `T⁻¹` (`LaurentPolynomial.invert`); the variable so obtained is `q ^ (1 / 2)`.  Indeed a
positive crossing acts in the quantum trace with the diagonal coefficient `T ^ (-μ ν)` on weight
vectors of weights `μ`, `ν`, and a strand is closed with `T ^ (-2 μ)`: after the substitution
these are `q ^ (μ ν / 2)`, the Cartan factor `q ^ (H ⊗ H / 2)`, and `q ^ μ`, the action of `K`.

The second part thus makes two claims.  The division is exact: the invariant of the unknot, the
closure of the empty word on one strand, times the quotient is the invariant of `w`; it precedes
the evaluation, `[r]` being zero at `q = exp (π i / r)`.  And `x` is the value of `N_r` on the
closure if and only if it is `(-1) ^ ((r - 1) (n + 1))` times the value of the quotient at
`q ^ (1 / 2) = exp (π i / (2 r))`.

Convention: the link is framed in ℝ³, its being a closed blackboard-framed braid part of the claim; N_r is `CGP.IsSphereLinkValue`, ω omitted (L and colour determine it); `T` of `framedNormalized` is v^(1/2) for v = q⁻¹ (positive crossing v^(-H⊗H/2), closing v^(-H) = K), so after `invert` it is q^(1/2).

Catalogue: qt-thm-newst-098
First proved or stated (we believe): Murakami, Murakami (2001), The colored Jones polynomials and the simplicial volume of a knot; Geer, Patureau-Mirand, Turaev (2009), Modified quantum dimensions and re-normalized link invariants (renormalised invariants); Costantino, Geer, Patureau-Mirand (2014), Quantum invariants of 3-manifolds via link surgery presentations and non-semi-simple categories (CGP invariants). -/
theorem renormalized_eq_coloredJones (r : ℕ) [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {n : ℕ}
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (hK : ∀ i : Fin (n + 1), ∃ k : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t : ℝ, k.toFun 0 t = K.toFun i t ∧ k.framing 0 t = K.framing i t) ∧
        k.IsSelfLinkingNumber 0) :
    (∃ (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)),
        Braid.IsBlackboardClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) K) ∧
      ∀ (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)),
        Braid.IsBlackboardClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) K →
        ColoredJones.framed r 1 [] * ColoredJones.framedNormalized r (m + 1) w =
            ColoredJones.framed r (m + 1) w ∧
        ∀ x : ℂ,
          IsSphereLinkValue r (RibbonDiagramB.braidClosure (typicalModule r 0) w) x ↔
            x = (-1) ^ ((r - 1) * (n + 1)) *
              eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * r)))
                  (Complex.exp_ne_zero _))
                (invert (ColoredJones.framedNormalized r (m + 1) w)) := sorry

end CGP
