import Canon.FockGoncharov.CanonicalX

/-!
# The multiplicative canonical pairing of Fock and Goncharov for `SL₂` and `PSL₂`

On an open surface the integral laminations of each of the two kinds give rational functions
on the moduli space of the other kind: an `A`-lamination gives a function on the space of framed
`PSL₂`-local systems, an `X`-lamination a function on the space of twisted decorated
`SL₂`-local systems. The two maps together are the multiplicative canonical pairing.

## Main definition

* `FockGoncharov.canonicalPairing Γ`: the pair `(I_A, I_X)` for the surface of the ribbon
  graph `Γ`.
-/

namespace FockGoncharov

variable {E : Type*}

/-- The multiplicative canonical pairing `I = (I_A, I_X)` of Fock and Goncharov on the open
surface that retracts onto the trivalent ribbon graph `Γ`. The first map sends an integral
`A`-lamination to a rational function on the moduli space of framed `PSL₂`-local systems, the
second an integral `X`-lamination to a rational function on the moduli space of twisted
decorated `SL₂`-local systems. Both are multiplicative on unions of curves that are pairwise
not isotopic. Under `I_A` a closed curve of weight `k` that surrounds no hole gives the trace of
the `k`-th power of the monodromy, and a loop of weight `k` around a hole the `k`-th power of
the eigenvalue on the framing line. Under `I_X` a closed curve gives the trace of the power of
the monodromy of the twisted system, an arc of weight `k` between holes oriented as the
boundary of the surface the `k`-th power of its `λ`-length, and the other orientations are
reached by the involutions of the holes. The signs are those for which the functions are
Laurent polynomials with positive coefficients.

See more: fock-goncharov-moduli-local-systems p.180
See more: fock-goncharov-moduli-local-systems p.181; fock-goncharov-moduli-local-systems p.181
Convention: the surface is given by a trivalent ribbon graph Γ onto which it retracts, its holes being the punctures; a function on either moduli space is written as a rational function over ℤ in the coordinates of the chart of Γ; the two maps are canonicalA and canonicalX. -/
noncomputable def canonicalPairing [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) :
    (ATropicalPoint Γ → FractionRing (MvPolynomial E ℤ)) ×
      (XTropicalPoint Γ → FractionRing (MvPolynomial E ℤ)) :=
  (canonicalA Γ, canonicalX Γ)

end FockGoncharov
