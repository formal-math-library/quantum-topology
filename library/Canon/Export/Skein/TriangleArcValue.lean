/-
The values of the quantum trace of a triangle on its stated corner arcs.
-/
import Canon.QuantumTrace.Trace

/-!
# Values on the arcs around the corners of a triangle

A stated arc that cuts off a corner of an ideal triangle is sent by the quantum trace of Bonahon
and Wong to zero or to one Weyl ordered monomial in the edges of the two sides that it joins.

## Main definitions

* `Export.triangleArcValue w side f k ε₁ ε₂`: this value.
-/

noncomputable section

namespace Export

/-- The **standard value of a stated corner arc** of the face `f`, one that runs from the side
`k + 1`, where its state is `ε₁`, to the side `k`, where its state is `ε₂`: it is `0` for the
states `(-, +)`, and for the three other pairs it is the Weyl ordered monomial
`[Z (k + 1) ^ ε₁ Z k ^ ε₂] = w ^ (-ε₁ ε₂) Z (k + 1) ^ ε₁ Z k ^ ε₂` of the edges of the two sides,
the signs being read as the exponents `1` and `-1`.

See more: bonahon-wong-quantum-traces p.14
Convention: the sides 0, 1, 2 of a face follow each other counterclockwise, so the first side of the source's corner is `k + 1` and the second `k`; `side` may be any labelling of sides by edges, the source's being that of a triangle with three edges. -/
def triangleArcValue {F : Type*} {E : Type*} [Fintype F] {R : Type*} [CommRing R] (w : Rˣ)
    (side : F → Fin 3 → E) (f : F) (k : Fin 3) (ε₁ ε₂ : ℤˣ) : Skein.ChekhovFock R w side :=
  Skein.IsQuantumTrace.cornerValue w side f k ε₁ ε₂

end Export
