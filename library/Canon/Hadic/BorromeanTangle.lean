/-
The Borromean bottom tangle and its universal invariant.
-/
import Canon.Hadic.BottomTangleInvariant

/-!
# The Borromean bottom tangle

The Borromean bottom tangle `B` is a bottom tangle with three components whose closure is the
Borromean rings; its components have framing `0` and any two of them have linking number `0`.
It is one fixed tangle, Habiro's, and is entered here as a sliced diagram with six crossings.
Its universal invariant `b = J_B` for a topological ribbon Hopf algebra over a power series
ring, such as a quantized enveloping algebra `U_h`, is an element of the completed tensor power
of order three.

## Main definitions

* `Hadic.borromeanTangle k S R g`: the Borromean bottom tangle with its universal invariant,
  the pair of the sliced diagram `Diagram.Sliced.BottomWord.borromean` and of its universal
  invariant.
-/

open PowerSeries

namespace Diagram

namespace Sliced

namespace BottomWord

open Elementary

/-- The sliced diagram of the Borromean bottom tangle, with six crossings, listed from the top
row down.  Each component is an arc with both end points on the bottom line, directed from its
right end point to its left one.  The first component runs up across the second and the third
one, turns back, runs down across the second one, turns, runs up across the third one and turns
back down to its left end point.  The second component runs up across the third one, turns back
and runs down across the first, the third and again the first one.  The third component runs up,
turns back, runs down across the first and the second one, turns, runs up across the first one,
turns again and runs down across the second one.  Along each component the strand passes over at
its first and third crossing and under at its second and fourth one. -/
def borromean : List (List Elementary) :=
  [[max, max],
    [id, id, id, max, id],
    [id, id, id, id, max, id, id],
    [id, crossPos, crossPos, id, max, id, id],
    [id, id, min, id, id, id, id, id, id],
    [id, crossPos, crossPos, id, id, id],
    [id, id, min, id, id, id, id],
    [id, crossPos, crossPos, id]]

end BottomWord

end Sliced

end Diagram

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The Borromean bottom tangle `B` together with its universal invariant `b = J_B`, for a
topological ribbon Hopf algebra `A` over `k⟦X⟧`, `h = X`, with antipode `S`, universal R-matrix
`R` in `A ⊗̂ A` and balanced element `g`, such as a quantized enveloping algebra `U_h`.  The
first component is `B`, Habiro's bottom tangle with three components whose closure is the
Borromean rings, as a sliced diagram with six crossings; each component has framing `0` and any
two components have linking number `0`.  The second component is `b`, the universal invariant of
this diagram, an element of the completed tensor power `A^{⊗̂ 3}`.  For `R = ∑ α ⊗ β` it is the
sum, over six summands `α₁ ⊗ β₁`, …, `α₆ ⊗ β₆` of `R`, of
`S(α₅) β₂ S(α₆) S(β₁) ⊗ α₁ β₄ α₂ S(β₃) ⊗ α₃ g⁻¹ S(β₆) g α₄ β₅`, which for a ribbon Hopf algebra
is `∑ S²(α₅) β₂ α₆ S(β₁) ⊗ α₁ β₄ α₂ S(β₃) ⊗ α₃ S⁻²(β₆) α₄ S(β₅)`.

See more: habiro-le-unified-simple-lie p.27
Convention: the figure's tangle is entered as a word in the elementary pieces, top row first: the diagram that gives Habiro's formula `J_B = ∑ S²(α₅)β₂α₆S(β₁) ⊗ α₁β₄α₂S(β₃) ⊗ α₃S⁻²(β₆)α₄S(β₅)`; `S`, `R`, `g` are plain data, and `R⁻¹`, `g⁻¹` are taken with `Ring.inverse`. -/
noncomputable def borromeanTangle (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) :
    List (List Diagram.Elementary) × completedPower k A 3 :=
  (Diagram.Sliced.BottomWord.borromean,
    bottomTangleInvariant k S R g Diagram.Sliced.BottomWord.borromean 3)

end Hadic
