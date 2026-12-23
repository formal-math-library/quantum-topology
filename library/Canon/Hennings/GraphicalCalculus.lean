/-
The graphical calculus of Hennings, Kauffman and Radford on a sliced link diagram.
-/
import Canon.Hennings.Sliced

/-!
# The graphical calculus of Hennings, Kauffman and Radford

Let `H` be a 3-modular Hopf algebra of finite dimension over a field `k`, with R-matrix
`R = ∑ j, s j ⊗ t j`, antipode `S`, distinguished element `κ` and a left integral `σ`.
Lyubashenko computes the scalar `τ(L, σ)` of a framed link `L` from a diagram of `L` with a base
point on every component by three graphical rules.  Every crossing puts the two legs of `R` on
its two strands: the second leg on the strand that passes over, the first leg on the strand that
passes under, with the antipode applied to it when that strand rises to the right.  Every
component receives the power of `κ` that accounts for the curls needed to turn it into a round
circle.  All these elements are pushed along the component to its base point, the antipode or its
inverse being applied at every maximum and minimum, and are multiplied there; `σ` is applied to
the product, and the results are multiplied over the components and summed over the terms of the
R-matrices.

The diagram is a sliced word, and a base point is a lower end of one of its rows, from which the
component is followed downwards, so that the elements gathered at the base point stand below
it.  The rules only use that `H` is a unimodular ribbon Hopf algebra whose balancing element is
`κ`, which a 3-modular Hopf algebra is, and the scalar is defined for these.

## Main definitions

* `Hennings.graphicalValue.letter`: the element that a passage through a crossing leaves at the
  base point.
* `Hennings.graphicalValue.sum σ κ s t w gs`: the sum of the products of the values of a linear
  form at the words of the components, for any elements and any linear form.
* `Hennings.graphicalValue σ κ s t w gs`: the scalar `τ(L, σ)` of the graphical calculus for the
  sliced link diagram `w` with the base points `gs`.
-/

open TensorProduct

namespace Hennings

section Sum

variable {k : Type*} {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {ι : Type*}

variable (k) in
/-- The letter that a passage `p = (c, o, h)` of a walk on the sliced word `w` leaves at the
base point of the walk: the passage is through the crossing number `c`, over it if `o`, after
`h` half-turns.  With the index `j = f c` of the crossing, the strand that passes over carries
the leg `t j`, and the strand that passes under carries the leg `s j` at a `crossPos` and
`S (s j)` at a `crossNeg`, where it joins the lower left end to the upper right one; the letter
is `S ^ (-h)` of the leg, the leg pushed back to the base point.  The crossings of `w` are
numbered in reading order; a passage whose number is not that of a crossing has the
letter `1`. -/
def graphicalValue.letter (κ : Hˣ) (s t : ι → H) (w : List (List Diagram.Elementary))
    (f : Fin ((Diagram.Sliced.dartEnds w).length / 4) → ι) (p : ℕ × Bool × ℤ) : H :=
  if h : p.1 < (Diagram.Sliced.dartEnds w).length / 4 then
    antipodePow k κ (-p.2.2)
      (if p.2.1 then t (f ⟨p.1, h⟩)
      else if Diagram.Sliced.isNegEnd w ((Diagram.Sliced.dartEnds w).getD (4 * p.1) (0, false, 0))
        then HopfAlgebra.antipode k (s (f ⟨p.1, h⟩))
      else s (f ⟨p.1, h⟩))
  else 1

/-- The sum that the graphical calculus reads off the sliced word `w`, for any elements `κ`,
`s j`, `t j` of `H` and any linear form `σ`, one walk starting at each of the entrances `gs`.

Every crossing gets an index `j`.  From an entrance `g`, a lower end of a row, the strand is
followed downwards, so that the walk starts at the same point seen from the row below.  The word
of the walk is the product of the letters of its passages through the crossings
(`Hennings.graphicalValue.letter`, `Diagram.Sliced.passages`), later ones to the left, with
`κ ^ (W - 1)` to the left of all of them, where the rotation number `W` of the walk is its
number of minima minus its number of maxima run through from left to right.  The sum runs over
all indices, of the products over the walks of the values of `σ` at the words. -/
def graphicalValue.sum (σ : H →ₗ[k] k) (κ : Hˣ) [Fintype ι] (s t : ι → H)
    (w : List (List Diagram.Elementary)) (gs : List (ℕ × Bool × ℕ)) : k :=
  ∑ f : Fin ((Diagram.Sliced.dartEnds w).length / 4) → ι,
    (gs.map fun g =>
      σ (↑(κ ^ (Diagram.Sliced.whitneyDegree w (Diagram.Sliced.cross g) - 1)) *
        ((Diagram.Sliced.passages w (Diagram.Sliced.cross g)).reverse.map
          (graphicalValue.letter k κ s t w f)).prod)).prod

end Sum

variable {k : Type*} {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {ι : Type*}

open Classical in
/-- The scalar `τ(L, σ)` that the graphical calculus of Hennings, Kauffman and Radford gives for
a framed link `L`, in Lyubashenko's form.  Here `H` is a unimodular ribbon Hopf algebra with
R-matrix `R = ∑ j, s j ⊗ t j`, antipode `S` and Drinfeld element `u`, the distinguished element
`κ = u v⁻¹` is the balancing element of a ribbon element `v`, and `σ` is a left integral on `H`;
a 3-modular Hopf algebra of finite dimension over a field is of this kind, with `v = u κ⁻¹`.
The link is drawn by the sliced link diagram `w`, and `gs` lists a base point on each component:
a lower end of a row of `w`, from which the component is followed downwards once around.

* Crossings.  Every crossing gets an index `j` and puts a bead on each of its two strands: `t j`
  on the strand that passes over, and on the strand that passes under `s j`, or `S (s j)` when
  that strand joins the lower left end of the crossing to the upper right one (a `crossNeg`).
* Framing.  A component of rotation number `W` gets the letter `κ ^ (W - 1)`: the power of `κ`
  carried by the curls that turn it into a round circle with the base point at its top and the
  beads to the left of it.
* Sliding.  Every bead is pushed back along the component to its base point; a bead that the
  walk reaches after `h` half-turns, counted counterclockwise, arrives as `S ^ (-h)` of it.

Below its base point the component then carries its beads `x₁, …, xₙ` in the order in which the
walk meets them, and contributes `σ (κ ^ (W - 1) xₙ ⋯ x₁)`; the contributions of the components
are multiplied, and the products are summed over all indices of the crossings.

See more: lyubashenko-invariants-mcg p.59
See more: lyubashenko-invariants-mcg p.60
See more: lyubashenko-invariants-mcg p.59
See more: lyubashenko-invariants-mcg p.60
Convention: the value is `0` unless `H` is unimodular, `κ = u v⁻¹` for a ribbon element `v` of `R = ∑ s j ⊗ t j`, `σ` is a left integral and `gs` has one base point, a lower end of a row of the sliced diagram `w`, on each component; a bead pushed counterclockwise through a cap or a cup becomes its antipode. -/
noncomputable def graphicalValue (σ : H →ₗ[k] k) (κ : Hˣ) [Fintype ι] (s t : ι → H)
    (w : List (List Diagram.Elementary)) (gs : List (ℕ × Bool × ℕ)) : k :=
  if (∃ v : H, Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
        (κ : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v) ∧
      Hopf.IsUnimodular k H ∧ Hopf.IsLeftIntegralOn k σ ∧ closureBracket.IsBasePoints w gs then
    graphicalValue.sum σ κ s t w gs
  else 0

end Hennings
