/-
The Hennings evaluation of a sliced link diagram.
-/
import Canon.Diagram.BottomTangle
import Canon.Hennings.Bead
import Canon.Hopf.Integral
import Canon.Hopf.Ribbon

/-!
# The Hennings algorithm on sliced diagrams

Let `H` be a finite-dimensional unimodular ribbon Hopf algebra over a field, with universal
R-matrix `R = ∑ j, s j ⊗ t j`, antipode `S`, Drinfeld element `u`, ribbon element `v` and a left
integral `σ`; the group-like element `G = u v⁻¹` has `S² x = G x G⁻¹`.  The Hennings algorithm
evaluates a diagram of a link with a base point and a direction on every component by the
graphical rules of Hennings, Kauffman and Radford: every crossing puts the two legs of `R` or of
`R⁻¹` on its two strands, the beads of a component are pushed to its base point, the antipode
being applied whenever a bead passes an extremum, and are multiplied there together with a power
of `G` fixed by the Whitney degree of the component; an integral is applied to the product on
every component, and the results are multiplied and summed over the terms of the R-matrices.

Here the rules are taken in the form in which Lyubashenko obtains them from the modules of `H`:
a crossing of two strands directed upwards is the braiding of the modules, the action of `R`
followed by the flip, or its inverse, and the integral is a left integral `σ`, applied to the
beads read where the component runs downwards.  In the conventions of Kauffman and Radford, kept
in `Hennings.bracket` of `Canon.Hennings.Bead`, this is the evaluation of the diagram with all
crossings switched, for the right integral `σ ∘ S`.

The link diagram is a sliced word.  A direction and a base point of a component are given by an
entrance: a lower end of a row, at which the component enters that row upwards.

## Main definitions

* `Hennings.closureBracket.IsBasePoints w gs`: the entrances `gs` are lower ends of rows of the
  sliced link diagram `w`, one on each component.
* `Hennings.closureBracket.bead`, `Hennings.closureBracket.sum lam G s t w gs`: the bead of a
  passage through a crossing, and the sum of the products of the beads read off the word `w` along
  the walks from the entrances `gs`, for any elements and any linear form over a commutative ring.
* `Hennings.closureBracket.sliced lam G s t w gs`: the scalar of the sliced link diagram `w`, whose
  components are followed from the base points `gs`; it is `Hennings.closureBracket.sum` when `H` is
  a finite-dimensional unimodular ribbon Hopf algebra over a field with these data and `lam` is a
  left integral, and `0` otherwise.
* `Hennings.closureBracket lam G s t T m`: the scalar `τ(L, σ)` of the link whose diagram, cut
  open at one point of each component, is the bottom tangle drawn by `T`.
-/

open TensorProduct

namespace Hennings

/-- The entrances `gs` are base points of the sliced link diagram `w`, one on each component:
`w` is a sliced diagram without end points; the members of `gs` are distinct lower ends of rows
of `w`, so that the component of each leaves it upwards; no member is passed, upwards or
downwards, by the walk once around the component of another member; and these walks run through
all components of `w`, which is said by counting: every end of a piece of `w` is a common end
of two pieces, and the walks from the members of `gs` enter as many pieces as there are such
common ends. -/
def closureBracket.IsBasePoints (w : List (List Diagram.Elementary))
    (gs : List (ℕ × Bool × ℕ)) : Prop :=
  Diagram.IsSliced w 0 0 ∧ gs.Nodup ∧
    (∀ g ∈ gs, g.2.1 = false ∧ g.2.2 < Diagram.simpleEnds (Diagram.Sliced.layer w g.1) false) ∧
    (∀ g ∈ gs, ∀ g' ∈ gs, g ≠ g' →
      g' ∉ Diagram.Sliced.orbit w g ∧ Diagram.Sliced.cross g' ∉ Diagram.Sliced.orbit w g) ∧
    2 * (gs.map fun g => (Diagram.Sliced.orbit w g).length).sum = Diagram.Sliced.numEnds w

/-- Whether entrances are base points of a word can be decided by following the strands. -/
instance closureBracket.IsBasePoints.instDecidable (w : List (List Diagram.Elementary))
    (gs : List (ℕ × Bool × ℕ)) : Decidable (closureBracket.IsBasePoints w gs) := by
  unfold closureBracket.IsBasePoints
  infer_instance

section Beads

variable {k : Type*} {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {ι : Type*}

variable (k) in
/-- The bead of a passage `p = (c, o, h)` of a walk on the sliced word `w`: through the crossing
number `c`, over it if `o`, after `h` half-turns.  With the index `j = f c` of the crossing, the
overpassing strand carries the leg `s j` at a `crossPos` and `S (s j)` at a `crossNeg`, the
underpassing strand carries the leg `t j`, and the bead is `S ^ (h + 1)` of the leg: the beads
are pushed to a point behind the entrance of the walk, where it runs downwards.  The crossings
of `w` are numbered in reading order; a passage whose number is not that of a crossing has the
bead `1`. -/
def closureBracket.bead (G : Hˣ) (s t : ι → H) (w : List (List Diagram.Elementary))
    (f : Fin ((Diagram.Sliced.dartEnds w).length / 4) → ι) (p : ℕ × Bool × ℤ) : H :=
  if h : p.1 < (Diagram.Sliced.dartEnds w).length / 4 then
    antipodePow k G (p.2.2 + 1)
      (if p.2.1 then
        if Diagram.Sliced.isNegEnd w ((Diagram.Sliced.dartEnds w).getD (4 * p.1) (0, false, 0))
        then HopfAlgebra.antipode k (s (f ⟨p.1, h⟩)) else s (f ⟨p.1, h⟩)
      else t (f ⟨p.1, h⟩))
  else 1

/-- The sum of the products of the beads that the Hennings algorithm reads off the sliced word
`w`, for any elements `G`, `s j`, `t j` of `H` and any linear form `lam`, one walk starting at
each of the entrances `gs`.

Every crossing gets an index `j`.  The word of a walk is the product of the beads of its
passages through the crossings (`Hennings.closureBracket.bead`, `Diagram.Sliced.passages`), earlier
ones to the left, times `G ^ (W - 1)`, where the Whitney degree `W` of the walk is its number of
minima minus its number of maxima run through from left to right.  The sum runs over all indices, of
the products over the walks of the values of `lam` at the words.

When `G` is a pivotal element, the word is the antipode of the word of Kauffman and Radford
(`Hennings.bracket`) for the diagram with all crossings switched, where the overpassing strand
carries `t j` and the underpassing one `s j` or `S (s j)`, the beads are `S ^ h` of the legs,
later ones to the left, and the power is `G ^ (1 - W)`. -/
def closureBracket.sum (lam : H →ₗ[k] k) (G : Hˣ) [Fintype ι] (s t : ι → H)
    (w : List (List Diagram.Elementary)) (gs : List (ℕ × Bool × ℕ)) : k :=
  ∑ f : Fin ((Diagram.Sliced.dartEnds w).length / 4) → ι,
    (gs.map fun g =>
      lam (((Diagram.Sliced.passages w g).map (closureBracket.bead k G s t w f)).prod *
        ↑(G ^ (Diagram.Sliced.whitneyDegree w g - 1)))).prod

end Beads

section Scalar

variable {k : Type*} {H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type*}

open Classical in
/-- The scalar of the Hennings algorithm on the sliced link diagram `w`, whose `i`-th component
is followed once around from its base point `gs[i]`, a lower end of a row of `w`, upwards: the
sum `Hennings.closureBracket.sum` of the products of the beads when `H` is a finite-dimensional
unimodular ribbon Hopf algebra over the field `k` with universal R-matrix `R = ∑ j, s j ⊗ t j`,
`G = u v⁻¹` is the balancing element of a ribbon element `v`, `lam` is a left integral on `H`,
`(id ⊗ lam) (Δ x) = lam x • 1` for every `x`, and `gs` is one base point on each component of
`w`; and `0` otherwise. -/
noncomputable def closureBracket.sliced (lam : H →ₗ[k] k) (G : Hˣ) [Fintype ι] (s t : ι → H)
    (w : List (List Diagram.Elementary)) (gs : List (ℕ × Bool × ℕ)) : k :=
  if Module.Finite k H ∧
      (∃ v : H, Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
        (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v) ∧
      Hopf.IsUnimodular k H ∧
      (∀ x : H, TensorProduct.rid k H (lam.lTensor H (Coalgebra.comul x)) = lam x • (1 : H)) ∧
      closureBracket.IsBasePoints w gs then
    closureBracket.sum lam G s t w gs
  else 0

/-- The scalar `τ(L, σ)` of a link `L` with `m` components, by the rules of Hennings, Kauffman
and Radford as Lyubashenko reads them off the modules of `H`: a finite-dimensional unimodular
ribbon Hopf algebra over the field `k` with universal R-matrix `R = ∑ j, s j ⊗ t j`, the balancing
element `G = u v⁻¹` of a ribbon element `v`, and a left integral `lam`.  The diagram of `L` is cut
open at a chosen point of each component: the sliced word `T` draws a bottom tangle, and the link
diagram is `T` closed by a row of `m` minima.  The `i`-th component is followed from its chosen
point, the end `2 i + 1` of `T`, upwards.  The word `T` shows the diagram of the source from
behind, turned over about a vertical line: the strand that passes under in the source passes
over here, and a crossing keeps its sign.

Every crossing gets an index `j`; its overpassing strand gets the bead `s j` at a `crossPos` and
`S (s j)` at a `crossNeg`, its underpassing strand `t j`; a bead met after `h` half-turns
becomes `S ^ (h + 1)` of it; the beads of a component are multiplied, earlier ones to the left,
with `G ^ (W - 1)` on the right, `W` being the number of minima minus the number of maxima that
the component runs through from left to right; `lam` is applied to each product, and the
results are multiplied and summed over all indices.

See more: lyubashenko-invariants-mcg p.59
See more: lyubashenko-invariants-mcg p.60
Convention: the value is `0` unless `H` is finite-dimensional, unimodular, ribbon with `G = u v⁻¹`, `lam` a left integral, the ends `2 i + 1` one on each component; `T` is the source's diagram turned over about a vertical line: over and under are exchanged, the first leg of `R` is now on the overpassing strand. The ribbon element `v` is one for `R = ∑ s j ⊗ t j`; turning over keeps the signs of the crossings, and a `crossPos`, read upwards, is the action of `R` followed by the flip. -/
noncomputable def closureBracket (lam : H →ₗ[k] k) (G : Hˣ) [Fintype ι] (s t : ι → H)
    (T : List (List Diagram.Elementary)) (m : ℕ) : k :=
  closureBracket.sliced lam G s t (Diagram.Sliced.closure T m)
    ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1))

end Scalar

end Hennings
