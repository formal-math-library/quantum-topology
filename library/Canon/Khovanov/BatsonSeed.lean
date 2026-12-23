/-
The deformation of Batson and Seed of the Khovanov complex of a link diagram.
-/
import Canon.Diagram.Linking
import Canon.Diagram.SignAssignment
import Canon.Khovanov.Homology
import Canon.Khovanov.QuantumGrading

/-!
# The Batson–Seed deformation of the Khovanov complex

Batson and Seed deform Khovanov's differential by adding, at every crossing, the map of the saddle
read backwards, multiplied by a sign and by the difference of the weights of the two components
that cross.  The deformed complex is filtered by a normalisation of the quantum grading, and its
spectral sequence starts at Khovanov homology.

## Main definitions

* `KhovanovB.reverseEdgeMap R D c`: the sum of the reversed maps of the edges of the cube at the
  crossing `c`, with the signs of the edges.
* `KhovanovB.batsonSeedWeight s w c`: the coefficient of the crossing `c`.
* `KhovanovB.batsonSeedPerturbation R D s w`: the perturbation `d'`.
* `KhovanovB.batsonSeedDifferential R D s w`: the deformed differential `d + d'`.
* `KhovanovB.batsonSeedFiltration R D o`: the filtration of the chains.
-/

namespace KhovanovB

open Diagram

universe u

/-- The sum of the reverse edge maps of the cube of smoothings at the crossing `c`, each with the
sign of its edge: a chain over a smoothing with the 1-smoothing at `c` goes to the smoothing
with the 0-smoothing at `c` by the saddle read backwards, and all other chains go to zero.  Where
the edge merges two circles the reversed map applies the comultiplication `Δ` to the label of the
merged circle, and where it splits a circle the reversed map multiplies the two labels by `m`;
the labels of the other circles are kept.  The entry at `y`, `x` of the matrix is the coefficient
of `x` in the image of `y`.

See more: batson-seed-link-splitting-spectral p.6
See more: batson-seed-link-splitting-spectral p.7
Convention: the edge at `c` has the sign of Khovanov's cube, `-1` to the number of 1-smoothed crossings before `c` at its lower end. -/
def reverseEdgeMap (R : Type u) [CommRing R] (D : PD) (c : D.Crossing) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  Matrix.vecMulLinear (Matrix.of fun y x =>
    ((edgeSign x.state c * edgeIncidence (fun a b e => comulCoeff e a b)
      (fun a b e => mulCoeff b e a) D c x y : ℤ) : R))

/-- The coefficient of a crossing in the perturbation of Batson and Seed, for the signs `s` and
the weights `w` of the components: the sign of the crossing times the weight of the component
passing over minus the weight of the component passing under.  It vanishes at a crossing of a
component with itself.

See more: batson-seed-link-splitting-spectral p.7
Convention: any commutative ring and any family of signs. -/
def batsonSeedWeight {R : Type u} [CommRing R] {D : PD} (s : D.Crossing → ℤˣ)
    (w : D.Component → R) (c : D.Crossing) : R :=
  ((s c : ℤ) : R) * (w (D.overComponent c) - w (D.underComponent c))

/-- The perturbation `d'` of Batson and Seed of the Khovanov differential of a diagram, for the
signs `s` at the crossings and the weights `w` of the components: the sum over the crossings `c`
of the reverse edge map at `c` multiplied by `s c` times the difference of the weight of the over
strand and the weight of the under strand.  A crossing of a component with itself contributes
zero.

See more: batson-seed-link-splitting-spectral p.7
Convention: any commutative ring of coefficients, any weights and any family of signs; the square of `d + d'` is zero when the signs are a sign assignment (`Diagram.PD.IsSignAssignment`). -/
def batsonSeedPerturbation (R : Type u) [CommRing R] (D : PD) (s : D.Crossing → ℤˣ)
    (w : D.Component → R) : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  ∑ c : D.Crossing, batsonSeedWeight s w c • reverseEdgeMap R D c

/-- The differential `d + d'` of the deformed complex of Batson and Seed on the chains of the
Khovanov complex of a diagram: Khovanov's differential plus the perturbation of the signs `s` and
the weights `w`.

See more: batson-seed-link-splitting-spectral p.7
Convention: as for `KhovanovB.batsonSeedPerturbation`; it is a differential when the signs are a sign assignment. -/
def batsonSeedDifferential (R : Type u) [CommRing R] (D : PD) (s : D.Crossing → ℤˣ)
    (w : D.Component → R) : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  differential R D + batsonSeedPerturbation R D s w

/-- The filtration of Batson and Seed on the chains of the Khovanov complex of an oriented
diagram.  With `m` the number of components of the diagram and `g = (q - m)/2` the normalised
quantum grading of a generator, the step `p` is the span of the generators with `g ≤ p`, that is,
with `q - m ≤ 2p`.  It is an increasing filtration: Khovanov's differential keeps every step and
the perturbation sends the step `p` into the step `p - 1`.  For the pages, which are formed of
decreasing filtrations, it is read at `-p`.

See more: batson-seed-link-splitting-spectral p.7
See more: batson-seed-link-splitting-spectral p.5
Convention: as in the source the step `p` is where `g` is at most `p`, for integers `p`; the grading of a mixed chain is the largest one of its generators. -/
def batsonSeedFiltration (R : Type u) [CommRing R] (D : PD) (o : D.Orientation) (p : ℤ) :
    Submodule R (EnhancedState D → R) :=
  ⨆ (j : ℤ) (_ : j - (Fintype.card D.Component : ℤ) ≤ 2 * p), quantumGrading R D o j

end KhovanovB
