/-
The Hennings algorithm: the evaluation of a link diagram by beads in a ribbon Hopf algebra.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Hennings algorithm

Let `H` be a ribbon Hopf algebra with universal R-matrix `R = ∑ j, s j ⊗ t j`, antipode `S` and
balancing group-like element `G`, so that `S² x = G x G⁻¹`.  The Hennings algorithm, in the
graphical calculus of Kauffman and Radford, evaluates a diagram of a link in the plane, with an
orientation and a base point on every component, as follows.  Every crossing is given an index `j`
and puts one bead on each of its two strands, the legs of `R` or of `R⁻¹`.  The beads of a
component are pushed to its base point, the antipode being applied whenever a bead passes an
extremum of the height, and are multiplied there together with a power of `G` fixed by the Whitney
degree of the component.  A linear form `λ` is applied to the product on every component, and the
results are multiplied and summed over all choices of the indices.

The diagram enters through its *rotational Gauss code*: the sign of every crossing, the Whitney
degree of every component and, for every component, the list of its passages through the
crossings, each with the number of half-turns that the tangent has made.

## Main definitions

* `Hennings.antipodePow k G h`: the power `S ^ h` of the antipode, for an integer `h`.
* `Hennings.bead`, `Hennings.word`: the bead of a passage and the product of the beads of a
  component.
* `Hennings.bracket lam G s t pos W code`: the sum of the products of the beads of a rotational
  Gauss code, which is the scalar `T_λ` of a diagram with that code.
-/

namespace Hennings

open HopfAlgebra

variable (k : Type*) {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The power `S ^ h` of the antipode `S` of `H`, for an integer exponent `h`, computed with a
unit `G` such that `S² x = G x G⁻¹`: writing `h = 2 a + r` with `r` equal to `0` or `1`, it sends
`x` to `G ^ a * x * G ^ (-a)` if `r = 0` and to `G ^ a * S x * G ^ (-a)` if `r = 1`. -/
def antipodePow (G : Hˣ) (h : ℤ) (x : H) : H :=
  ↑(G ^ (h / 2)) * (if h % 2 = 0 then x else antipode k x) * ↑(G ^ (-(h / 2)))

variable {ι : Type*} {m : ℕ}

/-- The bead of one passage of a component through a crossing.  The passage `p = (c, o, h)` is
through the crossing `c`; it is the overpassage if `o` is true and the underpassage otherwise, and
`h` is its number of half-turns.  With the index `j = f c` of the crossing, the bead is `S ^ h`
applied to the leg `t j` on the overpassage and, on the underpassage, to the leg `s j` if the
crossing is negative and to `S (s j)` if it is positive (`pos c`). -/
def bead (G : Hˣ) (s t : ι → H) (pos : Fin m → Bool) (f : Fin m → ι) (p : Fin m × Bool × ℤ) : H :=
  antipodePow k G p.2.2
    (if p.2.1 then t (f p.1) else if pos p.1 then antipode k (s (f p.1)) else s (f p.1))

/-- The product of the beads of the passages of a list `l`, in the order in which the beads meet
the base point: the bead of a later passage stands to the left of the bead of an earlier one. -/
def word (G : Hˣ) (s t : ι → H) (pos : Fin m → Bool) (f : Fin m → ι)
    (l : List (Fin m × Bool × ℤ)) : H :=
  (l.reverse.map (bead k G s t pos f)).prod

variable {k}

/-- The sum of the products of the beads of a rotational Gauss code with `n` components and `m`
crossings: the scalar `T_λ` of the Hennings algorithm, in the form of Kauffman and Radford, for
a link diagram with that code, when `∑ j, s j ⊗ t j` is a universal R-matrix of `H`, `G` is a
group-like element with `S² x = G x G⁻¹` and `lam` is a right integral.  Here these data are
any elements and any linear form; the laws are imposed where a diagram is evaluated, by
`Hennings.closureBracket.sliced` and by `Hennings.IsLinkValue`.

The code is read as follows: `pos c` tells whether the crossing `c` is positive after its
downward strands are reversed; `W i` is the Whitney degree of the component `i`, and a
counterclockwise circle has Whitney degree `1`; `code i` lists the passages `(c, o, h)` of the
component `i` in the order met from the base point: through the crossing `c`, over it if `o`,
after `h` half-turns, the integer part of `θ / π` for the angle `θ` from the horizontal
direction to the tangent, counted counterclockwise and followed continuously from the base
point, where `0 ≤ θ < 2π`.

Every crossing `c` receives an index `f c`, its overpassing strand the bead `t (f c)` and its
underpassing strand `s (f c)` if it is negative and `S (s (f c))` if it is positive; a bead with
`h` half-turns becomes its image under `S ^ h`.  The word `w i` of the component `i` is
`G ^ (1 - W i)` times its beads, later passages to the left, and the value is the sum over all
`f` of the products of the `λ (w i)`.  With these conventions the positive crossing is the
inverse of the flip composed with `R`, and a curl of writhe `+1` yields the ribbon element `v`
(`Hennings.bracket_curl_pos`). -/
def bracket (lam : H →ₗ[k] k) (G : Hˣ) [Fintype ι] (s t : ι → H) {n : ℕ} (pos : Fin m → Bool)
    (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) : k :=
  ∑ f : Fin m → ι, ∏ i, lam (↑(G ^ (1 - W i)) * word k G s t pos f (code i))

end Hennings
