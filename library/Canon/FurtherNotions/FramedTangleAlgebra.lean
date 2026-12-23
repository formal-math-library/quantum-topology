/-
The Kauffman tangle algebra of framed tangles in a box.
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Composition
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.RingQuot

/-!
# The Kauffman tangle algebra of framed tangles

The framed tangles in a box with `n` end points at the bottom and `n` at the top, up to isotopy,
form a monoid.  The Kauffman tangle algebra on `n` strands is the algebra of this monoid, divided by
Kauffman's local relations: the skein relation between the two crossings and the two smoothings, the
relations that remove a curl, and the relation that removes a free loop.

## Main definitions

* `FurtherNotions.FramedTangleAlgebra R lam δ z n`: the algebra.
* `FurtherNotions.FramedTangleAlgebra.mk`: the class of a framed tangle.
* `FurtherNotions.FramedTangleAlgebra.G`, `FurtherNotions.FramedTangleAlgebra.E`: the classes of the two
  basic tangles.
-/

noncomputable section

namespace FurtherNotions

variable {a b k m n : ℕ}

namespace UndirectedTangle

/-- The framed tangles with `n` end points at the bottom and `n` at the top form a monoid: in a
product the first factor is on top of the second one. -/
instance : Monoid (UndirectedTangle n n) where
  mul x y := comp y x
  mul_assoc x y z := (comp_assoc z y x).symm
  one := strands n
  one_mul := comp_strands
  mul_one := strands_comp

/-- The crossing of two strands, with the framing towards the reader.  The strand from the bottom
left to the top right is in front for `pos = true` and behind for `pos = false`. -/
def crossing (pos : Bool) : UndirectedTangle 2 2 :=
  mk (FramedTangleB.crossing pos true true) (Supplements.meetsFaces_crossing pos true true)

/-- A minimum: an arc that joins two end points at the top, with the framing towards the reader. -/
def cup : UndirectedTangle 0 2 :=
  mk (FramedTangleB.cup true) (Supplements.meetsFaces_cup true)

/-- A maximum: an arc that joins two end points at the bottom, with the framing towards the
reader. -/
def cap : UndirectedTangle 2 0 :=
  mk (FramedTangleB.cap true) (Supplements.meetsFaces_cap true)

/-- The tangle `x` between `l` and `r` vertical strands, with `v` below and `u` above. -/
def plug {l r : ℕ} (v : UndirectedTangle k (l + (a + r))) (u : UndirectedTangle (l + (b + r)) m)
    (x : UndirectedTangle a b) : UndirectedTangle k m :=
  comp v (comp (tensor (strands l) (tensor x (strands r))) u)

/-- The tangle `x` in the place of the strands `i` and `i + 1` of `n` vertical strands. -/
def place (i : Fin (n - 1)) (x : UndirectedTangle 2 2) : UndirectedTangle n n :=
  (by omega : (i : ℕ) + (2 + (n - 2 - i)) = n) ▸
    tensor (strands i) (tensor x (strands (n - 2 - i)))

end UndirectedTangle

open UndirectedTangle

namespace FramedTangleAlgebra

open MonoidAlgebra (of)

/-- **Kauffman's local relations** between framed tangles that differ only in one region, with any
tangles `v` below and `u` above the region and `l` and `r` vertical strands beside it.  The algebra
identifies `x` with `y` in each of the following cases.

* `x` is the difference of the two crossings, and `y` is `z` times the difference of the two
  smoothings.
* `x` is a minimum with `crossing true` on top of it, and `y` is `λ⁻¹` times the minimum.
* `x` is a minimum with `crossing false` on top of it, and `y` is `λ` times the minimum.
* `x` is a free loop, and `y` is `δ` times the tangle without it. -/
def Rel (R : Type*) [CommRing R] (lam : Rˣ) (δ z : R) (n : ℕ)
    (x y : MonoidAlgebra R (UndirectedTangle n n)) : Prop :=
  ∃ l r : ℕ,
    (∃ (v : UndirectedTangle n (l + (2 + r))) (u : UndirectedTangle (l + (2 + r)) n),
      x = of R _ (plug v u (crossing true)) - of R _ (plug v u (crossing false)) ∧
        y = z • (of R _ (plug v u (comp cap cup)) - of R _ (plug v u (strands 2)))) ∨
    (∃ (v : UndirectedTangle n (l + (0 + r))) (u : UndirectedTangle (l + (2 + r)) n),
      x = of R _ (plug v u (comp cup (crossing true))) ∧ y = lam⁻¹ • of R _ (plug v u cup) ∨
        x = of R _ (plug v u (comp cup (crossing false))) ∧ y = lam • of R _ (plug v u cup)) ∨
    ∃ (v : UndirectedTangle n (l + (0 + r))) (u : UndirectedTangle (l + (0 + r)) n),
      x = of R _ (plug v u (comp cup cap)) ∧ y = δ • of R _ (plug v u (strands 0))

end FramedTangleAlgebra

/-- The **Kauffman tangle algebra** `KT_{n,R}` over a commutative ring `R`, for a unit `λ` and
elements `δ`, `z` of `R`.  It is the algebra of tangle diagrams up to regular isotopy
(`FurtherNotions.FramedTangleAlgebra.exists_algEquiv_diagrams`), written with the framed tangles that
the diagrams draw: the monoid algebra over `R` of the framed tangles without directions in a box
that have `n` end points at the bottom and `n` at the top (up to isotopy, multiplied by stacking,
the first factor on top), divided by the following relations between tangles that differ only in the
region described.

* Skein relation: the crossing `X₊`, in which the strand from the bottom left is in front, minus the
  opposite crossing `X₋` is `z` times the difference of a minimum over a maximum and of two vertical
  strands.
* Untwisting: a minimum with a curl, drawn as the crossing `X₊` above the minimum, is `λ⁻¹` times
  the minimum; with `X₋` in the place of `X₊` it is `λ` times the minimum.
* Free loop: a tangle with a further unknotted closed component, which is not linked with it and is
  framed without twists, is `δ` times the tangle.

The source assumes moreover that `δ` is invertible and that `λ⁻¹ - λ = z (δ - 1)`.

See more: goodman-hauschild-affine-bmw p.7
Convention: made of the framed tangles in space that the source's diagrams draw; curls are named by the crossing over a minimum, so `G E = λ⁻¹ E` for `G = X₊`; `δ`, `z` are any elements of `R` (the source: `δ` a unit, `λ⁻¹ - λ = z (δ - 1)`). -/
def FramedTangleAlgebra (R : Type*) [CommRing R] (lam : Rˣ) (δ z : R) (n : ℕ) : Type _ :=
  RingQuot (FramedTangleAlgebra.Rel R lam δ z n)

namespace FramedTangleAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

instance : Ring (FramedTangleAlgebra R lam δ z n) :=
  inferInstanceAs (Ring (RingQuot (Rel R lam δ z n)))

instance : Algebra R (FramedTangleAlgebra R lam δ z n) :=
  inferInstanceAs (Algebra R (RingQuot (Rel R lam δ z n)))

/-- The class of a framed tangle in the Kauffman tangle algebra, as a homomorphism of monoids. -/
def mk : UndirectedTangle n n →* FramedTangleAlgebra R lam δ z n :=
  (RingQuot.mkAlgHom R (Rel R lam δ z n)).toMonoidHom.comp (MonoidAlgebra.of R _)

/-- The class `G i` of the tangle whose only crossing is `X₊`, of the strands `i` and `i + 1`, the
other strands being vertical. The isomorphism to the algebra of tangle diagrams takes it to this
crossing: `FurtherNotions.FramedTangleAlgebra.exists_algEquiv_diagrams`.

See more: goodman-hauschild-affine-bmw p.6
Convention: strands are counted from `0`, so `G i` is the source's `G_{i+1}`; the crossing is positive when both strands point up. -/
def G (i : Fin (n - 1)) : FramedTangleAlgebra R lam δ z n :=
  mk lam δ z (place i (crossing true))

/-- The class `E i` of the tangle in which a minimum joins the top points `i`, `i + 1` and a
maximum joins the bottom points `i`, `i + 1`, the other strands being vertical. The isomorphism to
the algebra of tangle diagrams takes it to the diagram of this tangle
(`FurtherNotions.FramedTangleAlgebra.exists_algEquiv_diagrams`).

See more: goodman-hauschild-affine-bmw p.6
Convention: strands are counted from `0`, so `E i` is the source's `E_{i+1}`. -/
def E (i : Fin (n - 1)) : FramedTangleAlgebra R lam δ z n :=
  mk lam δ z (place i (comp cap cup))

end FramedTangleAlgebra

end FurtherNotions
