import Canon.FurtherNotions.FramedTangleAlgebra

/-!
# The Birman–Murakami–Wenzl algebra by tangles

Some texts introduce the Birman–Murakami–Wenzl algebra by tangles and not by generators.  It is then
spanned by the framed tangles with `n` end points on each of two lines, and there are two local
relations: the two crossings add up to `m` times the sum of the two smoothings, and a curl costs a
factor `l`.

## Main definitions

* `BMWShortAlgebra.SkeinAlgebra R l m n`: the algebra.
* `BMWShortAlgebra.SkeinAlgebra.mk`: the class of a tangle.
-/

noncomputable section

open FurtherNotions FurtherNotions.UndirectedTangle

namespace BMWShortAlgebra

open MonoidAlgebra (of)

/-- The two local relations of the algebra of tangles, between framed tangles that differ only in
one region, with any tangles `v` below and `u` above the region and `a` and `b` vertical strands
beside it.

* The sum of the two crossings is `m` times the sum of the two smoothings.
* A minimum with a curl, which is drawn as `crossing false` on top of the minimum, is `l` times the
  minimum. -/
def SkeinRel (R : Type*) [CommRing R] (l m : R) (n : ℕ)
    (x y : MonoidAlgebra R (UndirectedTangle n n)) : Prop :=
  ∃ a b : ℕ,
    (∃ (v : UndirectedTangle n (a + (2 + b))) (u : UndirectedTangle (a + (2 + b)) n),
      x = of R _ (plug v u (crossing true)) + of R _ (plug v u (crossing false)) ∧
        y = m • (of R _ (plug v u (comp cap cup)) + of R _ (plug v u (strands 2)))) ∨
    ∃ (v : UndirectedTangle n (a + (0 + b))) (u : UndirectedTangle (a + (2 + b)) n),
      x = of R _ (plug v u (comp cup (crossing false))) ∧ y = l • of R _ (plug v u cup)

/-- **The Birman–Murakami–Wenzl algebra by tangles**, for elements `l` and `m` of a commutative ring
`R`: the monoid algebra of the framed tangles with `n` end points at the bottom and `n` at the top,
multiplied by stacking, the first factor on top, divided by the skein relation and the relation for
a curl (Ohtsuki, *Problems on invariants of knots and 3-manifolds*, p. 469, with `R = ℂ`).  The
tangles are framed, because a curl changes the tangle. -/
def SkeinAlgebra (R : Type*) [CommRing R] (l m : R) (n : ℕ) : Type _ :=
  RingQuot (SkeinRel R l m n)
deriving Ring, Algebra R

namespace SkeinAlgebra

variable {R : Type*} [CommRing R] (l m : R) {n : ℕ}

/-- The class of a tangle, as a homomorphism of monoids. -/
def mk : UndirectedTangle n n →* SkeinAlgebra R l m n :=
  (RingQuot.mkAlgHom R (SkeinRel R l m n)).toMonoidHom.comp (of R _)

end SkeinAlgebra

end BMWShortAlgebra
