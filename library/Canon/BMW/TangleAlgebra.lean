import Canon.Diagram.StripTangle
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.RingQuot

/-!
# The Kauffman tangle algebra

The Kauffman tangle algebra on `n` strands over a commutative ring `R` is the algebra of the
monoid of tangles in the strip with `n` end points on each line, divided by Kauffman's three local
relations: the skein relation between the two crossings and the two smoothings, the relations
that remove a curl, and the relation that removes a free loop.

A local relation relates diagrams that are equal outside a small region.  For sliced diagrams
these are words that agree above and below some rows and, in these rows, to the left and to the
right of the pieces concerned.

## Main definitions

* `KauffmanTangleAlgebra R lam δ z n`: the algebra, with `Ring` and `Algebra R` structures.
* `KauffmanTangleAlgebra.mk`: the class of a tangle, as a homomorphism of monoids.
* `KauffmanTangleAlgebra.G`, `KauffmanTangleAlgebra.E`: the classes of the two basic tangles.
-/

open Diagram

namespace KauffmanTangleAlgebra

/-- The word in which the rows `L`, widened by `l` vertical strands on the left and `r` on the
right, stand below the rows `u` and above the rows `v`. -/
def inContext (u v : List (List Elementary)) (l r : ℕ) (L : List (List Elementary)) :
    List (List Elementary) :=
  u ++ L.map (Sliced.pad l r) ++ v

variable (R : Type*) [CommRing R]

/-- The tangle of a diagram as an element of the monoid algebra of the tangles. -/
noncomputable def diagram {n : ℕ} {w : List (List Elementary)} (h : IsSliced w n n) :
    MonoidAlgebra R (StripTangle n) :=
  MonoidAlgebra.of R (StripTangle n) (StripTangle.mk w h)

/-- The local Kauffman relations on tangles with `n` end points on each line, read with
`u`, `v` the rows outside and `l`, `r` the numbers of strands beside the region:

* `X₊ - X₋ = z (E - I)` for the two crossings, the cup over the cap `E` and two vertical
  strands `I`;
* a cup under `X₊` is `λ⁻¹` times the cup, and a cup under `X₋` is `λ` times the cup;
* a loop without crossings is `δ` times nothing. -/
def Rel (lam : Rˣ) (δ z : R) (n : ℕ) (x y : MonoidAlgebra R (StripTangle n)) : Prop :=
  ∃ (u v : List (List Elementary)) (l r : ℕ),
    (∃ (hp : IsSliced (inContext u v l r [[.crossPos]]) n n)
      (hm : IsSliced (inContext u v l r [[.crossNeg]]) n n)
      (hE : IsSliced (inContext u v l r [[.min], [.max]]) n n)
      (hI : IsSliced (inContext u v l r [[.id, .id]]) n n),
      x = diagram R hp - diagram R hm ∧ y = z • (diagram R hE - diagram R hI)) ∨
    (∃ (hk : IsSliced (inContext u v l r [[.crossPos], [.min]]) n n)
      (hc : IsSliced (inContext u v l r [[.min]]) n n),
      x = diagram R hk ∧ y = ((lam⁻¹ : Rˣ) : R) • diagram R hc) ∨
    (∃ (hk : IsSliced (inContext u v l r [[.crossNeg], [.min]]) n n)
      (hc : IsSliced (inContext u v l r [[.min]]) n n),
      x = diagram R hk ∧ y = (lam : R) • diagram R hc) ∨
    (∃ (ho : IsSliced (inContext u v l r [[.max], [.min]]) n n)
      (hv : IsSliced (inContext u v l r []) n n),
      x = diagram R ho ∧ y = δ • diagram R hv)

/-- The row with a single piece `e` at the strands `i` and `i + 1` of `n`. -/
def place (n : ℕ) (i : Fin (n - 1)) (e : Elementary) : List Elementary :=
  Sliced.pad i.val (n - 2 - i.val) [e]

/-- The diagram of a single crossing of the strands `i`, `i + 1` of `n` fits. -/
theorem isSliced_crossPos (n : ℕ) (i : Fin (n - 1)) :
    IsSliced [place n i .crossPos] n n := by
  have := i.isLt
  simp [IsSliced, place, Sliced.pad, simpleEnds, Elementary.ends]
  omega

/-- The diagram of a cup over a cap at the strands `i`, `i + 1` of `n` fits. -/
theorem isSliced_min_max (n : ℕ) (i : Fin (n - 1)) :
    IsSliced [place n i .min, place n i .max] n n := by
  have := i.isLt
  simp [IsSliced, place, Sliced.pad, simpleEnds, Elementary.ends]
  omega

end KauffmanTangleAlgebra

/-- The Kauffman tangle algebra `KT_{n,R}` over a commutative ring `R`, for a unit `λ` and
elements `δ`, `z` of `R`: the monoid algebra over `R` of the tangles in the strip with `n` end
points on each line (diagrams up to regular isotopy, multiplied by stacking, the first factor on
top), divided by the following relations between diagrams equal outside the region shown.

* Skein relation: the crossing `X₊` minus the crossing `X₋` is `z` times the difference of the
  cup over a cap and the two vertical strands.
* Untwisting: a cup with a curl, drawn as the crossing `X₊` above the cup, is `λ⁻¹` times the
  cup; with `X₋` in the place of `X₊` it is `λ` times the cup.
* Free loop: a diagram with a further closed curve without crossings is `δ` times the diagram.

The source assumes moreover that `δ` is invertible and that `λ⁻¹ - λ = z (δ - 1)`.

See more: goodman-hauschild-affine-bmw p.7
Convention: tangles are `Diagram.StripTangle n`; `X₊` is `crossPos`, whose strand from bottom left to top right is over; curls are named by this crossing over a cup, so `G E = λ⁻¹ E` for `G = X₊`; `δ`, `z` are any elements of `R` (the source: `δ` a unit, `λ⁻¹ - λ = z (δ - 1)`). -/
def KauffmanTangleAlgebra (R : Type*) [CommRing R] (lam : Rˣ) (δ z : R) (n : ℕ) : Type _ :=
  RingQuot (KauffmanTangleAlgebra.Rel R lam δ z n)

namespace KauffmanTangleAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n : ℕ}

noncomputable instance : Ring (KauffmanTangleAlgebra R lam δ z n) :=
  inferInstanceAs (Ring (RingQuot (Rel R lam δ z n)))

noncomputable instance : Algebra R (KauffmanTangleAlgebra R lam δ z n) :=
  inferInstanceAs (Algebra R (RingQuot (Rel R lam δ z n)))

/-- The class of a tangle in the Kauffman tangle algebra, as a homomorphism of monoids. -/
noncomputable def mk : StripTangle n →* KauffmanTangleAlgebra R lam δ z n :=
  (RingQuot.mkAlgHom R (Rel R lam δ z n)).toMonoidHom.comp (MonoidAlgebra.of R (StripTangle n))

/-- The class `G i` of the tangle whose only crossing is `X₊` of the strands `i` and `i + 1`,
the other strands being vertical.

See more: goodman-hauschild-affine-bmw p.6
Convention: strands are counted from `0`, so `G i` is the source's `G_{i+1}`; the crossing is `crossPos`, positive when both strands point up. -/
noncomputable def G (i : Fin (n - 1)) : KauffmanTangleAlgebra R lam δ z n :=
  mk lam δ z (StripTangle.mk [place n i .crossPos] (isSliced_crossPos n i))

/-- The class `E i` of the tangle in which a minimum joins the top points `i`, `i + 1` and a
maximum joins the bottom points `i`, `i + 1`, the other strands being vertical.

See more: goodman-hauschild-affine-bmw p.6
Convention: strands are counted from `0`, so `E i` is the source's `E_{i+1}`. -/
noncomputable def E (i : Fin (n - 1)) : KauffmanTangleAlgebra R lam δ z n :=
  mk lam δ z (StripTangle.mk [place n i .min, place n i .max] (isSliced_min_max n i))

end KauffmanTangleAlgebra
