/-
The maps of flat-tangle spaces given by the minimal cobordisms that contract matchings and by the
saddles at the crossings.
-/
import Canon.Khovanov.ArcAlgebra.Closure
import Canon.Khovanov.ArcAlgebra.Surface
import Mathlib.Data.Fintype.Sigma

/-!
# Contraction and saddle maps

For a resolution `s` of a tangle diagram code `D` the space `F(D(s))` is free on the pairs of two
crossingless matchings `a`, `c` together with a labelling of the circles of `W(c) D(s) a`.  The
arc algebra is the case of the vertical flat tangle.  It acts from the left by the minimal
cobordism that contracts a matching and its mirror image at the top line, and from the right by
the one at the bottom line.  Both cobordisms, and the saddle at a crossing, are surfaces with one
saddle for each contracted pair of arcs; their maps are values of `KhovanovArc.surfaceMap`.

## Main definitions

* `KhovanovArc.Generator D s`: the basis of `F(D(s))`.
* `KhovanovArc.leftMul`, `KhovanovArc.rightMul`: the contraction maps.
* `KhovanovArc.saddleMap`: the map of the saddle at a crossing.
-/

open TangleB

namespace KhovanovArc

/-- The only resolution of the vertical flat tangle, which has no crossings. -/
def verticalState (n : ℕ) : (vertical n).State := fun k => k.elim0

variable {m n : ℕ}

/-- The standard basis of `F(D(s))`: a matching below, a matching above, and a label `1` (`false`)
or `X` (`true`) on every circle of the closure. -/
def Generator (D : PD (2 * n) (2 * m)) (s : D.State) : Type :=
  Σ p : Matching n × Matching m, (Circle D s p.1 p.2 → Bool)
deriving DecidableEq, Fintype

/-- The degree of a basis vector in `F(D(s)) = ⊕ F(W(c) D(s) a){n}`, where `1` has degree `-1`,
`X` has degree `1` and `2 n` is the number of bottom end points: the number of circles with `X`
minus the number with `1`, plus `n`. -/
def Generator.degree {D : PD (2 * n) (2 * m)} {s : D.State} (v : Generator D s) : ℤ :=
  ((Finset.univ.filter fun C => v.2 C = true).card : ℤ) -
    (Finset.univ.filter fun C => v.2 C = false).card + n

/-- A point of the vertical flat tangle on `2 m` strands as a point on the top line of `D`. -/
def toTop (D : PD (2 * n) (2 * m)) : Point (vertical m) → Point D
  | Sum.inl (Sum.inl x) => x.1.elim0
  | Sum.inl (Sum.inr p) => Sum.inl (Sum.inr (Sum.inr (Sum.elim id id p)))
  | Sum.inr l => l.elim0

/-- A point of the vertical flat tangle on `2 n` strands as a point on the bottom line of `D`. -/
def toBottom (D : PD (2 * n) (2 * m)) : Point (vertical n) → Point D
  | Sum.inl (Sum.inl x) => x.1.elim0
  | Sum.inl (Sum.inr p) => Sum.inl (Sum.inr (Sum.inl (Sum.elim id id p)))
  | Sum.inr l => l.elim0

/-- Two points on one circle of the vertical closure by `c` and `d` lie, on the top line of `D`, in
one component of the surface between the closures by `c` and by `d`. -/
theorem toTop_piece (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n) (c d : Matching m)
    {p q : Point (vertical m)}
    (h : circleSetoid (vertical m) (closing (vertical m) (verticalState m) c d) p q) :
    pieceSetoid D (closing D s a c) (closing D s a d) (toTop D p) (toTop D q) := by
  induction h with
  | rel p q hpq =>
    rcases p with (x | i | i) | l <;> rcases q with (y | j | j) | l' <;>
      first
        | exact x.1.elim0 | exact y.1.elim0 | exact l.elim0 | exact l'.elim0 | skip
    all_goals rcases hpq with hpq | hpq
    all_goals simp [vertical, closing, TemperleyLiebB.idPartner] at hpq
    all_goals subst hpq
    all_goals first
      | exact Relation.EqvGen.refl _
      | exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      | exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- Two points on one circle of the vertical closure by `a` and `a'` lie, on the bottom line of
`D`, in one component of the surface between the closures by `a'` and by `a`. -/
theorem toBottom_piece (D : PD (2 * n) (2 * m)) (s : D.State) (a a' : Matching n) (c : Matching m)
    {p q : Point (vertical n)}
    (h : circleSetoid (vertical n) (closing (vertical n) (verticalState n) a a') p q) :
    pieceSetoid D (closing D s a' c) (closing D s a c) (toBottom D p) (toBottom D q) := by
  induction h with
  | rel p q hpq =>
    rcases p with (x | i | i) | l <;> rcases q with (y | j | j) | l' <;>
      first
        | exact x.1.elim0 | exact y.1.elim0 | exact l.elim0 | exact l'.elim0 | skip
    all_goals rcases hpq with hpq | hpq
    all_goals simp [vertical, closing, TemperleyLiebB.idPartner] at hpq
    all_goals subst hpq
    all_goals first
      | exact Relation.EqvGen.refl _
      | exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
      | exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- The number of saddles in a component of the surface that contracts the pairs of arcs at the
top line: half the number of its top end points. -/
def topSaddles (D : PD (2 * n) (2 * m)) (f g : D.Dart → D.Dart) (k : Piece D f g) : ℕ :=
  (Finset.univ.filter fun j : Fin (2 * m) =>
    Quotient.mk (pieceSetoid D f g) (Sum.inl (Sum.inr (Sum.inr j))) = k).card / 2

/-- The number of saddles in a component of the surface that contracts the pairs of arcs at the
bottom line: half the number of its bottom end points. -/
def bottomSaddles (D : PD (2 * n) (2 * m)) (f g : D.Dart → D.Dart) (k : Piece D f g) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n) =>
    Quotient.mk (pieceSetoid D f g) (Sum.inl (Sum.inr (Sum.inl i))) = k).card / 2

/-- The matrix of the contraction `F(W(d) c) ⊗ F(W(c) D(s) a) → F(W(d) D(s) a)`: the surface is
the identity away from the top line and contracts `c W(c)` there, with one saddle for each arc of
`c`. -/
def leftSurfaceCoeff (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n) (c d : Matching m)
    (ℓ₁ : Circle (vertical m) (verticalState m) c d → Bool) (ℓ₂ : Circle D s a c → Bool)
    (ℓ' : Circle D s a d → Bool) : ℤ :=
  let f := closing D s a c
  let g := closing D s a d
  let ι : Circle (vertical m) (verticalState m) c d ⊕ Circle D s a c → Piece D f g :=
    Sum.elim (Quotient.map (toTop D) fun _ _ h => toTop_piece D s a c d h) (pieceOfFirst D f g)
  let ο : Circle D s a d → Piece D f g := pieceOfSecond D f g
  surfaceCoeff ι ο (genusOfSaddles ι ο (topSaddles D f g)) (Sum.elim ℓ₁ ℓ₂) ℓ'

/-- The matrix of the contraction `F(W(c) D(s) a') ⊗ F(W(a') a) → F(W(c) D(s) a)`: the surface is
the identity away from the bottom line and contracts `a' W(a')` there, with one saddle for each
arc of `a'`. -/
def rightSurfaceCoeff (D : PD (2 * n) (2 * m)) (s : D.State) (a a' : Matching n) (c : Matching m)
    (ℓ₁ : Circle D s a' c → Bool) (ℓ₂ : Circle (vertical n) (verticalState n) a a' → Bool)
    (ℓ' : Circle D s a c → Bool) : ℤ :=
  let f := closing D s a' c
  let g := closing D s a c
  let ι : Circle D s a' c ⊕ Circle (vertical n) (verticalState n) a a' → Piece D f g :=
    Sum.elim (pieceOfFirst D f g)
      (Quotient.map (toBottom D) fun _ _ h => toBottom_piece D s a a' c h)
  let ο : Circle D s a c → Piece D f g := pieceOfSecond D f g
  surfaceCoeff ι ο (genusOfSaddles ι ο (bottomSaddles D f g)) (Sum.elim ℓ₁ ℓ₂) ℓ'

/-- The matrix of the left action on generators: zero unless the matching at the bottom of the
algebra element is the one at the top of the module element and the outer matchings are kept. -/
def leftCoeff (D : PD (2 * n) (2 * m)) (s : D.State)
    (h : Generator (vertical m) (verticalState m)) (v w : Generator D s) : ℤ :=
  match h, v, w with
  | ⟨(c, d), ℓ₁⟩, ⟨(a, c'), ℓ₂⟩, ⟨(a', d'), ℓ'⟩ =>
    if e : c' = c ∧ a' = a ∧ d' = d then
      leftSurfaceCoeff D s a c d ℓ₁ (e.1 ▸ ℓ₂) (e.2.1 ▸ e.2.2 ▸ ℓ')
    else 0

/-- The matrix of the right action on generators: zero unless the matching at the bottom of the
module element is the one at the top of the algebra element and the outer matchings are kept. -/
def rightCoeff (D : PD (2 * n) (2 * m)) (s : D.State) (v : Generator D s)
    (h : Generator (vertical n) (verticalState n)) (w : Generator D s) : ℤ :=
  match v, h, w with
  | ⟨(a', c), ℓ₁⟩, ⟨(a, b), ℓ₂⟩, ⟨(a'', c'), ℓ'⟩ =>
    if e : b = a' ∧ a'' = a ∧ c' = c then
      rightSurfaceCoeff D s a a' c ℓ₁ (e.1 ▸ ℓ₂) (e.2.1 ▸ e.2.2 ▸ ℓ')
    else 0

/-- The unit of the arc algebra in coordinates: the sum over the matchings `a` of `1 ⊗ ⋯ ⊗ 1` in
the summand `F(W(a) a)`. -/
def unitVector (n : ℕ) : Generator (vertical n) (verticalState n) → ℤ := fun v =>
  if v.1.1 = v.1.2 ∧ ∀ C, v.2 C = false then 1 else 0

/-- The bilinear map of a three-index matrix on free modules. -/
def bilinearOfCoeff {P Q R : Type} [Fintype P] [Fintype Q] (κ : P → Q → R → ℤ) :
    (P → ℤ) →ₗ[ℤ] (Q → ℤ) →ₗ[ℤ] (R → ℤ) :=
  LinearMap.mk₂ ℤ (fun x y r => ∑ p, ∑ q, x p * y q * κ p q r)
    (fun x x' y => by
      funext r
      simp [add_mul, Finset.sum_add_distrib])
    (fun t x y => by
      funext r
      simp [Finset.mul_sum, mul_assoc])
    (fun x y y' => by
      funext r
      simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun t x y => by
      funext r
      simp [Finset.mul_sum, mul_assoc, mul_left_comm])

/-- The left contraction map `Hᵐ × F(D(s)) → F(D(s))`, bilinear: on the summands `F(W(d) c)` and
`F(W(c') D(s) a)` it is zero unless `c = c'`, and is then the map of the minimal cobordism that
contracts `c W(c)`.

See more: khovanov-functor-valued-tangles p.21
See more: khovanov-functor-valued-tangles p.16
Convention: the values are on coordinates in the standard bases; the surface has one saddle for each contracted arc, and its genus is read from the Euler characteristic of each component. -/
def leftMul (D : PD (2 * n) (2 * m)) (s : D.State) :
    (Generator (vertical m) (verticalState m) → ℤ) →ₗ[ℤ]
      (Generator D s → ℤ) →ₗ[ℤ] (Generator D s → ℤ) :=
  bilinearOfCoeff (leftCoeff D s)

/-- The right contraction map `F(D(s)) × Hⁿ → F(D(s))`, bilinear: on the summands
`F(W(c) D(s) a')` and `F(W(b) a)` it is zero unless `a' = b`, and is then the map of the minimal
cobordism that contracts `b W(b)`.

See more: khovanov-functor-valued-tangles p.21
Convention: the values are on coordinates in the standard bases; the surface has one saddle for each contracted arc, and its genus is read from the Euler characteristic of each component. -/
def rightMul (D : PD (2 * n) (2 * m)) (s : D.State) :
    (Generator D s → ℤ) →ₗ[ℤ] (Generator (vertical n) (verticalState n) → ℤ) →ₗ[ℤ]
      (Generator D s → ℤ) :=
  bilinearOfCoeff (rightCoeff D s)

/-- The matrix of the saddle at the crossing `k` between two closures by the same matchings. -/
def saddleSurfaceCoeff (D : PD (2 * n) (2 * m)) (s t : D.State) (k : D.Crossing) (a : Matching n)
    (c : Matching m) (ℓ : Circle D s a c → Bool) (ℓ' : Circle D t a c → Bool) : ℤ :=
  let f := closing D s a c
  let g := closing D t a c
  let ι : Circle D s a c → Piece D f g := pieceOfFirst D f g
  let ο : Circle D t a c → Piece D f g := pieceOfSecond D f g
  surfaceCoeff ι ο
    (genusOfSaddles ι ο fun p =>
      if Quotient.mk (pieceSetoid D f g) (Sum.inl (Sum.inl (k, 0))) = p then 1 else 0) ℓ ℓ'

/-- The matrix of the saddle at the crossing `k` on generators: the matchings are kept. -/
def saddleCoeff (D : PD (2 * n) (2 * m)) (s t : D.State) (k : D.Crossing) (v : Generator D s)
    (w : Generator D t) : ℤ :=
  match v, w with
  | ⟨(a, c), ℓ⟩, ⟨(a', c'), ℓ'⟩ =>
    if e : a' = a ∧ c' = c then saddleSurfaceCoeff D s t k a c ℓ (e.1 ▸ e.2 ▸ ℓ') else 0

/-- The map `F(D(s)) → F(D(t))` of the elementary saddle cobordism at the crossing `k`, for
resolutions `s` and `t` that differ only at `k`: the identity away from a disc around `k` and one
saddle inside.

See more: khovanov-functor-valued-tangles p.34
Convention: it is used only for `s` with the 0-resolution at `k` and `t` equal to `s` with the 1-resolution at `k`, the edges of the cube, where it has degree one before the shifts; for other pairs the same formula gives an unused value. -/
def saddleMap (D : PD (2 * n) (2 * m)) (s t : D.State) (k : D.Crossing) :
    (Generator D s → ℤ) →ₗ[ℤ] (Generator D t → ℤ) :=
  Matrix.vecMulLinear (Matrix.of (saddleCoeff D s t k))

end KhovanovArc
