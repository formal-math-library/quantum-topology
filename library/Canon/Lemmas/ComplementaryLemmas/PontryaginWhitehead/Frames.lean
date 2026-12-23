/-
Homogeneous 4-cochains from a braided action and a 2-cocycle.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The loop of a homogeneous 2-cocycle in a family of pointed braided categories

Let `A` be an abelian group.  A family over a set `V` of vertices consists of an abelian 3-cocycle
`(W u, C u)` on `A` for each vertex `u`, the associator and the braiding of a pointed braided
category with group of objects `A`, of braided tensor structures `Y u v` on the identity of `A`
from the category at `v` to that at `u`, and of monoidal comparisons `E u v w` of these.

A homogeneous 2-cocycle `m` on `V` with values in `A` gives six products of three elements at
each chain `u, v, w, r, s` of vertices, one for each order of inserting `v, w, r` between `u` and
`s`.  They have the same value in `A`, and the way once round them is a scalar.  These scalars
form a 4-cocycle, and cohomologous 2-cocycles have cohomologous 4-cocycles.

## Main definitions and results

* `ComplementaryLemmas.PontryaginWhitehead.Frames V A N`: such families, with scalars in `N`.
* `ComplementaryLemmas.PontryaginWhitehead.Frames.loop`: the 4-cochain of a 2-cochain `m`.
* `ComplementaryLemmas.PontryaginWhitehead.Frames.loop_cocycle`: it is a cocycle if `m` is one.
* `ComplementaryLemmas.PontryaginWhitehead.Frames.loop_sub_loop`: cohomologous 2-cocycles have
  cohomologous 4-cocycles.
-/

namespace ComplementaryLemmas.PontryaginWhitehead

variable {V V' A N : Type*} [CommGroup A] [AddCommGroup N]

variable (V A N) in
/-- A family of pointed braided categories with group of objects `A` over a set `V` of vertices,
written with scalars in `N`: associators `W u` and braidings `C u`, tensor structures `Y u v` on
the identity from the category at `v` to that at `u`, and comparisons `E u v w`. -/
structure Frames where
  /-- The associator at `u`. -/
  W : V → A → A → A → N
  /-- The braiding at `u`. -/
  C : V → A → A → N
  /-- The tensor structure on the identity from the category at `v` to that at `u`. -/
  Y : V → V → A → A → N
  /-- The comparison of the composite from `w` to `v` to `u` with the functor from `w` to `u`. -/
  E : V → V → V → A → N
  pentagon (u : V) (x y z w : A) :
    W u (x * y) z w + W u x y (z * w) = W u x y z + W u x (y * z) w + W u y z w
  hexagon_right (u : V) (x y z : A) :
    W u y z x + C u x (y * z) + W u x y z = C u x z + W u y x z + C u x y
  hexagon_left (u : V) (x y z : A) :
    -W u z x y + C u (x * y) z - W u x y z = C u x z - W u x z y + C u y z
  tensor (u v : V) (x y z : A) :
    Y u v (x * y) z + Y u v x y + W v x y z = W u x y z + Y u v x (y * z) + Y u v y z
  braided (u v : V) (x y : A) : C v x y + Y u v x y = Y u v y x + C u x y
  monoidal (u v w : V) (x y : A) :
    E u v w (x * y) + Y v w x y + Y u v x y = Y u w x y + E u v w x + E u v w y
  assoc (u v w r : V) (x : A) : E u w r x + E u v w x = E u v r x + E v w r x

namespace Frames

/-- The pullback of a family along a map of the sets of vertices. -/
@[simps]
def comap (D : Frames V A N) (p : V' → V) : Frames V' A N where
  W u := D.W (p u)
  C u := D.C (p u)
  Y u v := D.Y (p u) (p v)
  E u v w := D.E (p u) (p v) (p w)
  pentagon _ := D.pentagon _
  hexagon_right _ := D.hexagon_right _
  hexagon_left _ := D.hexagon_left _
  tensor _ _ := D.tensor _ _
  braided _ _ := D.braided _ _
  monoidal _ _ _ := D.monoidal _ _ _
  assoc _ _ _ _ := D.assoc _ _ _ _

/-- The scalar of the way once round the six products of three values of `m` at the chain
`u, v, w, r, s`. -/
def loop (D : Frames V A N) (m : V → V → V → A) (u v w r s : V) : N :=
  D.C u (m u v w) (m w r s) + D.E u v w (m w r s) +
    (D.Y u v (m v r s) (m v w r) - D.Y u v (m v w s) (m w r s)) +
    (D.W u (m u v s) (m v r s) (m v w r) - D.W u (m u r s) (m u v r) (m v w r)) +
    (D.W u (m u w s) (m u v w) (m w r s) - D.W u (m u v s) (m v w s) (m w r s)) +
    (D.W u (m u r s) (m u w r) (m u v w) - D.W u (m u w s) (m w r s) (m u v w))

/-- **The loop of a 2-cocycle is a 4-cocycle.**  The proof adds the pentagon equations of the
24 orders in which `v, w, r, s` can be inserted between `u` and `t`, and the hexagon equations of
the orders in which two of them are exchanged across the others. -/
theorem loop_cocycle (D : Frames V A N) {m : V → V → V → A}
    (hm : ∀ u v w r, m u v w * m u w r = m v w r * m u v r) (u v w r s t : V) :
    D.loop m v w r s t + D.loop m u v r s t + D.loop m u v w r t =
      D.loop m u w r s t + D.loop m u v w s t + D.loop m u v w r s := by
  have hm' (u v w r : V) : m u v r * m v w r = m u v w * m u w r := by rw [hm, mul_comm]
  have P (x y z w : A) {p q r : A} : x * y = p → y * z = q → z * w = r →
      D.W u p z w + D.W u x y r = D.W u x y z + D.W u x q w + D.W u y z w := by
    rintro rfl rfl rfl
    exact D.pentagon u x y z w
  have H (x y z : A) {q : A} : y * z = q →
      D.W u y z x + D.C u x q + D.W u x y z = D.C u x z + D.W u y x z + D.C u x y := by
    rintro rfl
    exact D.hexagon_right u x y z
  have K (x y z : A) {p : A} : x * y = p →
      -D.W u z x y + D.C u p z - D.W u x y z = D.C u x z - D.W u x z y + D.C u y z := by
    rintro rfl
    exact D.hexagon_left u x y z
  have Q (x y z : A) {p q : A} : x * y = p → y * z = q →
      D.Y u v p z + D.Y u v x y + D.W v x y z = D.W u x y z + D.Y u v x q + D.Y u v y z := by
    rintro rfl rfl
    exact D.tensor u v x y z
  have S (x y : A) {p : A} : x * y = p →
      D.E u v w p + D.Y v w x y + D.Y u v x y = D.Y u w x y + D.E u v w x + D.E u v w y := by
    rintro rfl
    exact D.monoidal u v w x y
  simp only [loop]
  linear_combination (norm := abel)
    P (m u v t) (m v w t) (m w r t) (m r s t) (hm' u v w t) (hm' v w r t) (hm' w r s t)
    - P (m u v t) (m v w t) (m w s t) (m w r s) (hm' u v w t) (hm' v w s t) (mul_comm _ _)
    - P (m u v t) (m v r t) (m v w r) (m r s t) (hm' u v r t) (mul_comm _ _) rfl
    + P (m u v t) (m v r t) (m r s t) (m v w r) (hm' u v r t) (hm' v r s t) (mul_comm _ _)
    + P (m u v t) (m v s t) (m v w s) (m w r s) (hm' u v s t) (mul_comm _ _) (hm' v w r s)
    - P (m u v t) (m v s t) (m v r s) (m v w r) (hm' u v s t) (mul_comm _ _) (mul_comm _ _)
    - P (m u w t) (m u v w) (m w r t) (m r s t) (mul_comm _ _) rfl (hm' w r s t)
    + P (m u w t) (m u v w) (m w s t) (m w r s) (mul_comm _ _) rfl (mul_comm _ _)
    + P (m u w t) (m w r t) (m u v w) (m r s t) (hm' u w r t) (mul_comm _ _) rfl
    - P (m u w t) (m w r t) (m r s t) (m u v w) (hm' u w r t) (hm' w r s t) (mul_comm _ _)
    - P (m u w t) (m w s t) (m u v w) (m w r s) (hm' u w s t) (mul_comm _ _) rfl
    + P (m u w t) (m w s t) (m w r s) (m u v w) (hm' u w s t) (mul_comm _ _) (mul_comm _ _)
    + P (m u r t) (m u v r) (m v w r) (m r s t) (mul_comm _ _) (hm' u v w r) rfl
    - P (m u r t) (m u v r) (m r s t) (m v w r) (mul_comm _ _) rfl (mul_comm _ _)
    - P (m u r t) (m u w r) (m u v w) (m r s t) (mul_comm _ _) (mul_comm _ _) rfl
    + P (m u r t) (m u w r) (m r s t) (m u v w) (mul_comm _ _) rfl (mul_comm _ _)
    + P (m u r t) (m r s t) (m u v r) (m v w r) (hm' u r s t) (mul_comm _ _) (hm' u v w r)
    - P (m u r t) (m r s t) (m u w r) (m u v w) (hm' u r s t) (mul_comm _ _) (mul_comm _ _)
    - P (m u s t) (m u v s) (m v w s) (m w r s) (mul_comm _ _) (hm' u v w s) (hm' v w r s)
    + P (m u s t) (m u v s) (m v r s) (m v w r) (mul_comm _ _) (hm' u v r s) (mul_comm _ _)
    + P (m u s t) (m u w s) (m u v w) (m w r s) (mul_comm _ _) (mul_comm _ _) rfl
    - P (m u s t) (m u w s) (m w r s) (m u v w) (mul_comm _ _) (hm' u w r s) (mul_comm _ _)
    - P (m u s t) (m u r s) (m u v r) (m v w r) (mul_comm _ _) (mul_comm _ _) (hm' u v w r)
    + P (m u s t) (m u r s) (m u w r) (m u v w) (mul_comm _ _) (mul_comm _ _) (mul_comm _ _)
    - H (m u v w) (m w r t) (m r s t) (hm' w r s t)
    + H (m u v w) (m w s t) (m w r s) (mul_comm _ _)
    - K (m u v r) (m v w r) (m r s t) (hm' u v w r)
    + K (m u w r) (m u v w) (m r s t) (mul_comm _ _)
    - Q (m v w t) (m w r t) (m r s t) (hm' v w r t) (hm' w r s t)
    + Q (m v w t) (m w s t) (m w r s) (hm' v w s t) (mul_comm _ _)
    + Q (m v r t) (m v w r) (m r s t) (mul_comm _ _) rfl
    - Q (m v r t) (m r s t) (m v w r) (hm' v r s t) (mul_comm _ _)
    - Q (m v s t) (m v w s) (m w r s) (mul_comm _ _) (hm' v w r s)
    + Q (m v s t) (m v r s) (m v w r) (mul_comm _ _) (mul_comm _ _)
    + D.braided u v (m v w r) (m r s t)
    - S (m w r t) (m r s t) (hm' w r s t)
    + S (m w s t) (m w r s) (mul_comm _ _)
    - D.assoc u v w r (m r s t)

/-- The alternating sum of the loops of a 2-cochain on `V × Bool` over the four simplices of the
prism over `u, v, w, r`. -/
def prism (D : Frames V A N) (m : V × Bool → V × Bool → V × Bool → A) (u v w r : V) : N :=
  (D.comap Prod.fst).loop m (u, false) (u, true) (v, true) (w, true) (r, true) -
    (D.comap Prod.fst).loop m (u, false) (v, false) (v, true) (w, true) (r, true) +
    (D.comap Prod.fst).loop m (u, false) (v, false) (w, false) (w, true) (r, true) -
    (D.comap Prod.fst).loop m (u, false) (v, false) (w, false) (r, false) (r, true)

/-- The loops of the two ends of a 2-cocycle on `V × Bool` differ by the coboundary of its
prism. -/
theorem loop_sub_loop (D : Frames V A N) {m : V × Bool → V × Bool → V × Bool → A}
    (hm : ∀ u v w r, m u v w * m u w r = m v w r * m u v r) (u v w r s : V) :
    D.loop (fun u v w => m (u, true) (v, true) (w, true)) u v w r s -
        D.loop (fun u v w => m (u, false) (v, false) (w, false)) u v w r s =
      D.prism m v w r s - D.prism m u w r s + D.prism m u v r s - D.prism m u v w s +
        D.prism m u v w r := by
  have h := (D.comap Prod.fst).loop_cocycle hm
  change (D.comap Prod.fst).loop m (u, true) (v, true) (w, true) (r, true) (s, true) -
    (D.comap Prod.fst).loop m (u, false) (v, false) (w, false) (r, false) (s, false) = _
  simp only [prism]
  linear_combination (norm := abel)
    h (u, false) (u, true) (v, true) (w, true) (r, true) (s, true) -
      h (u, false) (v, false) (v, true) (w, true) (r, true) (s, true) +
      h (u, false) (v, false) (w, false) (w, true) (r, true) (s, true) -
      h (u, false) (v, false) (w, false) (r, false) (r, true) (s, true) +
      h (u, false) (v, false) (w, false) (r, false) (s, false) (s, true)

end Frames

end ComplementaryLemmas.PontryaginWhitehead
