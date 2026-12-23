/-
The Fenn–Rourke move in both directions, as one relation between framed links.
-/
import Canon.Kirby.FennRourke

/-!
# The Fenn–Rourke move on a framed link

A Fenn–Rourke move on a framed link in the 3-sphere either performs surgery on an unknotted
component with framing `ε = ±1`, which deletes the component and twists the strands through a
disc spanned by it, or it undoes such a surgery, which adds an unknotted component with framing
`±1` around some strands and twists them the other way.

## Main definitions

* `FennRourke.IsRemoval L L'`: the framed link `L'` arises from the framed link `L` by surgery on
  an unknotted component with framing `±1`.
* `FennRourke.IsMove L L'`: the framed link `L'` arises from the framed link `L` by such a
  surgery or by the reverse operation.
-/

open scoped Manifold ContDiff

namespace FennRourke

variable {m n : ℕ}

/-- The framed link `L'` in the 3-sphere arises from the framed link `L` by surgery on an
unknotted component with framing `ε = ±1`: the component `k` of `L` has framing `ε`, and an
orientation-preserving diffeomorphism `ψ` of the sphere puts it on the great circle
`t ↦ (cos t, sin t, 0, 0)`, so that it is unknotted; the components of `L'` are the other
components of `L`, the injection `ι` saying which is which, moved by `ψ` and then given `-ε` full
twists about this great circle (`Kirby.fullTwist`); and the framing of each of them has been
lowered by `ε` times the square of its linking number with the component `k`. -/
def IsRemoval (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (k : Fin m) (ι : Fin n ↪ Fin m)
    (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    Set.range ι = {k}ᶜ ∧ (L.framing k = 1 ∨ L.framing k = -1) ∧
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ ∧
    (∀ t : ℝ, (ψ (L.toLink k t) : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) ∧
    ∀ i : Fin n,
      (∀ t : ℝ, (L'.toLink i t : EuclideanSpace ℝ (Fin 4)) =
        Kirby.fullTwist (-L.framing k) (ψ (L.toLink (ι i) t))) ∧
      L'.framing i = L.framing (ι i) - L.framing k * L.toLink.sphereLinkingNumber (ι i) k ^ 2

/-- The framed link `L'` in the 3-sphere arises from the framed link `L` by a Fenn–Rourke move.
There are two cases.

* Removal: a component `K` of `L` is unknotted and has framing `ε = ±1`, and `L'` is `L` without
  `K`, the strands of the other components through a disc spanned by `K` having received a full
  twist of sign `-ε`, so that a component with framing `n_i` gets the framing
  `n_i - ε lk(L_i, K)²` (`FennRourke.IsRemoval L L'`).
* Insertion: the same with the two links exchanged, so that `L'` has one more component than
  `L`, unknotted and with framing `ε = ±1`, the strands of `L` through a disc spanned by it have
  received a full twist of sign `ε`, and a framing `n_i` has become `n_i + ε lk(L_i, K)²`.

This is the relation `Kirby.IsFennRourkeMove`.

See more: habiro-unified-wrt p.35
See more: habiro-le-unified-simple-lie p.22
See more: habiro-unified-wrt p.35
Convention: the link after a removal is taken in one position, the twisted image of the other components once the removed component lies on a fixed great circle, and an isotopy to another position is a separate step; the sphere is oriented as the boundary of the unit ball of `ℝ⁴`. -/
def IsMove (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  IsRemoval L L' ∨ IsRemoval L' L

end FennRourke
