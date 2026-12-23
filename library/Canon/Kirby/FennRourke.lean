/-
The Fenn–Rourke move: surgery on an unknotted component with framing `±1`.
-/
import Canon.Kirby.FullTwist
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Manifold.Orientation.Sphere

/-!
# The Fenn–Rourke move

A Fenn–Rourke move removes from a framed link in the 3-sphere an unknotted component `K` with
framing `±1` by surgery on it: the strands of the other components that run through a disc
spanned by `K` receive a full twist, left-handed for the framing `1` and right-handed for the
framing `-1`, and the framing of a component changes by the square of its linking number with
`K`.  The inverse operation is a Fenn–Rourke move as well.

The 3-sphere is the unit sphere of `ℝ⁴`, read as `ℂ²` with `z₁ = y₀ + i y₁`, `z₂ = y₂ + i y₃`;
the full twists about the great circle `z₂ = 0` are `Kirby.fullTwist`.

## Main definitions

* `Kirby.IsFennRourkeBlowDown L L'`: the framed link `L'` arises from the framed link `L` by
  surgery on an unknotted component with framing `±1`.
* `Kirby.IsFennRourkeMove L L'`: one of the two framed links arises from the other in this way.
* `Kirby.FennRourkeEquivalent L L'`: the two framed links are related by a sequence of isotopies
  and Fenn–Rourke moves.
-/

open scoped Manifold ContDiff

namespace Kirby

variable {m n : ℕ}

/-- Surgery on an unknotted component with framing `±1`: the framed link `L'` in the 3-sphere is
obtained from the framed link `L` by removing its component `k`, whose framing is `ε = ±1`, and
twisting the other components.  An orientation-preserving diffeomorphism `ψ` of the sphere puts
the component `k` on the great circle `t ↦ (cos t, sin t, 0, 0)`, so that this component is
unknotted; the other components of `L`, moved by `ψ`, then undergo `-ε` full twists about this
great circle (`Kirby.fullTwist`) and become the components of `L'`, the injection `ι` saying which
component of `L` becomes which component of `L'`.  The framing of a component decreases by `ε`
times the square of its linking number with the component `k`. -/
def IsFennRourkeBlowDown
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (k : Fin m) (ι : Fin n ↪ Fin m)
    (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    Set.range ι = {k}ᶜ ∧ (L.framing k = 1 ∨ L.framing k = -1) ∧
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ ∧
    (∀ t : ℝ, (ψ (L.toLink k t) : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) ∧
    ∀ i : Fin n,
      (∀ t : ℝ, (L'.toLink i t : EuclideanSpace ℝ (Fin 4)) =
        fullTwist (-L.framing k) (ψ (L.toLink (ι i) t))) ∧
      L'.framing i = L.framing (ι i) - L.framing k * L.toLink.sphereLinkingNumber (ι i) k ^ 2

/-- A Fenn–Rourke move between two framed links in the 3-sphere: one of them is obtained from the
other by surgery on an unknotted component with framing `±1` (`Kirby.IsFennRourkeBlowDown`).  So
either `L'` is `L` with such a component removed and the strands through a disc spanned by it
twisted once, or, for the inverse operation, `L` is obtained from `L'` in this way.  The link
after the surgery is taken in one position, the twisted image of the other components once the
removed component lies on the great circle; a framed link isotopic to it is reached by an
isotopy, which is a separate step of the sequences of `Kirby.FennRourkeEquivalent`.

See more: habiro-unified-wrt p.35
See more: lyubashenko-invariants-mcg p.52
Convention: surgery on a component with framing `ε = ±1` gives `-ε` full twists (left-handed for `ε = 1`) and lowers the framing of a component by `ε` times the square of its linking number with the removed one; the sphere is oriented as the boundary of the unit ball of `ℝ⁴`. -/
def IsFennRourkeMove
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  IsFennRourkeBlowDown L L' ∨ IsFennRourkeBlowDown L' L

/-- Two framed links in the 3-sphere, with any numbers of components, are related by a sequence
of isotopies and Fenn–Rourke moves: there is a finite chain of framed links from `L` to `L'` in
which each link is isotopic to the next one as a framed link (`Knot.IntFramedLink.IsotopicB`) or is
related to it by a Fenn–Rourke move (`Kirby.IsFennRourkeMove`).

See more: habiro-unified-wrt p.34
See more: habiro-unified-wrt p.35
Convention: a sequence is a finite chain, possibly of length zero, through framed links with any numbers of components, that is, the reflexive transitive closure; isotopies of framed links are steps of the chain. -/
def FennRourkeEquivalent
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  Relation.ReflTransGen
    (fun a b : Σ k, Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k =>
      a.2.IsotopicB b.2 ∨ IsFennRourkeMove a.2 b.2) ⟨m, L⟩ ⟨n, L'⟩

end Kirby
