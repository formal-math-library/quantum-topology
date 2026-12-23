/-
The second Kirby move: the handle slide of one component of a framed link over another.
-/
import Canon.Kirby.BandSum
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber

/-!
# The second Kirby move: handle slides

The second move of the Kirby calculus, the band move or handle slide, replaces a component `L_i`
of a framed link in the 3-sphere by a band sum of `L_i` with a parallel copy of another component
`L_j`: the push-off of `L_j` along its framing.  All other components are kept, and the framing
of the new component is `n_i + n_j + 2 lk(L_i, L_j)`, where the two components are oriented so
that the band sum respects both orientations.  Surgery on the two framed links gives the same
3-manifold.

## Main definitions

* `Kirby.Codirected K K'`: the knot `K` runs in the direction of the knot `K'` wherever the two
  meet.
* `Kirby.IsHandleSlideAt e i j L L'`: the framed link `L'` arises from the framed link `L` by
  sliding the component `i` over the component `j`, the components being matched by `e`.
* `Kirby.IsHandleSlide L L'`: the framed link `L'` arises from the framed link `L` by sliding one
  component over another.
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

section Codirected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The knot `K` runs in the direction of the knot `K'` wherever the two meet: at every common
point `K(s) = K'(t)` the velocity of `K` at `s` is a positive multiple of the velocity of `K'` at
`t`.  For a knot `K` that follows `K'` along an arc this says that it follows it with the
orientation of `K'`. -/
def Codirected (K K' : Knot.Link I M 1) : Prop :=
  ∀ s t : ℝ, K 0 s = K' 0 t →
    ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) I (K 0) s (1 : ℝ) = c • mfderiv 𝓘(ℝ, ℝ) I (K' 0) t (1 : ℝ)

end Codirected

variable {m n : ℕ}

/-- The framed link `L'` in the 3-sphere arises from the framed link `L` by sliding the component
`L_i` over another component `L_j`, the components being matched by `e`: the band move, or handle
slide, of the Kirby calculus with its data named.

Every component of `L` other than `L_i` is kept in `L'` with its parametrization and its framing.
The components of `L` are reoriented by `ε`, and `T` is a tube of the reoriented link whose
parallel `L̃_j = T.parallel j` has linking number `n_j` with `L_j`: the push-off of `L_j` along
its framing.  The map `b` is a band from `L_i` to `L̃_j`, meeting them only in its two opposite
edges, that meets no other component of `L` and stays outside the open solid torus
`T_j (S¹ × {‖w‖ < 1})` around `L_j`: it does not pass between `L_j` and its push-off.  The
component of `L'` matched with `L_i` is a band sum of `L_i` and `L̃_j` along `b`
(`Kirby.IsBandSum`) that runs along both in their directions (`Kirby.Codirected`), and its
framing is `n_i + n_j + 2 lk(L_i, L_j)`, the linking number of the reoriented components.

See more: gompf-scharlemann-thompson-property-2r p.3
See more: lyubashenko-invariants-mcg p.52
Convention: the parallel is the push-off along the framing given by a tube of the link; the band misses the rest of the link and the open solid torus of the tube around `L_j`; the sign in `n_i + n_j ± 2 lk` is absorbed by reorienting the components so that the band sum respects both orientations. -/
def IsHandleSlideAt (e : Fin m ≃ Fin n) (i j : Fin m)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  i ≠ j ∧
    (∀ k, k ≠ i → L'.toLink (e k) = L.toLink k ∧ L'.framing (e k) = L.framing k) ∧
    ∃ (ε : Fin m → Bool) (T : Knot.Tube (L.toLink.reorient ε))
      (b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (T.corePair j).sphereLinkingNumber 0 1 = L.framing j ∧
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ Set.range (L.toLink k)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b p ∉ T j '' (Set.univ ×ˢ ball (0 : ℂ) 1)) ∧
      IsBandSum b ((L.toLink.reorient ε).component i) (T.parallel j)
        (L'.toLink.component (e i)) ∧
      Codirected (L'.toLink.component (e i)) ((L.toLink.reorient ε).component i) ∧
      Codirected (L'.toLink.component (e i)) (T.parallel j) ∧
      L'.framing (e i) =
        L.framing i + L.framing j + 2 * (L.toLink.reorient ε).sphereLinkingNumber i j

/-- The second Kirby move, the band move or handle slide: the framed link `L'` in the 3-sphere is
obtained from the framed link `L` by sliding one component over another.  That is, for some
matching `e` of the components of `L` with those of `L'` and some pair of different components
`L_i`, `L_j` of `L`, the link `L'` arises by replacing `L_i` by a band sum of `L_i` with the
push-off of `L_j` along its framing, all other components being kept
(`Kirby.IsHandleSlideAt`).

See more: lyubashenko-invariants-mcg p.52
Convention: the relation is stated for framed links with `m` and `n` components and can hold only if `m = n`; the new link may carry any labelling of its components. -/
def IsHandleSlide (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (e : Fin m ≃ Fin n) (i j : Fin m), IsHandleSlideAt e i j L L'

end Kirby
