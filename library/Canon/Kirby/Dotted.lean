/-
Oriented 4-manifolds presented by framed links with dotted components.
-/
import Canon.Kirby.Surgery
import Canon.Manifold.Orientation.Euclidean

/-!
# Framed links with dotted components

A 4-dimensional handlebody with one 0-handle and handles of index one and two is drawn in the
3-sphere `S³ = ∂B⁴` as a framed link some of whose components, an unlink, carry a dot: a
2-handle is attached to the 4-ball along each component without a dot, according to its
framing, and along each component with a dot a 2-handle is hollowed out, which amounts to
attaching a 1-handle: the component bounds a disc pushed into the ball, and an open
neighbourhood of this disc is removed.  A closed oriented 4-manifold has a handle decomposition
with one 0-handle, and it is determined by the union of its handles of index at most two: the
link presents the closed manifold as well.

Here the components with a dot are taken in a standard position.  In the coordinates
`(z, w) = (x₀ + i x₁, x₂ + i x₃)` of `ℝ⁴ = ℂ²` the flat discs `{w = a}` of the ball, for `a` in a
finite set `S` of the open unit disc, are disjoint, and their boundaries are round circles of the
sphere that form an unlink.  Removing the neighbourhoods `{‖w - a‖ < ε}` of these discs from the
ball leaves the hollow ball `Kirby.hollowBall S ε`.

## Main definitions

* `Kirby.hollowBall S ε`, `Kirby.hollowSphere S ε`: the 4-ball with the neighbourhoods of the
  flat discs removed, and its boundary.
* `Kirby.Trace.hollow t S ε`, `Kirby.Trace.hollowBoundary t S ε`: the trace of a family of
  attaching maps with the same neighbourhoods removed from its ball, and its boundary.
* `Kirby.IsDottedPresentation L d W o`: the oriented 4-manifold `(W, o)` is presented by the
  framed link `L` whose components in `d` carry a dot: it is the handlebody of the link, or it
  is closed and is this handlebody closed up by 3-handles and a 4-handle; the 0-handle and
  the 2-handles are smooth up to and along their attaching regions.
* `Kirby.IsLocalDiffeomorphWithinAt I g s p`: on the set `s` the map `g` is smooth at `p` up to the
  boundary, with bijective differential.
* `Kirby.IsSmoothCopy I C Y`: a closed set of a manifold is, up to the rounding of corners, a
  smooth copy of a set of `ℝ⁴`; this is asked of the union of the 3-handles and the 4-handle.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Kirby

/-- The second complex coordinate `w = x₂ + i x₃` of a point `(x₀, x₁, x₂, x₃)` of `ℝ⁴`. -/
def secondCoord (p : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨p 2, p 3⟩

/-- The finite set `S` of complex numbers and the radius `ε` are the centres and the radius of
pairwise disjoint closed discs that lie in the open unit disc of `ℂ`. -/
def IsDotConfiguration (S : Set ℂ) (ε : ℝ) : Prop :=
  S.Finite ∧ 0 < ε ∧ (∀ a ∈ S, ‖a‖ + ε < 1) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * ε < ‖a - b‖

/-- The hollow ball: the closed unit ball `B⁴` of `ℝ⁴ = ℂ²` without the open neighbourhoods
`{(z, w) | ‖w - a‖ < ε}`, `a ∈ S`, of the flat discs `{w = a}`. -/
def hollowBall (S : Set ℂ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | ‖p‖ ≤ 1 ∧ ∀ a ∈ S, ε ≤ ‖secondCoord p - a‖}

/-- The boundary of the hollow ball: its points on the unit sphere, and its points at the
distance `‖w - a‖ = ε` from one of the flat discs. -/
def hollowSphere (S : Set ℂ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | p ∈ hollowBall S ε ∧ (‖p‖ = 1 ∨ ∃ a ∈ S, ‖secondCoord p - a‖ = ε)}

namespace Trace

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The trace of the attaching maps `t`, hollowed out along the flat discs `{w = a}`, `a ∈ S`:
the points of the trace that are not points of the ball outside the hollow ball, so that the
ball `B⁴` of the trace is replaced by `Kirby.hollowBall S ε`. -/
def hollow (S : Set ℂ) (ε : ℝ) : Set (Trace t) :=
  {x | ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ball t p = x → (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε}

/-- The boundary of the hollowed trace: its points on the boundary of the trace, and the points
of its ball at the distance `‖w - a‖ = ε` from one of the flat discs. -/
def hollowBoundary (S : Set ℂ) (ε : ℝ) : Set (Trace t) :=
  hollow t S ε ∩ (surgeredSphere t ∪
    ball t '' {p | ∃ a ∈ S, ‖secondCoord (p : EuclideanSpace ℝ (Fin 4)) - a‖ = ε})

end Trace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The map `g` of a vector space into the manifold `W` is, on the set `s`, smooth at `p` and has
a bijective differential there.  At a point where `s` is a domain with smooth boundary and `g`
carries this boundary into the boundary of `W`, this says that `g` is a local diffeomorphism of
manifolds with boundary. -/
def IsLocalDiffeomorphWithinAt (I : ModelWithCorners ℝ E H) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {W : Type*} [TopologicalSpace W] [ChartedSpace H W] (g : V → W) (s : Set V)
    (p : V) : Prop :=
  ContMDiffWithinAt 𝓘(ℝ, V) I ∞ g s p ∧
    ∃ A : TangentSpace 𝓘(ℝ, V) p →L[ℝ] TangentSpace I (g p),
      HasMFDerivWithinAt 𝓘(ℝ, V) I g s p A ∧ Function.Bijective A

/-- Up to the rounding of corners, the closed set `C` of the manifold `W` is a smooth copy of the
set `Y` of `ℝ⁴`: a map `k` is smooth with bijective differential at every point of `Y`, boundary
included, and injective on `Y`; a smooth flow `θ` of `W` carries each of `C` and `k(Y)`, in every
positive time, into its interior; and `k(Y)` lies in `C`, which the flow carries into `k(Y)` in
some time.  So the boundaries of `C` and `k(Y)` are crossed inwards by the orbits of one flow, and
what lies between them is a collar. -/
def IsSmoothCopy (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
    (C : Set W) (Y : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∃ (k : EuclideanSpace ℝ (Fin 4) → W) (θ : ℝ → W → W),
    (∀ p ∈ Y, ContMDiffAt (𝓡 4) I ∞ k p) ∧
    (∀ p ∈ Y, Function.Bijective (mfderiv (𝓡 4) I k p)) ∧ Set.InjOn k Y ∧
    ContMDiff (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × W => θ q.1 q.2) ∧
    (∀ x, θ 0 x = x) ∧ (∀ s t x, θ (s + t) x = θ s (θ t x)) ∧
    (∀ t, 0 < t → Set.MapsTo (θ t) C (interior C)) ∧
    (∀ t, 0 < t → Set.MapsTo (θ t) (k '' Y) (interior (k '' Y))) ∧
    k '' Y ⊆ C ∧ ∃ t, Set.MapsTo (θ t) C (k '' Y)

/-- The oriented 4-manifold `(W, o)` is presented by the framed link `L` in the 3-sphere whose
components in the set `d` carry a dot: either `W` is the handlebody obtained from the 4-ball by
attaching a 2-handle `D² × D²` along each component without a dot, according to its framing,
and by hollowing out a 2-handle along each component with a dot; or `W` is closed and is
obtained from this handlebody by closing up with 3-handles and a 4-handle.

In detail, in the coordinates `(z, w) = (x₀ + i x₁, x₂ + i x₃)` of `ℝ⁴` there are a tube `T` of
the link, numbers `c i` and a radius `ε` with the following properties.  For a component `i`
with a dot the solid torus of the tube is `{x ∈ S³ | ‖w(x) - c i‖ ≤ ε}`, a neighbourhood of
the round circle `{w = c i}` of the sphere, which bounds the flat disc `{w = c i}` of the ball;
these discs `‖w - c i‖ ≤ ε` of `ℂ` are disjoint and lie in the open unit disc; and the
framing of the component is `0`.  For a component `i` without a dot the parallel
`t ↦ T i (t, 1)` of the tube has linking number with that component equal to its framing, and
a handle is attached by the map `(a, b) ↦ T i (arg a, b)` of `∂D² × D²`.  Let `X` be the
resulting trace `Kirby.Trace` of the components without a dot with the neighbourhoods
`{‖w - c i‖ < ε}` of the flat discs removed from its ball (`Kirby.Trace.hollow`): the
handlebody.  There is a closed topological copy `φ(X)` of `X` in `W` that is smooth inside each
handle.  The map `g` that sends a point of the hollow ball of `X`, the 0-handle, to the
corresponding point of `W` is smooth, and carries the standard orientation of `ℝ⁴` to the
orientation `o`, at every interior point of the hollow ball and at every point of its boundary
that goes to the interior of `W`.  For each component without a dot the map `η j` that sends a
point of its handle `D² × D²` to the corresponding point of `W` is smooth, with bijective
differential, at every interior point of `D² × D²` and at every point of its boundary that goes
to the interior of `W`.  So the attaching regions are glued smoothly: `g` and `η j` are local
diffeomorphisms there.  The manifold `W` is smooth.  Moreover one of the following holds.

* `φ(X)` is all of `W`, the boundary of the manifold `W` is the image of the boundary of `X`,
  and away from the corners the handles are smooth up to this boundary: `g` is a local
  diffeomorphism up to the boundary at every point of the hollow ball that is on no boundary
  torus of a solid torus of the tube, and `η j` at every point `(a, b)` of `D² × D²` with `‖a‖ < 1`
  or `‖b‖ < 1` (`Kirby.IsLocalDiffeomorphWithinAt`).  The manifold `W` is the handlebody, its
  corners rounded; these tori, one for each component, are all the corners.
* The manifold `W` has no boundary, and it is the union of `φ(X)` and of a closed topological
  copy `C = ψ(Y)` of a hollow ball `Y = Kirby.hollowBall S' ε'`, the ball without such
  neighbourhoods of finitely many other flat discs, and the two copies meet exactly in their
  boundaries; up to the rounding of corners `C` is a smooth copy of `Y` up to and on its boundary
  (`Kirby.IsSmoothCopy`).  Here `Y` is a boundary connected sum of copies of `S¹ × D³`, the union
  of the 3-handles and the 4-handle, and `W` is closed.

This is a relation between a link with dots and an oriented manifold, not a construction.  The
union of the handles of index at most two satisfies it, and so does this union closed up by
3-handles and a 4-handle.  In the closed case the handlebody lies in `W` as a smooth submanifold
of codimension zero with corners, and the closing piece `C` is the closure of its complement.
The corners of the two hollow balls need not fit together, so the diffeomorphism with `Y` is not
asked of `C` itself: a smooth copy of `Y`, corners included, lies in `C` and a flow of `W` crosses
both boundaries inwards, so after rounding corners `C` is diffeomorphic to `Y`.  In the first
case the corners of the handlebody, the boundary tori of the tube, go to the boundary of the
manifold with boundary `W`; only there are the maps asked to be continuous only, so the smooth
structure of `W` is that of the handlebody away from these tori and rounds them. -/
def IsDottedPresentation
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (d : Set (Fin n))
    (W : Type*) [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
    (o : Manifold.Orientation I W) : Prop :=
  IsManifold I ∞ W ∧
  ∃ (T : Knot.Tube L.toLink) (c : Fin n → ℂ) (ε : ℝ) (m : ℕ) (f : Fin m ↪ Fin n),
    IsDotConfiguration (c '' d) ε ∧ Set.range f = dᶜ ∧
    (∀ i ∈ d, L.framing i = 0 ∧ T i '' (Set.univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε}) ∧
    (∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
    ∃ (φ : Trace.hollow (fun j => attachingMap T (f j)) (c '' d) ε → W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W),
      Topology.IsClosedEmbedding φ ∧
      (∀ (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (x : Trace.hollow (fun j => attachingMap T (f j)) (c '' d) ε),
        (x : Trace fun j => attachingMap T (f j)) =
          Trace.ball (fun j => attachingMap T (f j)) p → g p = φ x) ∧
      (∀ p ∈ hollowBall (c '' d) ε, p ∈ interior (hollowBall (c '' d) ε) ∨ I.IsInteriorPoint (g p) →
        ContMDiffAt (𝓡 4) I ∞ g p) ∧
      (∀ p ∈ hollowBall (c '' d) ε, p ∈ interior (hollowBall (c '' d) ε) ∨ I.IsInteriorPoint (g p) →
        (Manifold.Orientation.euclidean 4).PreservesAt o g p) ∧
      (∀ (j : Fin m) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)
        (x : Trace.hollow (fun j => attachingMap T (f j)) (c '' d) ε),
        (x : Trace fun j => attachingMap T (f j)) =
          Trace.handle (fun j => attachingMap T (f j)) j q → η j ((q.1 : ℂ), (q.2 : ℂ)) = φ x) ∧
      (∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∨ I.IsInteriorPoint (η j q) →
          ContMDiffAt 𝓘(ℝ, ℂ × ℂ) I ∞ (η j) q) ∧
      (∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∨ I.IsInteriorPoint (η j q) →
          Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) I (η j) q)) ∧
      (Set.range φ = Set.univ ∧
          I.boundary W = φ '' {x | (x : Trace fun j => attachingMap T (f j)) ∈
            Trace.hollowBoundary (fun j => attachingMap T (f j)) (c '' d) ε} ∧
          (∀ p ∈ hollowBall (c '' d) ε,
            (∀ i, p ∉ Subtype.val '' (T i '' (Set.univ ×ˢ sphere (0 : ℂ) 1))) →
              IsLocalDiffeomorphWithinAt I g (hollowBall (c '' d) ε) p) ∧
          (∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
            ‖q.1‖ < 1 ∨ ‖q.2‖ < 1 →
              IsLocalDiffeomorphWithinAt I (η j) (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) q) ∨
        I.boundary W = ∅ ∧ ∃ (S' : Set ℂ) (ε' : ℝ) (ψ : hollowBall S' ε' → W),
          IsDotConfiguration S' ε' ∧
          Topology.IsClosedEmbedding ψ ∧ Set.range φ ∪ Set.range ψ = Set.univ ∧
          Set.range φ ∩ Set.range ψ = φ '' {x | (x : Trace fun j => attachingMap T (f j)) ∈
            Trace.hollowBoundary (fun j => attachingMap T (f j)) (c '' d) ε} ∧
          Set.range φ ∩ Set.range ψ =
            ψ '' {p | (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowSphere S' ε'} ∧
          IsSmoothCopy I (Set.range ψ) (hollowBall S' ε'))

end Kirby
