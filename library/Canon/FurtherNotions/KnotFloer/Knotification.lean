/-
The knot that an oriented link gives in a connected sum with copies of `S² × S¹`.
-/
import Canon.Knot.Basic
import Canon.Manifold.Surgery

/-!
# The knot of a link

Let `L` be an oriented link with `n` components in an oriented three-manifold `Y`.  A one-handle
with its feet on two components of `L`, and a band inside the handle, join these components to one.
After `n - 1` such steps there is one oriented knot `κ(L)`, in the connected sum of `Y` with `n - 1`
copies of `S² × S¹`.  Invariants of null-homologous knots, such as knot Floer homology, become
invariants of links in this way.

## Main definitions

* `FurtherNotions.KnotFloer.JoinsComponents o L o' L'`: one step, from `L` to `L'`.
* `FurtherNotions.KnotFloer.IsKnotification o' K' o L`: the knot `K'` in the manifold oriented by `o'`
  is `κ(L)`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherNotions.KnotFloer

universe u

/-- The framed zero-sphere `S` lies on two components of the link `L`, on `L (a u)` for the ball
`S(u, ·)`: the link meets the ball exactly in the diameter along the first axis, and it runs through
the centre in the direction of this axis if `u = 1`, against it if `u = -1`. -/
def JoinsComponents.IsOnLink {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (S : Manifold.FramedSphere.Embedding o 0 3) {l : ℕ}
    (L : Knot.Link (𝓡 3) Y l) : Prop :=
  ∃ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → Fin l, Function.Injective a ∧ ∀ u,
    (∀ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, S.toFun (u, w) ∈ L.carrier ↔
      (w : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ (w : EuclideanSpace ℝ (Fin 3)) 2 = 0) ∧
    ∃ s : ℝ, S.toFun (u, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = L (a u) s ∧
      ∀ᶠ t in 𝓝[>] s, ∃ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        S.toFun (u, w) = L (a u) t ∧
          0 < (u : EuclideanSpace ℝ (Fin 1)) 0 * (w : EuclideanSpace ℝ (Fin 3)) 0

/-- The link `L'` in `Y'` is the link `L` in `Y` with two components joined *through* the one-handle
that is glued along the framed zero-sphere `S` and has the belt sphere `B`.  The map `i` leads from
`Y'` without `B` to `Y` without the centres of the balls.  Off `B` it carries `L'` to `L`, with its
direction, and `L'` is closed up at `B`. -/
def JoinsComponents.Through {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
    [IsManifold (𝓡 3) ∞ Y'] {l : ℕ} {o : Manifold.Orientation (𝓡 3) Y}
    (S : Manifold.FramedSphere.Embedding o 0 3) (i : Y' → Y) (B : Set Y')
    (L : Knot.Link (𝓡 3) Y (l + 1)) (o' : Manifold.Orientation (𝓡 3) Y')
    (L' : Knot.Link (𝓡 3) Y' l) : Prop :=
  JoinsComponents.IsOnLink S L ∧ S.IsBeltSphere i B ∧
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ i Bᶜ ∧ InjOn i Bᶜ ∧ (∀ y ∈ Bᶜ, o'.PreservesAt o i y) ∧
    i '' Bᶜ = S.coreᶜ ∧ L'.carrier = closure (i ⁻¹' L.carrier \ B) ∧
    ∀ c s, L' c s ∉ B → ∃ (a : Fin (l + 1)) (φ : ℝ → ℝ),
      0 < deriv φ s ∧ ∀ᶠ t in 𝓝 s, i (L' c t) = L a (φ t)

/-- The oriented link `L'` in `Y'` is the oriented link `L` in `Y` with *two components joined*
through a one-handle.

The handle is attached to `Y` along two balls about points of two components, in each of which `L`
is a diameter.  So `Y'` without the belt sphere `B` of the handle is `Y` without the centres of the
balls, by the map `i`, with the orientations, and the spheres about the two centres meet at `B`, as
in surgery along a framed zero-sphere.  Off `B` the link `L'` is `L`, with its direction, and it is
closed up at `B`.  Thus `L'` runs through the handle twice, in opposite directions, along two
opposite edges of a band, and the two components have become one:
`FurtherNotions.KnotFloer.JoinsComponents.Through.exists_isOrientedBand`.  If `Y` is compact and
connected, then `Y'` is its connected sum with `S² × S¹`:
`FurtherNotions.KnotFloer.JoinsComponents.isConnectedSum`.  Two ways to join the same two components
differ by an oriented diffeomorphism: `FurtherNotions.KnotFloer.joinsComponents_unique`.  Such steps,
one after another, amount to attaching all handles at once, at pairs of points of the first link
that connect its components: `FurtherNotions.KnotFloer.isKnotification_iff_exists_handles`.

See more: ozsvath-szabo-knot-invariants p.6
Convention: the one-handle is glued as in `Manifold.FramedSphere.Embedding.IsSurgery`, and the band is the strip between the two edges through the handle; a relation, the result being unique up to diffeomorphism. -/
def JoinsComponents {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
    [IsManifold (𝓡 3) ∞ Y'] {l : ℕ} (o : Manifold.Orientation (𝓡 3) Y)
    (L : Knot.Link (𝓡 3) Y (l + 1)) (o' : Manifold.Orientation (𝓡 3) Y')
    (L' : Knot.Link (𝓡 3) Y' l) : Prop :=
  ∃ (S : Manifold.FramedSphere.Embedding o 0 3) (i : Y' → Y) (B : Set Y'),
    JoinsComponents.Through S i B L o' L'

/-- The oriented knot `K'` in the three-manifold `Y'` is the *knot `κ(L)`* of the oriented link `L`
in the three-manifold `Y`: joining two components through a one-handle, time after time, leads from
`L` to `K'`.  A knot is its own `κ`.  If `L` has `n` components and its manifold is compact and
connected, then `Y'` is the connected sum of that manifold with `n - 1` copies of `S² × S¹`:
`FurtherNotions.KnotFloer.IsKnotification.exists_isConnectedSum`.  Every link has a knot `κ(L)`
(`FurtherNotions.KnotFloer.exists_knotification`), and isotopic links of a closed three-manifold have
the same one, up to an oriented diffeomorphism
(`FurtherNotions.KnotFloer.isKnotification_unique_of_equivalent`).  Equally, all handles are attached at
once, at pairs of points of `L` such that `L` with the points of each pair identified is connected:
`FurtherNotions.KnotFloer.isKnotification_iff_exists_handles`.

A link with at least one component in a closed three-manifold has such a knot
(`exists_isKnotification`), and it is unique up to a diffeomorphism which preserves the orientation
of the manifold and the direction of the knot (`IsKnotification.exists_diffeomorph`).

See more: ozsvath-szabo-knot-invariants p.6 ; ozsvath-szabo-knot-invariants p.15
Convention: the handles are attached one after another, each at any two components of the link reached so far, which covers all choices of points on `L`; a relation: that `κ(L)` exists and is unique up to diffeomorphism is a theorem (Proposition 2.1). -/
inductive IsKnotification {Y' : Type u} [TopologicalSpace Y'] [T2Space Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    (o' : Manifold.Orientation (𝓡 3) Y') (K' : Knot.Link (𝓡 3) Y' 1) :
    ∀ {l : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y],
      Manifold.Orientation (𝓡 3) Y → Knot.Link (𝓡 3) Y l → Prop
  /-- A knot is its own `κ`. -/
  | knot : IsKnotification o' K' o' K'
  /-- The knot of a link is the knot of the link with two components joined. -/
  | join {l : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      {o : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y (l + 1)}
      {Y₁ : Type u} [TopologicalSpace Y₁] [T2Space Y₁]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
      {o₁ : Manifold.Orientation (𝓡 3) Y₁} {L₁ : Knot.Link (𝓡 3) Y₁ l}
      (h : JoinsComponents o L o₁ L₁) (h₁ : IsKnotification o' K' o₁ L₁) :
      IsKnotification o' K' o L

end FurtherNotions.KnotFloer
