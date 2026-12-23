/-
Framed oriented links in oriented 3-spheres and link cobordisms between them.
-/
import Canon.Bordism.Gluing
import Canon.FoamCategories.Ball.OrientedSurface
import Canon.Lasagna.Filling
import Canon.Published2.AmbientIsotopy.Supported
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Links in 3-spheres and their cobordisms

A 3-sphere is an oriented smooth 3-manifold that is diffeomorphic to `S³`; no diffeomorphism is
chosen.  A cobordism between links in two 3-spheres is an oriented surface in an oriented
4-manifold that is diffeomorphic to `S³ × [0, 1]` and has the two 3-spheres as its ends, with a
framing.

## Main definitions

* `FurtherTheorems.LinksInSpheres.LinkInSphere`: framed oriented links in oriented 3-spheres.
* `FurtherTheorems.LinksInSpheres.OrientedCobordism X Y`: oriented link cobordisms from `X` to `Y`,
  without a framing.
* `FurtherTheorems.LinksInSpheres.Cobordism X Y`: framed oriented link cobordisms from `X` to `Y`.
* `FurtherTheorems.LinksInSpheres.Cobordism.Equiv C C'`: isotopy relative to the boundary.
* `FurtherTheorems.LinksInSpheres.Cobordism.IsGluing C₁ C₂ C`: `C` is glued from `C₁` and `C₂`.
-/

open scoped Manifold ContDiff
open BordismB FoamCat Lasagna Published2

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- A framed oriented link in an oriented 3-sphere: an oriented smooth 3-manifold `S` that is
diffeomorphic to the unit sphere of `ℝ⁴`, with a framed oriented link in `S`.  Only the existence of
a diffeomorphism is required; none is part of the data.

See more: mww-invariants-4-manifolds p.22
See more: mww-invariants-4-manifolds p.11
Convention: the links are framed and oriented, as the links of `ℝ³` on p.11. -/
structure LinkInSphere where
  /-- The oriented 3-manifold. -/
  sphere : ClosedOrientedManifold 3
  /-- It is diffeomorphic to the 3-sphere. -/
  isSphere' : Nonempty
    (sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  /-- The link. -/
  link : OrientedFramedLink (𝓡 3) sphere.carrier

section Surfaces

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {W W' : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [TopologicalSpace W'] [ChartedSpace H' W']
  [IsManifold I' ∞ W']

/-- The positive bases of the tangent planes of the surface `F`, carried by the differential of
`f`. -/
def mapFrames (f : W → W') (F : OrientedSurface I W) :
    Set (TangentBundle I' W' × TangentBundle I' W') :=
  Prod.map (tangentMap I I' f) (tangentMap I I' f) '' F.frames

/-- The vectors `N` are a framing of the surface `F`: those of a smooth field along `F` that is
nowhere tangent to it. -/
def IsFraming [T2Space W] (F : OrientedSurface I W) (N : Set (TangentBundle I W)) : Prop :=
  ∃ S : Surface I W, S.carrier = F.carrier ∧ S.boundary = F.boundary ∧ S.frames = F.frames ∧
    S.normal = N

end Surfaces

section Ends

variable {S W : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [IsManifold (𝓡 3) ∞ S] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]
  [IsManifold (𝓡∂ (3 + 1)) ∞ W] (K : OrientedFramedLink (𝓡 3) S)
  (c : EuclideanHalfSpace 1 × S → W)

/-- Near the end `S` of a 4-manifold with collar `c` the surface `F` is the product of the half line
with the link `K` of this end, and (`s` times the direction into the manifold, direction of the
link) is a positive basis of its tangent planes there. -/
def IsProductNearEnd (s : ℝ) (F : OrientedSurface (𝓡∂ (3 + 1)) W) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : EuclideanHalfSpace 1, t.1 0 < ε →
    (∀ x, c (t, x) ∈ F.carrier ↔ x ∈ K.carrier) ∧
    ∀ v ∈ K.tangents,
      (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c
          ⟨(t, v.proj), (EuclideanSpace.single (0 : Fin 1) s, (0 : EuclideanSpace ℝ (Fin 3)))⟩,
        tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c
          ⟨(t, v.proj), ((0 : EuclideanSpace ℝ (Fin 1)), v.2)⟩) ∈ F.frames

/-- Near the end `S` of a 4-manifold with collar `c` the framing `N` is the product of the half line
with the framing of the link `K` of this end. -/
def IsFramedNearEnd (N : Set (TangentBundle (𝓡∂ (3 + 1)) W)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : EuclideanHalfSpace 1, t.1 0 < ε → ∀ v ∈ K.framing,
    tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c
      ⟨(t, v.proj), ((0 : EuclideanSpace ℝ (Fin 1)), v.2)⟩ ∈ N

end Ends

/-- An oriented link cobordism from `X` to `Y`, without a framing: an oriented smooth 4-manifold,
diffeomorphic to `S³ × [0, 1]`, that leads from the 3-sphere of `X` to that of `Y`, with a compact
oriented surface in it that meets the boundary of the 4-manifold in the two links.

* The two ends of the 4-manifold come with collars, so that cobordisms can be glued.
* Near the two ends the surface is the product of the half line and the link, in these collars.
* The boundary of the surface, oriented with the outward normal first, is the link of `X` reversed
  together with the link of `Y`.

The surface may have any number of components, also closed ones.

See more: mww-invariants-4-manifolds p.3
See more: mww-invariants-4-manifolds p.11
Convention: the surface is a product near the boundary, in collars that belong to the 4-manifold, which is only known to be diffeomorphic to `S³ × [0, 1]`; outward normal first, its boundary is the link of `Y` minus that of `X`. -/
structure OrientedCobordism (X Y : LinkInSphere) where
  /-- The oriented 4-manifold, with collars of its two ends. -/
  space : BordismB X.sphere Y.sphere
  /-- It is diffeomorphic to `S³ × [0, 1]`. -/
  isProduct' : Nonempty (space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯
    (Set.Icc (0 : ℝ) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  /-- The surface. -/
  surface : OrientedSurface (𝓡∂ (3 + 1)) space.carrier
  /-- Its boundary points are its points in the boundary of the 4-manifold. -/
  boundary_surface' : surface.boundary = surface.carrier ∩ (𝓡∂ (3 + 1)).boundary space.carrier
  /-- Near the incoming end it is the product over the link of `X`. -/
  incoming' : IsProductNearEnd X.link space.inCollar 1 surface
  /-- Near the outgoing end it is the product over the link of `Y`. -/
  outgoing' : IsProductNearEnd Y.link space.outCollar (-1) surface

/-- A link cobordism from `X` to `Y`: an oriented link cobordism, in an oriented 4-manifold that is
diffeomorphic to `S³ × [0, 1]`, with a framing of its surface.  The framing is a field along the
surface that is nowhere tangent to it.  Near the two ends it is the product of the half line and the
framing of the link.

See more: mww-invariants-4-manifolds p.22
See more: mww-invariants-4-manifolds p.19
See more: mww-invariants-4-manifolds p.11
Convention: all cobordisms are framed, as from p.19 on; the surface and its framing are products near the boundary, in collars that belong to the 4-manifold; outward normal first, the boundary of the surface is the link of `Y` minus that of `X`. -/
structure Cobordism (X Y : LinkInSphere) extends OrientedCobordism X Y where
  /-- The framing of the surface. -/
  framing : Set (TangentBundle (𝓡∂ (3 + 1)) space.carrier)
  /-- It is a framing, and near the ends it is that of the links. -/
  isFraming' : IsFraming surface framing ∧ IsFramedNearEnd X.link space.inCollar framing ∧
    IsFramedNearEnd Y.link space.outCollar framing

variable {X Y Z : LinkInSphere}

/-- The cobordism `C` is glued from `C₁` and `C₂` by the maps `j₁` and `j₂`, along the 3-sphere of
`Y`: its 4-manifold is glued from theirs, and its surface is the union of theirs, with their
orientations. -/
def OrientedCobordism.IsGluingBy (C₁ : OrientedCobordism X Y) (C₂ : OrientedCobordism Y Z)
    (C : OrientedCobordism X Z) (j₁ : C₁.space.carrier → C.space.carrier)
    (j₂ : C₂.space.carrier → C.space.carrier) : Prop :=
  BordismB.IsGluing C₁.space C₂.space C.space j₁ j₂ ∧
    C.surface.carrier = j₁ '' C₁.surface.carrier ∪ j₂ '' C₂.surface.carrier ∧
    C.surface.frames = mapFrames j₁ C₁.surface ∪ mapFrames j₂ C₂.surface

namespace Cobordism

/-- The cobordisms `C` and `C'` from `X` to `Y` are isotopic relative to the boundary: they have the
same 4-manifold, and an ambient isotopy of it that does not move the points near the boundary
carries the surface of `C` to that of `C'`, with its orientation and its framing.

See more: mww-invariants-4-manifolds p.22
See more: mww-invariants-4-manifolds p.21
Convention: the isotopy is ambient and fixes a neighbourhood of the boundary, as the surfaces are products there; diffeomorphisms that are the identity near the ends but not isotopic to the identity do not count here, while `LinkHomology` identifies cobordisms along them. -/
def Equiv (C C' : Cobordism X Y) : Prop :=
  ∃ F : AmbientIsotopy (𝓡∂ (3 + 1)) C.space.carrier,
    F.FixesNear ((𝓡∂ (3 + 1)).boundary C.space.carrier) ∧ ∃ S hb hi ho hN,
      C' = { C with
        surface := S
        boundary_surface' := hb
        incoming' := hi
        outgoing' := ho
        framing := tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (F.stage 1) '' C.framing
        isFraming' := hN } ∧
      F.stage 1 '' C.surface.carrier = S.carrier ∧ mapFrames (F.stage 1) C.surface = S.frames

/-- The cobordism `C` is glued from `C₁` and `C₂` along the 3-sphere of `Y`: its 4-manifold is glued
from theirs, and its surface is the union of theirs, with their orientations and their framings. -/
def IsGluing (C₁ : Cobordism X Y) (C₂ : Cobordism Y Z) (C : Cobordism X Z) : Prop :=
  ∃ (j₁ : C₁.space.carrier → C.space.carrier) (j₂ : C₂.space.carrier → C.space.carrier),
    C₁.IsGluingBy C₂.toOrientedCobordism C.toOrientedCobordism j₁ j₂ ∧
    C.framing = tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ '' C₁.framing ∪
      tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ '' C₂.framing

end Cobordism

end FurtherTheorems.LinksInSpheres

end
