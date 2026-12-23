/-
Disjoint unions of bordered fields.
-/
import Canon.ChernSimons.Classical.BorderedField
import Canon.Lemmas.FurtherNotions.ChernSimons.UnionCircles

/-!
# Disjoint unions of bordered fields

A bordered field is the disjoint union of two others when its surface falls into two open and
closed parts over which it is isomorphic to the one and to the other.

## Main definitions

* `FurtherTheory.BorderedField.DisjointUnion`: the data of such a decomposition.
* `FurtherTheory.BorderedField.DisjointUnion.reverse`: the same over the surfaces with the opposite
  orientations.
-/

open Set TopologicalSpace ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The bordered field `W` as the disjoint union `(Y₁ ⊔ Y₂; A₁ ⊔ A₂, s₁ ⊔ s₂)` of `W₁` and `W₂`: its
surface consists of two disjoint open and closed parts, orientation-preserving diffeomorphisms take
`Y₁` and `Y₂` onto them, bundle maps over these pull its connection back to `A₁` and `A₂`, and its
boundary is `∂Y₁ ⊔ ∂Y₂` with the section `s₁ ⊔ s₂`.

See more: freed-classical-chern-simons p.28
See more: freed-quinn-finite-gauge-group p.15
Convention: a disjoint union is given with its identifications, so that every field isomorphic to one is one. -/
structure DisjointUnion (W₁ W₂ W : BorderedField I G) where
  /-- The first part of the surface. -/
  leftPart : Clopens W.carrier
  /-- The second part of the surface. -/
  rightPart : Clopens W.carrier
  /-- Every point lies in exactly one part. -/
  isCompl : IsCompl leftPart rightPart
  /-- The diffeomorphism of the first surface onto the first part. -/
  left : W₁.carrier ≃ₘ⟮W₁.IY, W.IY⟯ leftPart.toOpens
  /-- The diffeomorphism of the second surface onto the second part. -/
  right : W₂.carrier ≃ₘ⟮W₂.IY, W.IY⟯ rightPart.toOpens
  /-- The first diffeomorphism preserves orientation. -/
  preserves_left : W₁.orientation.Preserves W.orientation fun x => left x
  /-- The second diffeomorphism preserves orientation. -/
  preserves_right : W₂.orientation.Preserves W.orientation fun x => right x
  /-- The bundle map over the first diffeomorphism. -/
  mapLeft : W₁.bundle.E → W.bundle.E
  /-- The bundle map over the second diffeomorphism. -/
  mapRight : W₂.bundle.E → W.bundle.E
  /-- The first pulls the connection back. -/
  mapLeft_mem : mapLeft ∈ PrincipalBundle.connectionMaps W.connection W₁.connection
  /-- The second pulls the connection back. -/
  mapRight_mem : mapRight ∈ PrincipalBundle.connectionMaps W.connection W₂.connection
  /-- The first covers the first diffeomorphism. -/
  proj_mapLeft : ∀ q, W.bundle.proj (mapLeft q) = left (W₁.bundle.proj q)
  /-- The second covers the second diffeomorphism. -/
  proj_mapRight : ∀ q, W.bundle.proj (mapRight q) = right (W₂.bundle.proj q)
  /-- The sections over the two boundaries make up the section over the boundary of the union. -/
  image_boundarySection :
    mapLeft '' range W₁.boundarySection ∪ mapRight '' range W₂.boundarySection =
      range W.boundarySection
  /-- The boundary of the union is the disjoint union of the two boundaries, and its section is the
  first section over the one and the second over the other; this follows from the fields above. -/
  exists_circles : ∃ Φ : (W₁.circles.carrier ⊕ W₂.circles.carrier) ≃ₘ⟮𝓡 1, 𝓡 1⟯ W.circles.carrier,
    (W₁.circles.orientation.sum W₂.circles.orientation).Preserves W.circles.orientation Φ ∧
      W.boundarySection ∘ Φ =
        Sum.elim (mapLeft ∘ W₁.boundarySection) (mapRight ∘ W₂.boundarySection) :=
    FurtherNotions.exists_circles_sum isCompl.disjoint preserves_left preserves_right proj_mapLeft
      proj_mapRight image_boundarySection

/-- A disjoint union is one of the fields over the surfaces with the opposite orientations too. -/
@[reducible] def DisjointUnion.reverse {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) :
    DisjointUnion W₁.reverse W₂.reverse W.reverse :=
  { leftPart := u.leftPart
    rightPart := u.rightPart
    isCompl := u.isCompl
    left := u.left
    right := u.right
    preserves_left := ChernSimons.BorderedField.preserves_reverse u.preserves_left
    preserves_right := ChernSimons.BorderedField.preserves_reverse u.preserves_right
    mapLeft := u.mapLeft
    mapRight := u.mapRight
    mapLeft_mem := u.mapLeft_mem
    mapRight_mem := u.mapRight_mem
    proj_mapLeft := u.proj_mapLeft
    proj_mapRight := u.proj_mapRight
    image_boundarySection := u.image_boundarySection }

end FurtherTheory.BorderedField
