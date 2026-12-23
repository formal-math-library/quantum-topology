/-
A filling of a free three-manifold.
-/
import Canon.Lemmas.CassonGordon.Model.EndGluing
import Canon.Lemmas.Duality.Orientation
import Canon.Lemmas.Duality.OrientationPush

/-!
# Fillings of free three-manifolds

A filling of a three-manifold `E` with a free action of `G` is an oriented space with a free
action and one end, equivariantly the cylinder over `E`; it is a smooth manifold off a closed set
with a neighbourhood whose translates are disjoint, smoothly so along the end.

## Main definitions

* `CassonGordon.CoverFilling`.
-/

open Set Function Topology Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- An oriented piece with one end, the cylinder over a free three-manifold. -/
structure CoverFilling (G E Z N : Type) [CommGroup G] [TopologicalSpace E]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E] [MulAction G E]
    [TopologicalSpace Z] [MulAction G Z] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [MulAction G N] where
  /-- The orientation. -/
  orientation : singularChain Z 4 → Z → Prop
  /-- It is an orientation. -/
  isOrientation : IsOrientation orientation
  /-- The action keeps it. -/
  mapsOrientation_smul : ∀ (g : G) (f : C(Z, Z)), (∀ z, f z = g • z) →
    MapsOrientation f orientation orientation
  /-- The action is free. -/
  free : ∀ (g : G) (z : Z), g • z = z → g = 1
  /-- The end. -/
  cylinder : E × ℝ → Z
  /-- It is an end. -/
  isCylinderEnd : IsCylinderEnd cylinder
  /-- The end is equivariant. -/
  cylinder_smul : ∀ (g : G) (l : E) (t : ℝ), cylinder (g • l, t) = g • cylinder (l, t)
  /-- The smooth part. -/
  incl : N → Z
  /-- It is openly embedded. -/
  isOpenEmbedding_incl : IsOpenEmbedding incl
  /-- It is embedded equivariantly. -/
  incl_smul : ∀ (g : G) (y : N), incl (g • y) = g • incl y
  /-- The action on it is smooth. -/
  contMDiff_smul : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : N → N)
  /-- The neighbourhood of the rest. -/
  singularNhd : Set Z
  /-- It is open. -/
  isOpen_singularNhd : IsOpen singularNhd
  /-- Its translates are disjoint. -/
  eq_one_of_mem : ∀ g : G, ∀ z ∈ singularNhd, g • z ∈ singularNhd → g = 1
  /-- Its translates cover the rest. -/
  exists_smul_mem : ∀ z ∉ range incl, ∃ g : G, g • z ∈ singularNhd
  /-- The end in the smooth part. -/
  endMap : E × ℝ → N
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph_endMap : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ endMap
  /-- It is the end. -/
  incl_endMap : ∀ a, incl (endMap a) = cylinder a

end CassonGordon
