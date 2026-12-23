/-
The collar of a Heegaard surface with its twist bands and the cut maps of both sides.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistBand
import Canon.Other.Proofs.Manifold.Casson.Heegaard
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Collar layers

The geometry behind Casson's count inside an oriented three-manifold: a Heegaard splitting with
generators of the surface and of the two sides, an oriented smooth collar of the surface, a positive
disc on it, a twist band on it for each twist curve, and for each side smooth maps to the circle
with disjoint supports that are dual to its free generators.  A layer at the height `c` is
`(τ, u, v) ↦ collar (band (τ, u), c + v)`, and the flat connections of a side are read off from the
logarithmic derivatives of its cut maps.

## Main definitions

* `FarTopology.InstantonClosed.Casson.IsCutSystem`: cut maps of a side.
* `FarTopology.InstantonClosed.Casson.CollarLayers`: the data.
* `FarTopology.InstantonClosed.Casson.CollarLayers.leftWord`,
  `FarTopology.InstantonClosed.Casson.CollarLayers.rightWord`: the words in the generators of
  the sides.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Cut maps of a side `H`, on the open set `L` about it: smooth unit complex functions, of which
near each point at most one differs from `1`, equal to `1` near the base point `x₀`, such that
each free generator has a loop on which its own map turns once and the others are `1`. -/
structure IsCutSystem {g : ℕ} (H L : Set M) (x₀ : ↥H)
    (free : FreeGroup (Fin g) ≃* FundamentalGroup ↥H x₀) (f : Fin g → M → ℂ) : Prop where
  /-- The maps are smooth about the side. -/
  contMDiffOn : ∀ i, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (f i) L
  /-- Their values are unit. -/
  norm_eq_one : ∀ i, ∀ y ∈ L, ‖f i y‖ = 1
  /-- Near each point at most one map differs from `1`. -/
  disjoint : ∀ y ∈ L, ∀ i j, i ≠ j → f i =ᶠ[𝓝 y] (fun _ => 1) ∨ f j =ᶠ[𝓝 y] fun _ => 1
  /-- Near the base point all maps are `1`. -/
  eventually_one : ∀ i, f i =ᶠ[𝓝 (x₀ : M)] fun _ => 1
  /-- Each generator has a loop which turns its map once and no other. -/
  exists_loop : ∀ i, ∃ (p : Path x₀ x₀) (θ : C(I, ℝ)),
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = free (FreeGroup.of i) ∧
      θ 0 = 0 ∧ θ 1 = 1 ∧
      (∀ τ, f i (p τ : M) = Complex.exp (2 * Real.pi * θ τ * Complex.I)) ∧
      ∀ j, j ≠ i → ∀ τ, f j (p τ : M) = 1

variable (o : Manifold.Orientation (𝓡 3) M) (g : ℕ)

/-- The collar of a Heegaard surface with twist bands and cut maps of both sides, and a
positive disc off the base point in whose complement the word of the surface runs about the disc
clockwise. -/
structure CollarLayers where
  /-- The first side. -/
  U : Set M
  /-- The second side. -/
  V : Set M
  /-- They split the manifold. -/
  splitting : Canon.IsHeegaardSplitting g U V
  /-- The surface. -/
  surface : Type
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace surface]
  /-- It is separated. -/
  [t2Space : T2Space surface]
  /-- It is compact. -/
  [compactSpace : CompactSpace surface]
  /-- It is connected. -/
  [connectedSpace : ConnectedSpace surface]
  /-- Its charts. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) surface]
  /-- They are compatible. -/
  [isManifold : IsManifold (𝓡 2) ∞ surface]
  /-- Its orientation, as the boundary of the first side. -/
  orientation : Canon.ManifoldOrientation (𝓡 2) surface
  /-- The collar, negative heights in the first side. -/
  collar : surface × ℝ → M
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ collar
  /-- It is injective. -/
  injective : Function.Injective collar
  /-- It preserves orientation, the surface first. -/
  preservesOrientation : ∀ z, Canon.PreservesOrientation
    (Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) collar z).toLinearMap
    (Canon.prodOrientation (orientation.orient z.1) Canon.realOrientation)
    (o.toOther.orient (collar z))
  /-- The first side in the collar. -/
  collar_mem_left : ∀ p t, collar (p, t) ∈ U ↔ t ≤ 0
  /-- The second side in the collar. -/
  collar_mem_right : ∀ p t, collar (p, t) ∈ V ↔ 0 ≤ t
  /-- The surface is the level zero. -/
  inter_subset : U ∩ V ⊆ collar '' (univ ×ˢ {0})
  /-- The surface in the manifold. -/
  inclusion : C(surface, ↥(U ∩ V))
  /-- It is the level zero of the collar. -/
  coe_inclusion : ∀ p, (inclusion p : M) = collar (p, 0)
  /-- The base point. -/
  base : surface
  /-- The generators of the group of the surface. -/
  generators : Fin g × Fin 2 → FundamentalGroup surface base
  /-- They are standard. -/
  isStandard_generators : Canon.CharacterVariety.IsStandardSurfaceGenerators
    (fun i => generators (i, 0)) fun i => generators (i, 1)
  /-- Free generators of the group of the first side. -/
  freeLeft : FreeGroup (Fin g) ≃*
    FundamentalGroup ↥U (Set.inclusion Set.inter_subset_left (inclusion base))
  /-- Free generators of the group of the second side. -/
  freeRight : FreeGroup (Fin g) ≃*
    FundamentalGroup ↥V (Set.inclusion Set.inter_subset_right (inclusion base))
  /-- A chart of the surface about a puncture. -/
  disc : EuclideanSpace ℝ (Fin 2) → surface
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph_disc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ disc
  /-- It is injective. -/
  injective_disc : Function.Injective disc
  /-- It preserves orientation. -/
  preservesOrientation_disc : ∀ v, Canon.PreservesOrientation
    (Canon.differential (𝓡 2) (𝓡 2) disc v).toLinearMap
    ((Canon.standardOrientation 2).orient v) (orientation.orient (disc v))
  /-- The base point lies outside its unit disc. -/
  base_notMem_disc : base ∉ disc '' Metric.closedBall 0 1
  /-- Free generators of the group of the surface less the puncture. -/
  puncturedBasis : FreeGroup (Fin g × Fin 2) ≃*
    FundamentalGroup ({disc 0}ᶜ : Set surface) ⟨base, fun h => base_notMem_disc
      ⟨0, Metric.mem_closedBall_self zero_le_one, (Set.mem_singleton_iff.1 h).symm⟩⟩
  /-- They lie over the generators. -/
  map_puncturedBasis : ∀ j, FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(({disc 0}ᶜ : Set surface), surface)) _
    (puncturedBasis (FreeGroup.of j)) = generators j
  /-- The word of the surface runs clockwise about the disc. -/
  representsLoop_puncturedBasis : ∀ ℓ : C(Circle, ({disc 0}ᶜ : Set surface)),
    (∀ z : Circle, (ℓ z : surface) = disc !₂[(z : ℂ).re, -(z : ℂ).im]) →
      FundamentalGroup.RepresentsLoop (puncturedBasis (Canon.SurfaceWord.orientableWord g)) ℓ
  /-- A band for each twist curve. -/
  band : ∀ T : SU2Rep.TwistCurve g, TwistBand base generators T
  /-- The cut maps of the first side. -/
  leftCut : Fin g → M → ℂ
  /-- They are cut maps on the side and the collar. -/
  isCutSystem_left : IsCutSystem U (U ∪ range collar)
    (Set.inclusion Set.inter_subset_left (inclusion base)) freeLeft leftCut
  /-- The cut maps of the second side. -/
  rightCut : Fin g → M → ℂ
  /-- They are cut maps on the side and the collar. -/
  isCutSystem_right : IsCutSystem V (V ∪ range collar)
    (Set.inclusion Set.inter_subset_right (inclusion base)) freeRight rightCut

namespace CollarLayers

variable {o g}

/-- The topology of the surface. -/
instance (C : CollarLayers o g) : TopologicalSpace C.surface := C.topologicalSpace

/-- The surface is separated. -/
instance (C : CollarLayers o g) : T2Space C.surface := C.t2Space

/-- The surface is compact. -/
instance (C : CollarLayers o g) : CompactSpace C.surface := C.compactSpace

/-- The surface is connected. -/
instance (C : CollarLayers o g) : ConnectedSpace C.surface := C.connectedSpace

/-- The charts of the surface. -/
instance (C : CollarLayers o g) : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface :=
  C.chartedSpace

/-- The surface is smooth. -/
instance (C : CollarLayers o g) : IsManifold (𝓡 2) ∞ C.surface := C.isManifold

variable (C : CollarLayers o g)

/-- The words of the generators of the surface in those of the first side. -/
def leftWord (j : Fin g × Fin 2) : FreeGroup (Fin g) :=
  C.freeLeft.symm (FundamentalGroup.map
    ((⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ :
      C(↥(C.U ∩ C.V), ↥C.U)).comp C.inclusion) C.base (C.generators j))

/-- The words of the generators of the surface in those of the second side. -/
def rightWord (j : Fin g × Fin 2) : FreeGroup (Fin g) :=
  C.freeRight.symm (FundamentalGroup.map
    ((⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩ :
      C(↥(C.U ∩ C.V), ↥C.V)).comp C.inclusion) C.base (C.generators j))

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
