/-
Ergodicity of pointed mapping classes on representations in a compact connected Lie group.
-/
import Canon.FurtherTheorems.PickrellXia.Ergodic
import Canon.Surface.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Ergodicity on the space of representations: statement

* `FurtherTheorems.PickrellXia.mappingClassGroup_ergodic_representations`: pointed mapping classes of a
  closed surface act ergodically on each component of the representations of its fundamental group
  in a compact connected Lie group.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheorems.PickrellXia

/-- **Ergodicity on the representation variety** (Pickrell–Xia).  Let `S` be a closed oriented
surface of genus `g ≥ 2` with a base point `x`, and `K` a compact connected Lie group.  The group
`Γ` of isotopy classes of orientation-preserving homeomorphisms of `S` that fix `x` acts on
`Hom(π₁(S, x), K)` by composition with the automorphisms that it induces on `π₁(S, x)`.  On every
component of this space the action is ergodic for the class of Lebesgue measure in smooth
coordinates at nonsingular representations, and no component is null.

Catalogue: qt-thm-w-part-goldman-ergodicity-1 -/
theorem mappingClassGroup_ergodic_representations
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K] [ConnectedSpace K]
    [ChartedSpace E K] [Group K] [LieGroup 𝓘(ℝ, E) ∞ K] :
    letI : TopologicalSpace (FundamentalGroup.Concat S x →* K) := Goldman.homTopology _ _
    letI : MeasurableSpace (FundamentalGroup.Concat S x →* K) := borel _
    letI : MulAction (Surface.HomeoMod oS {x}) (FundamentalGroup.Concat S x →* K) :=
      representationAction oS x K
    ∀ φ : FundamentalGroup.Concat S x →* K,
      ¬ IsLebesgueNull 𝓘(ℝ, E) (connectedComponent φ) ∧
      IsErgodicOn (Surface.HomeoMod oS {x}) (IsLebesgueNull 𝓘(ℝ, E)) (connectedComponent φ) :=
  sorry

end FurtherTheorems.PickrellXia
