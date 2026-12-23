/-
The action of mapping classes on representation spaces with their symplectic measures.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Goldman.OrbifoldChart
import Canon.Manifold.OrientedHomeomorphic
import Canon.SU2Rep.Cohomology
import Canon.SU2Rep.LiouvilleMeasure
import Canon.SU2Rep.TraceCharts
import Canon.Surface.Basic
import Canon.Surface.DehnNielsenBaer
import Canon.Surface.HomeoModOuterAction
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Invariance and ergodicity of the Goldman measures

Mapping classes of a closed oriented surface act on `Hom(π, G)/G` through the outer classes of
the automorphisms of `π` that they induce (`Surface.HomeoMod.outerAction`,
`Homeomorph.MappingClassGroup.toOuterMulAut`, `CharacterVariety.outAction`).  The fundamental group has the product that runs through the first
loop first.  A mapping class is given by an orientation-preserving homeomorphism; isotopic ones
act alike, as their outer classes are equal.
-/

open MeasureTheory
open CharacterVariety (HomConj outAction)
open Homeomorph (MappingClassGroup)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

/-- **Invariance of the Goldman measure** (Goldman).  Let `S` be a closed oriented surface of genus
`g ≥ 2`, `G` a compact connected Lie group, `B` an invariant inner product on its Lie algebra and
`W` the representations whose infinitesimal centraliser is the centre of the Lie algebra.

* A representation is in `W` exactly when its centraliser is finite modulo the centre; the
  classes of `W` are open and dense; at each of them the space of representations is smooth and
  `H¹(π; 𝔤)` has dimension `(2g - 2) dim G + 2 dim Z(G)`.
* The classes of `W` form an orbifold of this dimension: there is an orbifold chart
  (`Goldman.IsOrbifoldChart`) at every point of `W`, so they form a manifold where the centraliser
  is the centre.
* At each point of `W` the pairing of cocycles is alternating, and its radical consists of the
  coboundaries: it is a symplectic form on `H¹(π; 𝔤)`.
* Each element of `Mod(S)` acts on the classes through its outer automorphism of `π`, by a
  homeomorphism that maps the classes of `W` to themselves, and this action preserves the pairing of cocycles at every point of `W`.
* There is exactly one Liouville measure of this pairing on the classes of `W`, extended by zero;
  its total mass is finite, and every mapping class pushes it forward to itself.

Catalogue: qt-thm-w-mapping-class-group-invariance-of-the-goldman-me
First proved or stated (we believe): Goldman (1984), The symplectic nature of fundamental groups of surfaces. -/
theorem mappingClassGroup_preserves_goldmanMeasure
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]
    {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y) :
    let W := minimalInfinitesimalCentralizer 𝓘(ℝ, E) G (FundamentalGroup.Concat S x)
    letI : TopologicalSpace (HomConj (FundamentalGroup.Concat S x) G) := homConjTopology _ _
    letI : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
    let d := (2 * g - 2) * Module.finrank ℝ E +
      2 * Module.finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (∀ φ : FundamentalGroup.Concat S x →* G, φ ∈ W ↔
      ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
        {h | (MulAut.conj h).toMonoidHom.comp φ = φ}).Finite) ∧
    IsOpen (HomConj.mk '' W) ∧ Dense (HomConj.mk '' W) ∧
    (∀ φ ∈ W, IsSmoothPoint 𝓘(ℝ, E) φ ∧
      Module.finrank ℝ (groupCohomology.H1
          (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = d) ∧
    (∀ φ ∈ W, ∃ (D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (σ : EuclideanSpace ℝ (Fin d) → (FundamentalGroup.Concat S x →* G))
        (a : G → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsOrbifoldChart 𝓘(ℝ, E) W φ D σ a) ∧
    (∀ f : Surface.HomeoMod oS (∅ : Set S),
      IsHomeomorph (outAction (G := G) (Surface.HomeoMod.outerAction oS x f)) ∧
      Set.MapsTo (outAction (Surface.HomeoMod.outerAction oS x f))
        (HomConj.mk '' W) (HomConj.mk '' W)) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∀ c, IsFundamentalGroupCycle oS x c →
      (∀ f : Surface.HomeoMod oS (∅ : Set S), ∀ α : MulAut (FundamentalGroup.Concat S x),
        Surface.HomeoMod.outerAction oS x f = QuotientGroup.mk α →
          ∀ φ ∈ W, ∀ u v : groupCohomology.cocycles₁
              (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
            cupPairing 𝓘(ℝ, E) B (φ.comp (α⁻¹ : MulAut _).toMonoidHom) c
                (fun γ => u ((α⁻¹ : MulAut _) γ)) (fun γ => v ((α⁻¹ : MulAut _) γ)) =
              cupPairing 𝓘(ℝ, E) B φ c u v) ∧
      (∀ φ ∈ W, ∀ u : groupCohomology.cocycles₁
            (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
          cupPairing 𝓘(ℝ, E) B φ c u u = 0 ∧
          ((∀ v : groupCohomology.cocycles₁
              (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
              cupPairing 𝓘(ℝ, E) B φ c u v = 0) ↔
            ∃ X, ∀ γ, u γ = LieGroup.adRepresentation 𝓘(ℝ, E) G (φ γ) X - X)) ∧
      ∃ ν : Measure (HomConj (FundamentalGroup.Concat S x) G),
        IsLiouvilleMeasure 𝓘(ℝ, E) B c W ν ∧
        (∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B c W ν' → ν' = ν) ∧
        ν Set.univ < ⊤ ∧
        ∀ f : Surface.HomeoMod oS (∅ : Set S),
          ν.map (outAction (Surface.HomeoMod.outerAction oS x f)) = ν :=
  sorry

/-- **Goldman's ergodicity theorem for `SU(2)`.**  Let `S` be a closed oriented surface of genus
`g ≥ 2`.  The irreducible classes in `X = Hom(π, SU(2))/SU(2)` are those whose centraliser is
`{1, -1}`; they form an open dense subset, a manifold of dimension `6g - 6`.  At the class of
`ρ`, which its traces determine, the tangent space is `H¹(π; su(2))`: the cocycles map onto it,
with the coboundaries as kernel, `u` changing the trace of `δ` at the rate `Re tr (u δ ρ(δ))`.
The class `[ρ ∘ α⁻¹]` depends only on `[ρ]` and on the mapping class.

Let `μ` be the volume of Goldman's form for `tr (X Y)` on the irreducible classes, extended by
zero: it is `(4π²) ^ (3g - 3)` times the Liouville measure, which is normalised by `1 / (4π²)`.
It is finite and not zero, mapping classes preserve it, and a Borel set that every mapping class
maps onto itself has measure zero or a complement of measure zero.

Catalogue: qt-thm-w-goldman-s-ergodicity-theorem-for-the-su-2-charac
First proved or stated (we believe): Goldman (1997), Ergodic theory on moduli spaces. -/
theorem mappingClassGroup_ergodic_su2
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    [MeasurableSpace (SU2Rep.RepSpace (FundamentalGroup.Concat S x))]
    [BorelSpace (SU2Rep.RepSpace (FundamentalGroup.Concat S x))] :
    let μ : Measure (SU2Rep.RepSpace (FundamentalGroup.Concat S x)) :=
      ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (3 * g - 3)) •
        SU2Rep.liouvilleMeasure g (FundamentalGroup.Concat S x)
    (∀ ρ : FundamentalGroup.Concat S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      SU2Rep.IsIrreducible ρ ↔ ∀ h : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        (∀ γ, h * ρ γ * h⁻¹ = ρ γ) →
          (h : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (h : Matrix (Fin 2) (Fin 2) ℂ) = -1) ∧
    IsOpen (SU2Rep.irreducibleLocus (FundamentalGroup.Concat S x)) ∧
    Dense (SU2Rep.irreducibleLocus (FundamentalGroup.Concat S x)) ∧
    SU2Rep.HasTraceCharts (FundamentalGroup.Concat S x) (6 * g - 6) ∧
    (∀ ρ : FundamentalGroup.Concat S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      SU2Rep.IsIrreducible ρ → SU2Rep.h1 ρ = 6 * g - 6) ∧
    (∀ [SU2Rep.HasTraceCharts (FundamentalGroup.Concat S x) (6 * g - 6)]
      (y : SU2Rep.irreducibleLocus (FundamentalGroup.Concat S x))
      (ρ : FundamentalGroup.Concat S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ δ, SU2Rep.RepSpace.trace δ y.1 = (Matrix.trace (ρ δ).1).re) →
        ∃ T : (FundamentalGroup.Concat S x → SU2Rep.su2) →ₗ[ℝ] TangentSpace (𝓡 (6 * g - 6)) y,
          let Z := {u : FundamentalGroup.Concat S x → SU2Rep.su2 |
            ∀ γ δ, (u (γ * δ)).1 = (u γ).1 + (ρ γ).1 * (u δ).1 * (ρ γ)⁻¹.1}
          Set.SurjOn T Z Set.univ ∧ ∀ u ∈ Z,
            (T u = 0 ↔ ∃ X : SU2Rep.su2, ∀ γ, (u γ).1 = (ρ γ).1 * X.1 * (ρ γ)⁻¹.1 - X.1) ∧
            ∀ δ, mfderiv (𝓡 (6 * g - 6)) 𝓘(ℝ, ℝ)
              (fun z : SU2Rep.irreducibleLocus (FundamentalGroup.Concat S x) =>
                SU2Rep.RepSpace.trace δ z.1) y (T u) =
                (Matrix.trace ((u δ).1 * (ρ δ).1)).re) ∧
    μ Set.univ < ⊤ ∧ μ ≠ 0 ∧
    (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f → ∀ α β : MulAut (FundamentalGroup.Concat S x),
      MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk α →
      MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk β →
        ∀ w, (∃! z, SU2Rep.RepSpace.IsRestriction (α⁻¹ : MulAut _).toMonoidHom w z) ∧
          ∀ z, SU2Rep.RepSpace.IsRestriction (α⁻¹ : MulAut _).toMonoidHom w z →
            SU2Rep.RepSpace.IsRestriction (β⁻¹ : MulAut _).toMonoidHom w z) ∧
    (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f → ∀ α : MulAut (FundamentalGroup.Concat S x),
      MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk α →
        ∀ A : Set (SU2Rep.RepSpace (FundamentalGroup.Concat S x)), MeasurableSet A →
          μ {z | ∃ w ∈ A, SU2Rep.RepSpace.IsRestriction (α⁻¹ : MulAut _).toMonoidHom w z} = μ A) ∧
    ∀ A : Set (SU2Rep.RepSpace (FundamentalGroup.Concat S x)), MeasurableSet A →
      (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f → ∀ α : MulAut (FundamentalGroup.Concat S x),
        MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk α →
          {z | ∃ w ∈ A, SU2Rep.RepSpace.IsRestriction (α⁻¹ : MulAut _).toMonoidHom w z} = A) →
      μ A = 0 ∨ μ Aᶜ = 0 :=
  sorry

/-- **Ergodicity of mapping classes** (Pickrell–Xia).  Let `S` be a closed oriented surface of
genus `g ≥ 2`, `G` a compact connected Lie group, `B` an invariant inner product on its Lie
algebra and `U` the representations whose centraliser is the centre.

* The classes form a compact space; the pairing is symplectic on `H¹` at each point of `U`.
* The classes of `U` are open and dense and form a smooth manifold of dimension
  `(2g - 2) dim G + 2 dim Z(G)`; each mapping class acts on the classes by a homeomorphism.
* There is exactly one Liouville measure of Goldman's form on the classes of `U`, extended by
  zero; mapping classes preserve it and its null sets do not depend on `B`.
* Every connected component of the space of classes is invariant and not null, and the action on
  it is ergodic.

Catalogue: qt-thm-w-pickrellxia-ergodicity-for-compact-connected-str
First proved or stated (we believe): Pickrell–Xia (2002), Ergodicity of mapping class group actions on representation varieties, I. -/
theorem mappingClassGroup_ergodic_of_compact_connected
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]
    {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y) :
    let U := centralLocus (FundamentalGroup.Concat S x) G
    letI : TopologicalSpace (HomConj (FundamentalGroup.Concat S x) G) := homConjTopology _ _
    letI : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
    let d := (2 * g - 2) * Module.finrank ℝ E +
      2 * Module.finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    IsCompact (Set.univ : Set (HomConj (FundamentalGroup.Concat S x) G)) ∧
    IsOpen (HomConj.mk '' U) ∧ Dense (HomConj.mk '' U) ∧
    (∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (_ : IsManifold (𝓡 d) ∞ M) (p : U → M),
      IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) ∧
    (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
      IsHomeomorph (outAction (G := G) (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f)))) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∀ c, IsFundamentalGroupCycle oS x c →
      (∀ φ ∈ U, ∀ u : groupCohomology.cocycles₁
            (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
          cupPairing 𝓘(ℝ, E) B φ c u u = 0 ∧
          ((∀ v : groupCohomology.cocycles₁
              (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
              cupPairing 𝓘(ℝ, E) B φ c u v = 0) ↔
            ∃ X, ∀ γ, u γ = LieGroup.adRepresentation 𝓘(ℝ, E) G (φ γ) X - X)) ∧
      ∃ ν : Measure (HomConj (FundamentalGroup.Concat S x) G),
        IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν ∧
        (∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν' → ν' = ν) ∧
        (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
          ν.map (outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f))) = ν) ∧
        (∀ B' : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G), B'.IsSymm →
          (∀ X, X ≠ 0 → 0 < B' X X) →
          (∀ (h : G) X Y, B' (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
            (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B' X Y) →
          ∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B' c U ν' → ∀ A, ν' A = 0 ↔ ν A = 0) ∧
        ∀ y : HomConj (FundamentalGroup.Concat S x) G,
          (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
            outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f)) ''
              connectedComponent y = connectedComponent y) ∧
          ν (connectedComponent y) ≠ 0 ∧
          ∀ A ⊆ connectedComponent y, MeasurableSet A →
            (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
              outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f)) '' A = A) →
            ν A = 0 ∨ ν (connectedComponent y \ A) = 0 :=
  sorry

end Goldman
