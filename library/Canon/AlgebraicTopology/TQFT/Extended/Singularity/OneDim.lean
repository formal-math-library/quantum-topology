import Canon.Bordism.PreCob
import Canon.Geometry.Manifold.Bordism.Embedded
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic

universe u

open CategoryTheory Set Topology Bundle
open scoped ContDiff Manifold

noncomputable section

namespace FGModuleCat

variable (K : Type u) [Field K]

/-- The duality functor `V ↦ V^∨ = V*`, `f ↦ (f*)⁻¹` on the groupoid `fVect_K` of
finite-dimensional spaces.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §6.3, prose
(before Definition 6.30).
Catalogue: qt-def-dual-vector-space-functor. -/
def dualityFunctor : Core (FGModuleCat K) ⥤ Core (FGModuleCat K) where
  obj V := ⟨FGModuleCatDual K V.of⟩
  map f := ⟨(isoToLinearEquiv f.iso).symm.dualMap.toFGModuleCatIso⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The canonical `V ≅ V^∨∨`, `v ↦ (φ ↦ φ v)`, natural in `V`: it makes the duality a
`ℤ/2`-action.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §6.3, prose
(before Definition 6.30).
Catalogue: qt-def-dual-vector-space-functor. -/
def dualityFunctorSqIso : 𝟭 (Core (FGModuleCat K)) ≅ dualityFunctor K ⋙ dualityFunctor K :=
  NatIso.ofComponents (fun V => Core.isoMk (Module.evalEquiv K V.of).toFGModuleCatIso)
    fun _ => by ext; rfl

end FGModuleCat

namespace Manifold

/-- A 1-dimensional singularity datum `X̃ = (X₀, X₁, ζ₀, E → X₁)` (Example 4.3.21's
form): spaces `X₀`, `X₁`, a rank-1 real vector bundle `ζ₀` on `X₀` with a continuous inner
product, a covering `p : E → X₁` with finite fibres, and a continuous map `E → X̃₀` into
the unit sphere bundle of `ζ₀`.
See more: Lurie, On the classification of topological field theories, Example 4.3.21, prose.
Catalogue: qt-def-particles-and-antiparticles-of-a-1-dimensional-singularity-d. -/
structure OneDimSingularityDatum where
  /-- The space `X₀`. -/ X₀ : Type
  [topologicalSpace₀ : TopologicalSpace X₀]
  /-- The fibres of the line bundle `ζ₀`. -/ ζ : X₀ → Type
  [normedAddCommGroup : ∀ x, NormedAddCommGroup (ζ x)]
  [innerProductSpace : ∀ x, InnerProductSpace ℝ (ζ x)]
  [topologicalSpaceTotal : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1)) ζ)]
  [fiberBundle : FiberBundle (EuclideanSpace ℝ (Fin 1)) ζ]
  [vectorBundle : VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) ζ]
  [riemannian : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) ζ]
  /-- The space `X₁` of interactions. -/ X₁ : Type
  [topologicalSpace₁ : TopologicalSpace X₁]
  /-- The total space `E`. -/ E : Type
  [topologicalSpaceE : TopologicalSpace E]
  /-- The covering `p : E → X₁`. -/ p : E → X₁
  isCoveringMap : IsCoveringMap p
  finite_fiber : ∀ x, Finite (p ⁻¹' {x})
  /-- The map `E → X̃₀`. -/ label : E → TotalSpace (EuclideanSpace ℝ (Fin 1)) ζ
  norm_label : ∀ e, ‖(label e).2‖ = 1
  continuous_label : Continuous label

attribute [instance] OneDimSingularityDatum.topologicalSpace₀ OneDimSingularityDatum.riemannian
  OneDimSingularityDatum.normedAddCommGroup OneDimSingularityDatum.innerProductSpace
  OneDimSingularityDatum.topologicalSpaceTotal OneDimSingularityDatum.fiberBundle
  OneDimSingularityDatum.vectorBundle OneDimSingularityDatum.topologicalSpace₁
  OneDimSingularityDatum.topologicalSpaceE

namespace OneDimSingularityDatum

variable (X : OneDimSingularityDatum)

/-- `X̃₀`, the double cover of `X₀` associated to `ζ₀`: its unit sphere bundle, as a
subspace.
See more: Lurie, On the classification of topological field theories, Example 4.3.21, prose.
Catalogue: qt-def-particles-and-antiparticles-of-a-1-dimensional-singularity-d. -/
abbrev DoubleCover : Type := {v : TotalSpace (EuclideanSpace ℝ (Fin 1)) X.ζ // ‖v.2‖ = 1}

/-- The deck involution `v ↦ -v` of `X̃₀ → X₀`.
See more: Lurie, On the classification of topological field theories, Example 4.3.21, prose.
Catalogue: qt-def-particles-and-antiparticles-of-a-1-dimensional-singularity-d. -/
def doubleCoverNeg : C(X.DoubleCover, X.DoubleCover) where
  toFun v := ⟨⟨v.1.proj, -v.1.2⟩, (norm_neg v.1.2).trans v.2⟩
  continuous_toFun := by
    have h := continuous_iff_continuousAt
      (f := fun v : TotalSpace (EuclideanSpace ℝ (Fin 1)) X.ζ =>
        (⟨v.proj, -v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin 1)) X.ζ))
    refine (h.2 fun v => (FiberBundle.continuousAt_totalSpace _ _).2
      ⟨(FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 1)) X.ζ).continuousAt, ?_⟩).comp
        continuous_subtype_val |>.subtype_mk _
    set e := trivializationAt (EuclideanSpace ℝ (Fin 1)) X.ζ v.proj
    have hv : e.source ∈ 𝓝 v :=
      e.open_source.mem_nhds FiberBundle.mem_trivializationAt_proj_source
    refine (continuous_snd.continuousAt.comp (e.continuousOn.continuousAt hv)).neg.congr ?_
    filter_upwards [hv] with w hw
    exact ((e.linear ℝ (e.mem_source.1 hw)).map_neg w.2).symm

/-- The set `P = π₀(X̃₀)` of particles.
See more: Lurie, On the classification of topological field theories, Example 4.3.21, prose.
Catalogue: qt-def-particles-and-antiparticles-of-a-1-dimensional-singularity-d. -/
def Particle : Type := ZerothHomotopy X.DoubleCover

/-- The particle of a point of `X̃₀`: its path component.
See more: Lurie, On the classification of topological field theories, Example 4.3.21, prose.
Catalogue: qt-def-particles-and-antiparticles-of-a-1-dimensional-singularity-d. -/
def particleOf (v : X.DoubleCover) : X.Particle := ZerothHomotopy.mk v

/-- The antiparticle involution `p ↦ p̄` of `P`, induced by the deck involution `v ↦ -v`.
See more: Lurie, On the classification of topological field theories, Example 4.3.21, prose.
Catalogue: qt-def-particles-and-antiparticles-of-a-1-dimensional-singularity-d. -/
def antiparticle : X.Particle → X.Particle :=
  Quotient.map (sa := pathSetoid _) (sb := pathSetoid _) X.doubleCoverNeg
    fun _ _ h => Joined.map h X.doubleCoverNeg.continuous

/-- Interactions are the points `x ∈ X₁`; `E_x = E ×_{X₁} {x}` is the finite set of slots of
`x`.
See more: Lurie, On the classification of topological field theories, Example 4.3.21, prose.
Catalogue: qt-def-interactions-of-a-1-dimensional-singularity-datum. -/
abbrev InteractionFiber (x : X.X₁) : Type := ↥(X.p ⁻¹' {x})

/-- `σ_x : E_x → P`, the particle taking part in the interaction `x` at the slot `e`.
See more: Lurie, On the classification of topological field theories, Example 4.3.21, prose.
Catalogue: qt-def-interactions-of-a-1-dimensional-singularity-datum. -/
def interactionParticle (x : X.X₁) (e : X.InteractionFiber x) : X.Particle :=
  X.particleOf ⟨X.label e, X.norm_label e⟩

/-- A Feynman diagram (closed `X̃`-manifold): compact Hausdorff `G`, a smooth 1-manifold off
finite `G₀`; oriented edges (a nonzero tangent vector orients its component) carry particles,
locally constantly, reversal giving antiparticles; a vertex `g` carries an interaction `x` and an
open cone chart `(0,1] × E_x → G` (vertex at `1`) whose edges, oriented to `g`, are smooth and
carry `σ_x`.
See more: Lurie, On the classification of topological field theories, Example 4.3.21, prose.
Catalogue: qt-def-feynman-diagram. -/
structure FeynmanDiagram where
  /-- The underlying space `G`. -/ G : Type
  [topologicalSpace : TopologicalSpace G]
  [compactSpace : CompactSpace G]
  [t2Space : T2Space G]
  /-- The vertices `G₀`. -/ G₀ : Finset G
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ↥((G₀ : Set G)ᶜ)]
  [isManifold : IsManifold (𝓡 1) ∞ ↥((G₀ : Set G)ᶜ)]
  /-- The particle of each oriented edge. -/
  label : {v : TangentBundle (𝓡 1) ↥((G₀ : Set G)ᶜ) // v.2 ≠ 0} → X.Particle
  isLocallyConstant_label : IsLocallyConstant label
  label_neg : ∀ v,
    label ⟨⟨v.1.proj, -v.1.2⟩, neg_ne_zero.2 v.2⟩ = X.antiparticle (label v)
  /-- The interaction at each vertex. -/ vertexLabel : G₀ → X.X₁
  /-- The cone chart `f_g`. -/
  cone : ∀ g, ↥(Ioc (0 : ℝ) 1) × X.InteractionFiber (vertexLabel g) → G
  cone_one : ∀ g e, cone g (⟨1, right_mem_Ioc.2 zero_lt_one⟩, e) = g
  cone_notMem : ∀ g t e, t.1 < 1 → cone g (t, e) ∉ G₀
  isOpenEmbedding_cone : ∀ g, IsOpenEmbedding fun w : ↥(Ioo (0 : ℝ) 1) ×
    X.InteractionFiber (vertexLabel g) => cone g (⟨w.1.1, Ioo_subset_Ioc_self w.1.2⟩, w.2)
  isOpen_range : ∀ g, IsOpen (range (Sum.elim (cone g) fun _ : Unit => (g : G)))
  isQuotientMap : ∀ g,
    IsQuotientMap (rangeFactorization (Sum.elim (cone g) fun _ : Unit => (g : G)))
  /-- The edge `s ↦ f_g(s, e)` on `(0,1)`. -/
  edge : ∀ g, X.InteractionFiber (vertexLabel g) → ℝ → ↥((G₀ : Set G)ᶜ)
  edge_eq : ∀ g e s (hs : s ∈ Ioo (0 : ℝ) 1),
    (edge g e s : G) = cone g (⟨s, Ioo_subset_Ioc_self hs⟩, e)
  contMDiffOn_edge : ∀ g e, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (edge g e) (Ioo 0 1)
  mfderiv_edge_ne_zero : ∀ g e s, s ∈ Ioo (0 : ℝ) 1 →
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s (1 : ℝ) ≠ 0
  label_edge : ∀ g e s (hs : s ∈ Ioo (0 : ℝ) 1),
    label ⟨⟨edge g e s, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s (1 : ℝ)⟩,
      mfderiv_edge_ne_zero g e s hs⟩ = X.interactionParticle (vertexLabel g) e

attribute [instance] FeynmanDiagram.topologicalSpace FeynmanDiagram.compactSpace
  FeynmanDiagram.t2Space FeynmanDiagram.chartedSpace FeynmanDiagram.isManifold

end OneDimSingularityDatum

/-- `Cob^un_t(n)_V` for finite-dimensional `V ⊆ W` (`W` for `ℝ^∞`): a completion of the Segal
space `PreCob(n)^V_•`. Only the individual stages are defined; the directed system
`V ↦ Cob^un_t(n)_V` and its direct limit are not.
See more: Lurie, On the classification of topological field theories, §4.4, unnumbered (opening
paragraphs of §4.4 The Tangle Hypothesis).
Catalogue: qt-con-embedded-bordism-categories-cob-un-t-n-v-and-the-direct-limi. -/
abbrev cobUnorientedIn (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ) [NeZero n]
    (V : Submodule ℝ W) [FiniteDimensional ℝ V] (hX : (HigherBord.preCob V n).IsSegalSpace) :
    Type (u + 1) :=
  (HigherBord.preCob V n).Completion hX

end Manifold
