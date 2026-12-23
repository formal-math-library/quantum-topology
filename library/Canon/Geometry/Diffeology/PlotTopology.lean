import Mathlib.Geometry.Diffeology.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Sets.Closeds


universe u v w u' v'

open Topology Manifold ContDiff Set

namespace TopologicalSpace

@[instance_reducible]
def plotTopology {X : Type u} {ι : Type v} {J : ι → Type w} [∀ i, TopologicalSpace (J i)]
    (p : ∀ i, J i → X) : TopologicalSpace X :=
  ⨆ i, coinduced (p i) inferInstance

structure ManifoldPlot (Y : Type u) [TopologicalSpace Y] where
  dim : ℕ
  Dom : Type
  [topologicalSpace : TopologicalSpace Dom]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin dim)) Dom]
  [isManifold : IsManifold (𝓡 dim) ∞ Dom]
  toContinuousMap : C(Dom, Y)

attribute [instance] ManifoldPlot.topologicalSpace ManifoldPlot.chartedSpace
  ManifoldPlot.isManifold

@[instance_reducible]
def canonicalPlotTopology (Y : Type u) [TopologicalSpace Y] : TopologicalSpace Y :=
  plotTopology fun i : ManifoldPlot Y => ⇑i.toContinuousMap

namespace Closeds

variable {Y : Type u} [TopologicalSpace Y]

def IsPlot (p : ℝ → Closeds Y) : Prop :=
  IsClosed {q : ℝ × Y | q.2 ∈ p q.1}

variable (Y) in
@[instance_reducible]
def plotTopology : TopologicalSpace (Closeds Y) :=
  _root_.TopologicalSpace.plotTopology fun p : {p : ℝ → Closeds Y // IsPlot p} => p.1

end Closeds

end TopologicalSpace

structure QuasiTopologicalSpace (X : Type v') where
  plots (J : Type u') [TopologicalSpace J] [CompactSpace J] [T2Space J] : Set (J → X)
  const_mem (J : Type u') [TopologicalSpace J] [CompactSpace J] [T2Space J] (x : X) :
    (fun _ : J => x) ∈ plots J
  comp_mem {J J' : Type u'} [TopologicalSpace J] [CompactSpace J] [T2Space J]
    [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] {p : J → X} (hp : p ∈ plots J)
    {f : J' → J} (hf : Continuous f) : p ∘ f ∈ plots J'
  mem_iff_of_isClosed {J : Type u'} [TopologicalSpace J] [CompactSpace J] [T2Space J]
    (J₁ J₂ : Set J) (h₁ : IsClosed J₁) (h₂ : IsClosed J₂) (hd : Disjoint J₁ J₂)
    (hu : J₁ ∪ J₂ = univ) (p : J → X) :
    haveI := isCompact_iff_compactSpace.mp h₁.isCompact
    haveI := isCompact_iff_compactSpace.mp h₂.isCompact
    p ∈ plots J ↔ (p ∘ (↑) : J₁ → X) ∈ plots J₁ ∧ (p ∘ (↑) : J₂ → X) ∈ plots J₂
  mem_iff_of_surjective {J J' : Type u'} [TopologicalSpace J] [CompactSpace J] [T2Space J]
    [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] {f : J → J'} (hf : Continuous f)
    (hs : Function.Surjective f) (p : J' → X) : p ∈ plots J' ↔ p ∘ f ∈ plots J

namespace Manifold

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

structure OpenSmoothEmbedding where
  toFun : M → N
  isOpenEmbedding : IsOpenEmbedding toFun
  isLocalDiffeomorph : IsLocalDiffeomorph I J ∞ toFun

variable {I J M N}

instance OpenSmoothEmbedding.instDiffeologicalSpace :
    DiffeologicalSpace (OpenSmoothEmbedding I J M N) :=
  DiffeologicalSpace.ofCorePlotsOn
  { isPlotOn := fun {n} {u} _ p => ContMDiffOn ((𝓡 n).prod I) J ∞
      (fun q : EuclideanSpace ℝ (Fin n) × M => (p q.1).toFun q.2) (u ×ˢ univ)
    isPlotOn_congr := fun {_ _} _ {_ _} h =>
      ⟨fun hp => hp.congr fun q hq => by rw [h hq.1],
        fun hq => hq.congr fun q hq' => by rw [h hq'.1]⟩
    isPlot := fun {n} p => ContMDiff ((𝓡 n).prod I) J ∞
      (fun q : EuclideanSpace ℝ (Fin n) × M => (p q.1).toFun q.2)
    isPlotOn_univ := fun {_ _} => by simp only [univ_prod_univ, contMDiffOn_univ]
    isPlot_const := fun {_} x => x.isLocalDiffeomorph.contMDiff.comp contMDiff_snd
    isPlotOn_reparam := fun {_ _ _ _ _} _ {_ _} h hp hf =>
      hp.comp ((contMDiffOn_iff_contDiffOn.2 hf).prodMap contMDiffOn_id)
        fun _ hq => ⟨h hq.1, mem_univ _⟩
    locality := fun {_ _} _ {_} hp => contMDiffOn_of_locally_contMDiffOn fun q hq => by
      obtain ⟨v, hv, hqv, hpv⟩ := hp q.1 hq.1
      exact ⟨v ×ˢ univ, hv.prod isOpen_univ, ⟨hqv, mem_univ _⟩, hpv.mono inter_subset_right⟩ }

end Manifold
