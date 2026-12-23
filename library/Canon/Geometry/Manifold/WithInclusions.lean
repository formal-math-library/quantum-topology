import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

universe w v₁ v₂ u₁ u₂ u

open CategoryTheory Limits Topology
open scoped Manifold ContDiff

structure ManifoldWithInclusions (d : ℕ) where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin d)) carrier]
  [isManifold : IsManifold (𝓡 d) ∞ carrier]
  [t2Space : T2Space carrier]
  [secondCountableTopology : SecondCountableTopology carrier]

namespace ManifoldWithInclusions

attribute [instance] topologicalSpace chartedSpace isManifold t2Space secondCountableTopology

variable {d : ℕ}

instance : CoeSort (ManifoldWithInclusions.{u} d) (Type u) := ⟨carrier⟩

@[ext]
structure Hom (M N : ManifoldWithInclusions.{u} d) where
  toFun : M → N
  isOpenEmbedding : IsOpenEmbedding toFun
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ toFun

instance : Category.{u} (ManifoldWithInclusions.{u} d) where
  Hom := Hom
  id M := ⟨id, .id, (Diffeomorph.refl (I := 𝓡 d) (M := M) (n := ∞)).isLocalDiffeomorph⟩
  comp {M N P} (g : Hom M N) (h : Hom N P) := ⟨h.toFun ∘ g.toFun,
    h.isOpenEmbedding.comp g.isOpenEmbedding, fun x =>
      IsLocalDiffeomorphAt.comp (hf := g.isLocalDiffeomorph x) (hg := h.isLocalDiffeomorph _)⟩

def openCoverPrecoverage (d : ℕ) : Precoverage (ManifoldWithInclusions.{u} d) where
  coverings M := {R | ∀ x : M, ∃ (N : ManifoldWithInclusions.{u} d) (g : N ⟶ M),
    R g ∧ x ∈ Set.range (Hom.toFun g)}

def grothendieckTopology (d : ℕ) : GrothendieckTopology (ManifoldWithInclusions.{u} d) :=
  (openCoverPrecoverage d).toGrothendieck

end ManifoldWithInclusions
