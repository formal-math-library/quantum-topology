import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.CategoryTheory.Action
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.ODE.Basic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.AlgebraicTopology.Reedy.Basic
import Mathlib.CategoryTheory.Category.Cat.Adjunction
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.CategoryTheory.Quotient
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Category.Cat.Op
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalLimits
import Mathlib.Geometry.Diffeology.Basic
import Mathlib.Topology.Category.DeltaGenerated
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Basic

universe u v w

noncomputable section

def Topology.IsCutAlong {X Xc Y : Type*} [TopologicalSpace X] [TopologicalSpace Xc]
    [TopologicalSpace Y] (c : C(Xc, X)) (j₀ j₁ : C(Y, Xc)) : Prop :=
  IsQuotientMap c ∧ IsClosedEmbedding j₀ ∧ IsClosedEmbedding j₁ ∧
    Disjoint (Set.range j₀) (Set.range j₁) ∧
    (∀ p q, c p = c q ↔ p = q ∨ ∃ y, p = j₀ y ∧ q = j₁ y ∨ p = j₁ y ∧ q = j₀ y) ∧
    ∃ κ₀ κ₁ : Y × Set.Ico (0 : ℝ) 1 → Xc, IsOpenEmbedding κ₀ ∧ IsOpenEmbedding κ₁ ∧
      (∀ y, κ₀ (y, ⟨0, Set.left_mem_Ico.2 zero_lt_one⟩) = j₀ y) ∧
      (∀ y, κ₁ (y, ⟨0, Set.left_mem_Ico.2 zero_lt_one⟩) = j₁ y) ∧
      Disjoint (Set.range κ₀) (Set.range κ₁)
