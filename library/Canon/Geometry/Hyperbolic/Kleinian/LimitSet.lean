import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Quotient
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Geometry.Hyperbolic.Kleinian.GeometricFinite
import Canon.Skein.Cluster.FockGoncharov.Pinning

noncomputable section

open MeasureTheory Matrix
open scoped MatrixGroups ENNReal

namespace Hyperboloid

variable {n : ℕ}

def poincareSeries (Γ : Subgroup (isometryGroup n)) (s : ℝ) (x : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ∑' γ : Γ, ENNReal.ofReal (Real.exp (-(s * hyperbolicDist x
    ((((γ : isometryGroup n) : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x))))

def thurstonSeries (Γ : Subgroup (isometryGroup n)) (x : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  poincareSeries Γ ((n : ℝ) - 1) x

def IsNonElementary (Γ : Subgroup (isometryGroup n)) : Prop :=
  DiscreteTopology Γ ∧ (limitSet Γ).Infinite

def boundaryMap (γ : isometryGroup n) (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  kleinProjection (((γ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ
    Fin.cons 1 fun i => ξ i)

def IsRecurrentOnBoundaryPairs (Γ : Subgroup (isometryGroup n)) : Prop :=
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val
  ∀ A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)), MeasurableSet A →
    μ.prod μ A ≠ 0 → {γ : Γ | μ.prod μ
      (Prod.map (boundaryMap (γ : isometryGroup n)) (boundaryMap (γ : isometryGroup n)) '' A ∩
        A) ≠ 0}.Infinite

end Hyperboloid

namespace MonoidHom

variable {Γ G : Type*} [Group Γ] [Group G]

def IsDiscreteFaithful [TopologicalSpace G] (ρ : Γ →* G) : Prop :=
  Function.Injective ρ ∧ DiscreteTopology ρ.range

end MonoidHom

namespace CharacterVariety.HomQuotient

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace G]

def deformationSpace (D : Set (Γ →* G)) (ρ₀ : Γ →* G) : Set (HomQuotient Γ G) :=
  connectedComponentIn (Subtype.val '' interior (Subtype.val ⁻¹'
      (repClass '' (D ∩ {ρ | ρ.IsDiscreteFaithful})) : Set (repClass '' D)))
    (repClass ρ₀)

def deformationSpaceOfComponent (D : Set (Γ →* G)) (ρ₀ : Γ →* G) : Set (HomQuotient Γ G) :=
  Subtype.val '' interior (Subtype.val ⁻¹'
    connectedComponentIn (repClass '' (D ∩ {ρ | ρ.IsDiscreteFaithful})) (repClass ρ₀) :
      Set (repClass '' D))

end CharacterVariety.HomQuotient

namespace UpperHalfSpace

def projectiveImage (Γ : Subgroup SL(2, ℂ)) : Subgroup PSL(2, ℂ) :=
  Γ.map (QuotientGroup.mk' _)

def parabolicPreservingLocus (Γ : Subgroup SL(2, ℂ)) : Set (projectiveImage Γ →* PSL(2, ℂ)) :=
  {σ | ∀ γ : projectiveImage Γ,
    (∃ g : SL(2, ℂ), (QuotientGroup.mk g : PSL(2, ℂ)) = γ ∧
        (g : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) →
      ∃ g : SL(2, ℂ), (QuotientGroup.mk g : PSL(2, ℂ)) = σ γ ∧
        (g : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic}

def kleinianDeformationSpace (Γ : Subgroup SL(2, ℂ)) :
    Set (CharacterVariety.HomQuotient (projectiveImage Γ) PSL(2, ℂ)) :=
  CharacterVariety.HomQuotient.deformationSpace (parabolicPreservingLocus Γ)
    (projectiveImage Γ).subtype

def kleinianDeformationSpaceOfComponent (Γ : Subgroup SL(2, ℂ)) :
    Set (CharacterVariety.HomQuotient (projectiveImage Γ) PSL(2, ℂ)) :=
  CharacterVariety.HomQuotient.deformationSpaceOfComponent (parabolicPreservingLocus Γ)
    (projectiveImage Γ).subtype

end UpperHalfSpace
