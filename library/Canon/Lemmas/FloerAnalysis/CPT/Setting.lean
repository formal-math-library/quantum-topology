/-
The setting of the compactness theory of holomorphic strips.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.FloerAnalysis.REG.EdgeFamily
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Maps.Basic

/-!
# The setting of compactness

Bookkeeping for the compactness theory of holomorphic strips in a manifold `X` with two boundary
sets `T₀` (the line `s = 0`) and `T₁` (the line `s = 1`).  The manifold is embedded in a normed
space by a map `e`, in which derivatives and distances are measured; near every point of `T₀` and
of `T₁` a chart makes that set a linear subspace, and at their common points one chart does so
for both; the structures form a family with bounded derivatives in every chart, and the subspaces
are totally real for them, uniformly in the family.

## Main definitions

* `FloerAnalysis.IsStraightened φ L T`: in the chart `φ` the set `T` is the subspace `L`.
* `FloerAnalysis.IsStripTarget T₀ T₁ e`: the hypotheses on the manifold and the two sets.
* `FloerAnalysis.chartCoeff φ J`: a family of endomorphism fields, read in a chart.
* `FloerAnalysis.IsStructureFamily T₀ T₁ J`: the hypotheses on a family of structures, which
  depend on the point of the strip.
* `FloerAnalysis.IsStripSolution T₀ T₁ J D v`: `v` solves the equation on the part of the strip
  in the open set `D`, smoothly up to the two lines.
-/

open Set
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The chart `φ` belongs to the maximal atlas and sends the points of `T` in its domain, and
these alone, into the subspace `L`. -/
def IsStraightened (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E) (T : Set X) : Prop :=
  φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X ∧ ∀ y ∈ φ.source, (y ∈ T ↔ φ y ∈ L)

/-- The hypotheses of compactness on the target: `e` embeds the manifold as a closed subset of a
normed space, immersively; `T₀` and `T₁` are closed with finitely many common points; near each
of their points they are straightened, and at the common points by one chart, in which the two
subspaces are complementary. -/
structure IsStripTarget [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (T₀ T₁ : Set X) (e : X → W) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e
  isClosedEmbedding : Topology.IsClosedEmbedding e
  injective_mfderiv : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e x)
  isClosed_zero : IsClosed T₀
  isClosed_one : IsClosed T₁
  finite_inter : (T₀ ∩ T₁).Finite
  straight_zero : ∀ x ∈ T₀, ∃ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E),
    x ∈ φ.source ∧ φ x = 0 ∧ IsStraightened φ L T₀
  straight_one : ∀ x ∈ T₁, ∃ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E),
    x ∈ φ.source ∧ φ x = 0 ∧ IsStraightened φ L T₁
  straight_inter : ∀ x ∈ T₀ ∩ T₁, ∃ (φ : OpenPartialHomeomorph X E) (L₀ L₁ : Submodule ℝ E),
    x ∈ φ.source ∧ φ x = 0 ∧ IsCompl L₀ L₁ ∧ IsStraightened φ L₀ T₀ ∧ IsStraightened φ L₁ T₁

/-- A family of fields of endomorphisms of the tangent spaces, depending on a point `z` of the
plane, read in the chart `φ`: the function of `(z, y)` that gives the endomorphism of the model
space corresponding to the one at the point with coordinates `y`. -/
noncomputable def chartCoeff (φ : OpenPartialHomeomorph X E)
    (J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    (ℝ × ℝ) × E → E →L[ℝ] E := fun p =>
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm p.2)).comp
    ((J p.1 (φ.symm p.2)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.2))

/-- The hypotheses of compactness on a family of structures `J i`, which depend on the point of
the strip: they square to `-1`; in every chart their coefficients have derivatives bounded
independently of the index on the strip times each closed ball inside the target of the chart;
and the subspaces that straighten `T₀` and `T₁` are totally real on the corresponding lines,
uniformly in the index. -/
structure IsStructureFamily [IsManifold 𝓘(ℝ, E) ∞ X] {ι : Type*} (T₀ T₁ : Set X)
    (J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop where
  sq_apply : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
    J i z x (J i z x v) = -v
  bounded : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, ∀ (y : E) (r : ℝ), 0 < r →
    Metric.closedBall y r ⊆ φ.target → HasUniformDerivBounds ⊤ (fun i => chartCoeff φ (J i))
      ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ Metric.closedBall y r)
  totallyReal_zero : ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E),
    IsStraightened φ L T₀ → ∀ K ⊆ φ.target, IsCompact K →
      ∃ c : ℝ, ∀ (i : ι) (t : ℝ), ∀ y ∈ K, y ∈ L → ∀ v ∈ L, ∀ w ∈ L,
        ‖v‖ ≤ c * ‖chartCoeff φ (J i) ((0, t), y) v - w‖
  totallyReal_one : ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E),
    IsStraightened φ L T₁ → ∀ K ⊆ φ.target, IsCompact K →
      ∃ c : ℝ, ∀ (i : ι) (t : ℝ), ∀ y ∈ K, y ∈ L → ∀ v ∈ L, ∀ w ∈ L,
        ‖v‖ ≤ c * ‖chartCoeff φ (J i) ((1, t), y) v - w‖

/-- The map `v` solves `∂v/∂s + J ∂v/∂t = 0` on the part of the open strip in the open subset `D`
of the plane; it is smooth on the part of the closed strip in `D`, and sends the points of `D` on
the lines `s = 0` and `s = 1` into `T₀` and `T₁`. -/
structure IsStripSolution [IsManifold 𝓘(ℝ, E) ∞ X] (T₀ T₁ : Set X)
    (J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X) : Prop where
  isOpen : IsOpen D
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v (D ∩ Icc (0 : ℝ) 1 ×ˢ univ)
  equation : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (1, 0) +
      J z (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (0, 1)) = 0
  edge_zero : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → v (0, t) ∈ T₀
  edge_one : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ D → v (1, t) ∈ T₁

end FloerAnalysis
