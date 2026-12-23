/-
Systems of spheres given by regular functions, planar pieces and pieces without double covers.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageMesh
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageTraces
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Data.ZMod.Basic

/-!
# The vocabulary of the proof of Kneser's finiteness theorem

A system of spheres in a smooth three-manifold `N` is given by a smooth function `h` whose zero
set is compact, regular and made of spheres; the pieces of the system are the components of
`0 ≤ h`.  A piece is planar when a neighbourhood of it embeds in space; it is two-trivial when its
fundamental group has no nontrivial homomorphism to the group of order two.  The good pieces in a
mesh are those inside it which are two-trivial and not planar; Kneser's theorem bounds their
number in terms of the mesh alone.

* `KneserMilnor.IsSphereSystem h`, `KneserMilnor.piece h x`.
* `KneserMilnor.IsPlanar P`, `KneserMilnor.IsTwoTrivial P`, `KneserMilnor.goodPieces K φ h`.
* `KneserMilnor.crossingNumber K f`: the zeros of `f` on the edges of `K`.
* `KneserMilnor.HasDiscRims K f`: in each tetrahedron the zeros that reach the boundary are discs.
* `KneserMilnor.HasNormalTrace K f`: no component of the zeros on a triangle returns to a side.
-/

open Set Metric Filter Topology Geometry
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

section Space

variable {X : Type*} [TopologicalSpace X]

/-- A set is planar when an open neighbourhood of it has an open embedding in space. -/
def IsPlanar (P : Set X) : Prop :=
  ∃ U, IsOpen U ∧ P ⊆ U ∧ ∃ f : X → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding (U.domRestrict f)

/-- A set is two-trivial when its fundamental groups have only the trivial homomorphism to the
group of order two. -/
def IsTwoTrivial (P : Set X) : Prop :=
  ∀ x : P, Subsingleton (FundamentalGroup P x →* Multiplicative (ZMod 2))

/-- A subset of a planar set is planar. -/
theorem IsPlanar.mono {P Q : Set X} (hQ : IsPlanar Q) (hPQ : P ⊆ Q) : IsPlanar P :=
  let ⟨U, hU, hQU, hf⟩ := hQ
  ⟨U, hU, hPQ.trans hQU, hf⟩

/-- The piece of the side `0 ≤ h` at the point `x`. -/
def piece (h : X → ℝ) (x : X) : Set X :=
  connectedComponentIn {y | 0 ≤ h y} x

end Space

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A smooth function with compact regular zero set each component of which is a sphere. -/
structure IsSphereSystem (h : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  regular : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0
  isCompact_zeros : IsCompact {x | h x = 0}
  nonempty_homeomorph_sphere : ∀ x, h x = 0 →
    Nonempty (connectedComponentIn {y | h y = 0} x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The good pieces of a system in the mesh: two-trivial, not planar and inside the mesh. -/
def goodPieces (K : SimplicialComplex ℝ E) (φ : E → N) (h : N → ℝ) : Set (Set N) :=
  {P | (∃ x, 0 ≤ h x ∧ P = piece h x) ∧ P ⊆ interior (φ '' K.space) ∧ IsTwoTrivial P ∧
    ¬IsPlanar P}

/-- The number of zeros of `f` on the edges of the complex. -/
def crossingNumber (K : SimplicialComplex ℝ E) (f : E → ℝ) : ℕ :=
  {x | f x = 0 ∧ ∃ s ∈ K.faces, s.card = 2 ∧ x ∈ convexHull ℝ (s : Set E)}.ncard

/-- In each tetrahedron every component of the zeros that meets its boundary is a disc which
meets the boundary exactly in its rim. -/
def HasDiscRims (K : SimplicialComplex ℝ E) (f : E → ℝ) : Prop :=
  ∀ s ∈ K.faces, s.card = 4 → ∀ x ∈ {y | f y = 0} ∩ convexHull ℝ (s : Set E),
    (∃ v ∈ s, x ∈ convexHull ℝ ((s : Set E) \ {v})) →
      ∃ e : closedBall (0 : ℂ) 1 ≃ₜ connectedComponentIn
          ({y | f y = 0} ∩ convexHull ℝ (s : Set E)) x,
        ∀ z, (∃ v ∈ s, (e z).1 ∈ convexHull ℝ ((s : Set E) \ {v})) ↔ ‖z.1‖ = 1

/-- No component of the zeros on a triangle has two points on one side. -/
def HasNormalTrace (K : SimplicialComplex ℝ E) (f : E → ℝ) : Prop :=
  Canon.Chartwise.HasNormalTraces K (fun _ => f) 1

end Manifold

end KneserMilnor
