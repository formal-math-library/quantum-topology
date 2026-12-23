/-
Orientations of the triangulation of a new surface that follow one of the surface of its cut.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.PushedDrawing
import Canon.Lemmas.Combinatorics.FinePattern.RefinedOrientation

/-!
# Oriented pushed triangulations

The left sides along a new surface are fixed by an orientation of a triangulation of it that the
cut has.  The triangulation placed above the band is oriented in step with that one: its boundary
goes forward along the edges of the rim, and pushed above the band each trace edge, with the
segment in the band below an end on the boundary, lies along a trace edge with the triangle on the
same side.

## Main definitions

* `Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation`: such an orientation.

This file contains auxiliary definitions only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p}

attribute [local instance] Pushed.decEq

/-- An orientation of the triangulation above a band that follows the orientation `O` of a
triangulation of the surface with rim edges `R` and trace edges `T`. -/
structure Pushed.Orientation (A : τ.Pushed S hb hp) {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : AbstractSimplicialComplex ι} (e₀ : L.stdRealization ≃ₜ c.C.surface)
    (R T : Set (Finset ι)) (O : ι → ι → ι → Prop) where
  /-- The positive triangles. -/
  positive : τ.Vertex → τ.Vertex → τ.Vertex → Prop
  /-- It is an orientation. -/
  isOrientation : FinePattern.IsOrientation (smallFaces τ.K) positive
  /-- It is coherent. -/
  coherent : ∀ u v w w', positive u v w → positive u v w' → w = w'
  /-- The boundary is followed by positive triangles. -/
  positive_next : ∀ y, ∃ w, positive (b y) (b (next y)) w
  /-- Each step along the boundary goes forward in a positive edge of the rim. -/
  rim : ∀ y, ∃ i j k, O i j k ∧ ({i, j} : Finset ι) ∈ R ∧
    FollowsOn (fun x => e₀.symm (τ.e x)) τ.R R (b y) (b (next y)) i j
  /-- Where a point is once pushed. -/
  pushed : τ.K.stdRealization → L.stdRealization
  /-- It is the image of the push. -/
  pushed_eq : ∀ x : τ.K.stdRealization, ∀ z, p z = τ.e x →
    p (A.base.pushMap A.collar z) = e₀ (pushed x)
  /-- Pushed, it refines the orientation along the traces. -/
  refines : IsRefinedOrientation pushed ∅ τ.T ∅ T positive O
  /-- The segment in the band below the end of a trace edge goes on in the same edge, with the
  positive triangle of that edge before it along the rim and the other one after it. -/
  germ : ∀ (y : G × Pos) u, ({b y.2, u} : Finset τ.Vertex) ∈ τ.T →
    ∃ i j, ({i, j} : Finset ι) ∈ T ∧
      (∀ x : τ.K.stdRealization, (x : τ.Vertex → ℝ) ∈ closedFace {b y.2, u} →
        (pushed x : ι → ℝ) ∈ closedFace {i, j}) ∧
      (pushed (τ.K.vertex (b y.2)) : ι → ℝ) j < (pushed (τ.K.vertex u) : ι → ℝ) j ∧
      (∃ k, O i j k ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ r in 𝓝[<] (t * A.time y),
        ∃ z : L.stdRealization, p (A.base.bandChart A.collar (A.foot y) (r, t)) = e₀ z ∧
          (z : ι → ℝ) ∈ closedFace {i, j, k} ∧ (z : ι → ℝ) k ≠ 0) ∧
      (∃ k, O j i k ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ r in 𝓝[>] (t * A.time y),
        ∃ z : L.stdRealization, p (A.base.bandChart A.collar (A.foot y) (r, t)) = e₀ z ∧
          (z : ι → ℝ) ∈ closedFace {j, i, k} ∧ (z : ι → ℝ) k ≠ 0) ∧
      ∃ γ : ℝ → L.stdRealization,
        (∀ t ∈ Icc (0 : ℝ) 1, (γ t : ι → ℝ) ∈ closedFace {i, j} ∧
          p (A.base.bandChart A.collar (A.foot y) (t * A.time y, t)) = e₀ (γ t)) ∧
        StrictMonoOn (fun t => (γ t : ι → ℝ) j) (Icc 0 1) ∧
        γ 1 = pushed (τ.K.vertex (b y.2))

end Cut.Triangulation

end Manifold3.Pattern

end
