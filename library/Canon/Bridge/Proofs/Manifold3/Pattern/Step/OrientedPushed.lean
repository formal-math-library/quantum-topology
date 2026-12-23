/-
Pushed triangulations in step with an oriented triangulation of a cut surface.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.BandOrientation
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.BandTriangulationExists

/-!
# Oriented pushed triangulations exist

An oriented triangulation of the surface of a cut has a subdivision with a band whose corners go
round in the positive sense.  The band lifts to the cover, and the triangulation at its spots,
placed above it, follows the orientation.

## Main results

* `Manifold3.Pattern.Stage.exists_oriented_pushed`: **the pushed triangulation with its
  orientation**, for a stage, a cut and an oriented triangulation of its surface.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F}

/-- **A stage and a cut have a pushed triangulation in step with each oriented triangulation of
the surface.** -/
theorem Stage.exists_oriented_pushed [T2Space X] [CompactSpace X] [T2Space W]
    [LocallyCompactSpace W] [LocallyPathConnectedSpace W] (st : Stage m p G D) (c : Cut m m')
    (hp : Canon.IsUniversalCover p) (hX : IsTopologicalManifold 3 X) {ι : Type} [Fintype ι]
    [DecidableEq ι] {L : AbstractSimplicialComplex ι} (e₀ : L.stdRealization ≃ₜ c.C.surface)
    {R T : Set (Finset ι)} (hRT : ∀ s ∈ R ∪ T, s ∈ L.faces ∧ s.card = 2) (hd : Disjoint R T)
    (hR : Subtype.val '' (e₀ '' complexPart R) = c.C.surface ∩ boundary 3 X)
    (hT : m'.traces = closure (c.q ⁻¹' (m.traces \ c.C.surface)) ∪
      c.q ⁻¹' (Subtype.val '' (e₀ '' complexPart T)))
    (hV : c.q '' (m'.vertices ∩ (c.A ∪ c.B)) ⊆ range fun i => (e₀ (L.vertex i) : X))
    {O : ι → ι → ι → Prop} (hO : FinePattern.IsOrientation L.faces O)
    (hco : ∀ a b d d', O a b d → O a b d' → d = d') :
    ∃ (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e) (Pos : Type)
      (_ : Fintype Pos) (b : Pos → τ.Vertex) (next : Equiv.Perm Pos)
      (hb : IsBoundary (smallFaces τ.K) b next),
      {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
          complexPart τ.R ∧
        (∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a) ∧
        ∃ A : τ.Pushed S hb hp, Nonempty (A.Orientation e₀ R T O) := by
  obtain ⟨M, Q, hQ, hQco, hσ, hQr⟩ := c.exists_oriented_bandTriangulation hX
    (P := st.placeMarks) (st.finite_image_place_inter c) e₀ hRT hd hR hT hV hO hco
  obtain ⟨S⟩ := exists_liftedSurface c.C st.deck M.triangulation.K M.triangulation.e hp c.injective
  obtain ⟨S₁⟩ := exists_liftedSurface c.C st.deck (cliqueComplex M.graph) M.e hp c.injective
  exact ⟨M.triangulation, S, M.collar.Spot, Fintype.ofFinite _, _, _, M.isBoundary, M.rim_spots,
    M.exists_spot_eq, M.pushed S₁ S hp hX, M.nonempty_orientation S₁ S hp hX e₀
      (fun u hu => (hRT u (.inr hu)).2) hQ hQco hσ hQr⟩

end Manifold3.Pattern

end
