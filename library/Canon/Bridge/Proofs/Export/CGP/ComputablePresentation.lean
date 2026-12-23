/-
Computable presentations from a given surgery presentation.
-/
import Canon.Bridge.Proofs.CGP.PresentationReading
import Canon.Bridge.Proofs.CGP.PresentationExistence
import Canon.Bridge.Proofs.CGP.State.Value.Presentation

/-!
# From a presentation to a computable one

A presentation of a compatible triple, read in the other part of the library, is either empty with a
projective colour or can be moved to one with no integral colour on its link.

## Main results

* `Export.exists_computable_presentation`
* `Export.exists_presentationColouring`
-/

open CategoryTheory Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Export

open AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB CGP

attribute [local instance] Bridge.weightRibbon


universe u

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {T : InManifold (WeightModuleB r) o}

/-- A presented compatible triple with a class that is not integral on some closed curve has an
empty link and a projective colour, or another presentation whose link is not empty and has no
integral colour. -/
theorem exists_computable_presentation
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsPresentationColouring Tb φ Λ κ T w g) (hc : IsCompatible r T w)
    (hw : ∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    (n = 0 ∧ ∃ (e : Set M) (X : WeightModuleB r), T.IsEdge e X ∧ Projective X) ∨
      ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
        (Tb' : Knot.Tube L') (φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (Λ' : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
        (κ' : Fin n' → Fin Λ'.graph.ribbons)
        (g' : Fin Λ'.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        IsPresentationColouring Tb' φ' Λ' κ' T w g' ∧ n' ≠ 0 ∧
          ∀ i (k : ℤ), g' (κ' i) ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨P, rfl⟩ : ∃ P : InManifold.Drawing (WeightModuleB r) o, P.graph = T :=
    ⟨h.1.drawing, h.1.drawing_graph⟩
  obtain ⟨X₀, e, he⟩ := exists_smallModel o
  obtain ⟨R⟩ := P.diagram.exists_realisation
  obtain ⟨θ, hK, hθ, hY⟩ := exists_compatible_colouredTriple he P R
    (weightLabelling P.diagram.colouring) (fun _ => rfl) hc
  let G₀ := R.embedded (weightLabelling P.diagram.colouring) (P.isEmbeddingOn_comp e.symm)
    P.support_subset_nhd P.diagram.not_isFree_empty
  let Y : Canon.ColouredTriple r := ⟨X₀, G₀.1, G₀.2, θ⟩
  have hω : ∃ γ : C(Circle, ↥Y.graph.imageᶜ),
      ∀ m : ℤ, Y.omega (Canon.loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ) := by
    obtain ⟨γ, hγ⟩ := hw
    refine ⟨⟨fun z => ⟨e.symm (γ z), fun h => (γ z).2 (hK.le ⟨_, h, e.apply_symm_apply _⟩)⟩,
      (e.symm.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩,
      fun m => ?_⟩
    rw [show Y.omega = θ from rfl, hθ _ γ fun z => (e.apply_symm_apply _).symm]
    exact hγ m
  obtain ⟨R'⟩ := h.1.rest.exists_realisation
  obtain ⟨τ, σ, hτ, hg⟩ := h.1.exists_gluing_copy he
  have hG : IsReadingGraph (Y := Y) h.1 e (h.1.readingGraph R') :=
    h.1.isReadingGraph R' P rfl R (Y := Y) e rfl
  have hR := IsReadingGraph.isReadBy (Y := Y) (h := h) hG hK hθ
  rcases hR.exists_isReadBy_computable hg hτ hY hω with
    ⟨⟨s, hs⟩, hn⟩ | ⟨L', τ', ψ', σ', G', g', hn, hτ', hg', hR', hgI⟩
  · rw [Diagram.Realisation.strandColour_embedded] at hs
    exact Or.inl ⟨hn, _, _, ⟨P, _, rfl, rfl, rfl⟩, (Bridge.projective_toOtherObj_iff _).1 hs⟩
  · obtain ⟨Lk, Tb', φ', Λ', κ', k, hk, hval, -⟩ :=
      exists_presentation_of_isReadBy he P hK hθ hτ' hg' hR'
    refine Or.inr ⟨_, Lk, Tb', φ', Λ', κ', k, hk, hn, fun i m => ?_⟩
    obtain ⟨j, hj⟩ := hval i
    rw [hj]
    exact hgI j m

omit [r.AtLeastTwo] in
/-- A ribbon graph with a class in a connected closed manifold has a surgery presentation with its
induced colouring. -/
theorem exists_presentationColouring [ConnectedSpace M]
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
      (κ : Fin n → Fin Λ.graph.ribbons)
      (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsPresentationColouring Tb φ Λ κ T w g := by
  obtain ⟨n, L, Tb, φ, Λ, κ, h⟩ := exists_isSurgeryPresentation T
  obtain ⟨g, hg⟩ := h.exists_colouring w
  exact ⟨n, L, Tb, φ, Λ, κ, g, hg⟩

end Export
