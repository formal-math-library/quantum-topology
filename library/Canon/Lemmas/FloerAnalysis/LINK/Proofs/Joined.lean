/-
Every diagram of a link with one pair on every component leads to a presentation of the link.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareLeads
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareMain
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotConnected

/-!
# Diagrams of a link are joined to grid presentations

A numbered diagram of a link in the three-sphere with the pair `i` on the component `i` is placed
for the link in a model of the sphere.  Moves and free stabilisations lead it across the bends to
the side of the Clifford node, there into grid position, and from there to the torus diagram of a
grid presentation of the link (Manolescu, Ozsváth and Sarkar, Section 3).

## Main results

* `FloerAnalysis.Link.LinkPointed.IsDiagramOfLink.map_diffeomorph`: diagrams carried along.
* `FloerAnalysis.Link.exists_leadsToPresentation`: the chain to a presentation.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.Link

open Canon MOV

/-- A numbered diagram of a link is one of the image link under a diffeomorphism which preserves
orientation. -/
theorem LinkPointed.IsDiagramOfLink.map_diffeomorph {M M' : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
    [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {k r : ℕ}
    {P : LinkPointed k} {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
    {L : Knot.Link (𝓡 3) M r} {comp : Fin k → Fin r} (h : P.IsDiagramOfLink o L comp)
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (hΦ : o.Preserves o' Φ) :
    P.IsDiagramOfLink o' (L.mapDiffeo Φ) comp := by
  obtain ⟨H₁, H₂, ι, hc, hl, hwz⟩ := h
  refine ⟨_, _, Φ ∘ ι, hc.map_diffeomorph Φ hΦ,
    hl.map_homeomorph Φ.toHomeomorph fun _ _ => rfl, fun i => ?_⟩
  obtain ⟨⟨s, hs⟩, t, ht⟩ := hwz i
  exact ⟨⟨s, congrArg Φ hs⟩, t, congrArg Φ ht⟩

/-- **Moves and free stabilisations lead from every diagram with one pair on every component to
the torus diagram of a presentation.** -/
theorem exists_leadsToPresentation {l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} (P : LinkPointed l)
    (hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id) : LeadsToPresentation L P := by
  obtain ⟨M, Φ, hΦ⟩ := exists_smallModel (Manifold.sphereOrientation 3)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  have : ConnectedSpace M.carrier := Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨N, ι₀, hι, hgrid⟩ := exists_squareFrame Φ hΦ
  obtain ⟨U, e, h⟩ := LinkPointed.exists_isPlacedFor_of_isDiagramOfLink injective_id
    (hP.map_diffeomorph Φ hΦ)
  obtain ⟨k₁, Q₁, comp₁, L₁, e₁, hs₁, hL₁, h₁⟩ := h.exists_leadsTo_lowSide surjective_id N
  obtain ⟨k₂, Q₂, comp₂, L₂, e₂, π, χ, ρ, ξ, η, hs₂, hL₂, h₂, hgp⟩ :=
    exists_gridPosition_of_isPlacedFor hι h₁
  exact leadsToPresentation_of_gridPosition hι hgrid (hs₁.trans hs₂) (hL₁.trans hL₂) h₂ hgp

end FloerAnalysis.Link

end
