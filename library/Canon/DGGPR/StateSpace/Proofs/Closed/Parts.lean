import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Bridge.Proofs.CGP.Graph.Recolour
import Canon.Bridge.Proofs.CGP.PresentationExistence
import Canon.DGGPR.Proofs.ClosedInvariant.PartProduct
import Canon.DGGPR.Proofs.ClosedInvariant.TradeModel
import Canon.Lemmas.CGP.PresentationDiffeomorphic
import Canon.Lemmas.DGGPR.Bichrome.Parts
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph

/-!
# Surgery presentations of closed bichrome cobordisms

A bichrome graph in a connected closed cobordism has a surgery presentation by a bichrome graph in
space with a red link.

## Main results

* `CGP.IsSurgeryPresentation.recolourAnnuli`: the link may have any colours.
* `DGGPR.IsBichrome.exists_isSurgeryPresentation`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

/-- The link of a surgery presentation may have any colours. -/
theorem CGP.IsSurgeryPresentation.recolourAnnuli {K : Type u} [Category.{v} K]
    [MonoidalCategory K] [RightRigidCategory K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {G : Diagram (Boundary.empty : Boundary K) Boundary.empty} {κ : Fin n → Fin G.graph.ribbons}
    {T : InManifold K o} (h : CGP.IsSurgeryPresentation Tb φ G κ T) (V : Fin n → K) :
    CGP.IsSurgeryPresentation Tb φ (G.recolourAnnuli (fun j => (h.2.2.1 j).1) V) κ T := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (congrArg _ (Prod.ext (Set.ext fun z => ?_)
    (G.figure_recolourAnnuli h.2.1 _ V).1.symm))⟩
  rw [(G.figure_recolourAnnuli h.2.1 (fun j => (h.2.2.1 j).1) V).2]
  refine ⟨fun ⟨hz, hne⟩ => ⟨⟨_, hz, Or.inl ⟨fun j s _ => hne j s, rfl⟩⟩, hne⟩, ?_⟩
  rintro ⟨⟨X, hz, ⟨-, e⟩ | ⟨j, s, -, e, -⟩⟩, hne⟩
  · exact ⟨by rw [← e] at hz; exact hz, hne⟩
  · exact (hne j s e).elim

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- **A bichrome graph in a connected closed cobordism has a surgery presentation** by a bichrome
graph in space, which has a red link and the colours of the graph. -/
theorem IsBichrome.exists_isSurgeryPresentation {S : DecoratedSurface (BichromeColour C)}
    (hS : S = DecoratedSurface.empty) {X : DecoratedCobordism S S}
    [ConnectedSpace X.toBordismB.carrier] (hX : IsBichrome i X.graph.diagram)
    {T : InManifold (BichromeColour C) X.toBordismB.orientation} (hT : X.HasClosedGraph T) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X.toBordismB.carrier)
      (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty)
      (κ : Fin n → Fin G.graph.ribbons), CGP.IsSurgeryPresentation Tb φ G κ T ∧
        (∀ j, G.colouring.ribbon (κ j) = red C) ∧ IsBichrome i G ∧
        ∀ z ∈ T.figure.1, ∃ r, G.colouring.ribbon r = z.2.2.2 := by
  subst hS
  obtain ⟨N, f, hf⟩ := Spanning.exists_closedModel X.toBordismB
  have : ConnectedSpace N.carrier := f.surjective.connectedSpace f.continuous
  obtain ⟨n, L, Tb, φ, G, κ, h⟩ := CGP.exists_isSurgeryPresentation (T.mapDiffeomorph f hf)
  have h₁ := h.comp_diffeomorph f.symm hf.diffeomorph_symm
  rw [RibbonSkein.EmbeddedRibbonGraph.mapDiffeomorph_symm_mapDiffeomorph] at h₁
  have hann : ∀ j, G.graph.annular (κ j) = true := fun j => (h.2.2.1 j).1
  have h₂ : CGP.IsSurgeryPresentation Tb _ (G.recolourAnnuli hann fun _ => red C) κ T :=
    h₁.recolourAnnuli fun _ => red C
  have hred : ∀ j, (G.recolourAnnuli hann fun _ => red C).colouring.ribbon (κ j) = red C :=
    fun j => G.annuliColours_apply h.2.1 (fun _ => red C) j
  refine ⟨n, L, Tb, _, G.recolourAnnuli hann fun _ => red C, κ, h₂, hred,
    hX.of_isSurgeryPresentation hT h₂ hred, fun z hz => ?_⟩
  rw [h₂.2.2.2] at hz
  obtain ⟨_, ⟨⟨r, s, -, a, -, b, -, c, rfl⟩, -⟩, rfl⟩ := hz
  exact ⟨r, rfl⟩

end DGGPR

end
