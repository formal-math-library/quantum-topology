/-
The map of an isotopy of the plane is an isomorphism of complexes.
-/
import Canon.Bridge.Proofs.KhRTwo.Compare
import Canon.FoamCategories.Ball.Proofs.LocalMapsCarriers
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Bridge.Passing
import Canon.Lemmas.FloerLinks.EventValues.Proofs.DrawnDirection
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Existence
import Canon.Lemmas.FurtherProofs.OuterPassing.Proofs.Crossings

/-!
# Maps of isotopies of the plane

Carried along by an isotopy, a diagram is drawn on the link at the end, where the map of the isotopy
compares it with the diagram there.

## Main definitions

* `KhRTwo.movedDrawing`: the carried diagram.

## Main results

* `KhRTwo.isCrossPoint_of_planar`: crossings go where the isotopy carries them.
* `KhRTwo.exists_inverse_of_planar`: the map has an inverse.
-/

noncomputable section

open Set FoamCat GlFoam
open FloerLinks FloerLinks.TraceMatching
open scoped Manifold

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
  {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hE : IsTracedBy X Y E Φ)
  (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (H t))
  (h0 : EqOn (H 0) X.chart (diagramSupport X.diagram))

/-- The diagram at the start, drawn on the link at the end. -/
def movedDrawing : LocalMaps.Drawn (MovieUnique.placed Y).link where
  diagram := X.diagram
  uncoloured := X.uncoloured
  apart := X.apart
  chart := H 1
  draws := by
    have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hs := EventValues.isSliceAt_of_draws hE (hdraw 0 (left_mem_Icc.2 zero_le_one)) h0 h01
    exact (LocalMaps.carries_of_isSliceAt hs E.toSlab.slice_one
      (hdraw 1 h01).2.1.choose_spec.isGeneric_toPeriodOne (MovieUnique.placed Y).drawing.generic
      _ _).1 ((Knot.Link.ofPeriodOne_toPeriodOne (Φ 1)).symm ▸ hdraw 1 h01)

variable {N : ℕ} {ψ : PlaneIsotopy}
  {σ : Fin X.diagram.numCrossings ≃ Fin Y.diagram.numCrossings}
  {F : GradedChainMap N X.diagram Y.diagram 0} (hF : IsTracingMap ψ σ F)
  (h1 : EqOn (H 1) (fun x => Y.chart (ψ.toFun 1 x)) (markedSupport X.diagram))

include h1 in
/-- Plain points go where the isotopy carries them. -/
theorem follows_movedDrawing :
    Follows (movedDrawing hE hdraw h0) (LocalMaps.ofDrawnLink Y) ψ := fun x hx => by
  have h : H 1 x = Y.chart (ψ.toFun 1 x) := h1 (.inr hx)
  show JoinedIn (H 1 '' freeSupport X.diagram) (H 1 x) (Y.chart (ψ.toFun 1 x))
  rw [← h]
  exact JoinedIn.refl ⟨x, plainSupport_subset_freeSupport hx, rfl⟩

include hE hdraw h0 hF h1 in
/-- **Crossings go where the isotopy carries them.** -/
theorem isCrossPoint_of_planar {c : Fin X.diagram.numCrossings} {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint X.diagram c p) :
    Placement.IsCrossPoint Y.diagram (σ c) (Y.chart.symm (H 1 p)) :=
  OuterPassing.isCrossPoint_of_follows (A := movedDrawing hE hdraw h0)
    (B := LocalMaps.ofDrawnLink Y) (isTraceMap_of_isTracingMap hF)
    (follows_movedDrawing hE hdraw h0 h1) hp

include hE hdraw h0 hF h1 in
/-- **The map of an isotopy has an inverse.** -/
theorem exists_inverse_of_planar : ∃ G : GradedChainMap N Y.diagram X.diagram 0,
    (∀ i x, G.toFun i (F.toFun i x) = x) ∧ ∀ i y, F.toFun i (G.toFun i y) = y := by
  set A := movedDrawing hE hdraw h0
  obtain ⟨φ, hφ⟩ := (hasComparisons N).exists_comparison (MovieUnique.placed Y).drawing.generic
    (LocalMaps.ofDrawnLink Y) A
  obtain ⟨ω, τ, G, hG, hω, -⟩ := exists_follower hφ
  have hF' := isTraceMap_of_isTracingMap hF
  have hψ : Follows A (LocalMaps.ofDrawnLink Y) ψ := follows_movedDrawing hE hdraw h0 h1
  exact ⟨G, fun i => LinearMap.congr_fun
      (compose_follower_eq_id (A := A) (B := LocalMaps.ofDrawnLink Y) hF' hψ hG hω i),
    fun i => LinearMap.congr_fun
      (compose_follower_eq_id (A := LocalMaps.ofDrawnLink Y) (B := A) hG hω hF' hψ i)⟩

end KhRTwo

end
