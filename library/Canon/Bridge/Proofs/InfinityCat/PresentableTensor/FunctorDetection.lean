import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FunctorEvaluation
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Proofs.DetectionTransfer

/-!
# Detection of invertible edges between functors

If a small set of compact objects of a cocomplete quasicategory `E` detects invertible edges
through the slices under its members, then so does a small set of compact objects of `Fun(J, E)`,
for a small quasicategory `J`: the extensions from the vertices of `J` of the given objects.

See more: Lurie, *Higher topos theory*, Proposition 5.5.3.6.

## Main results

* `InfinityCat.exists_small_compact_detecting_functors`: the detecting set of functors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J E : SSet.{u}} [Quasicategory E]

/-- If the slices under a small set of compact objects of `E` detect invertible edges, so do the
slices under a small set of compact objects of `Fun(J, E)`. -/
theorem exists_small_compact_detecting_functors [Quasicategory J]
    (hJ : ∀ n, Small.{w} (J.obj n)) (hE : IsCocomplete.{w} E) {κ : Cardinal.{w}}
    (S : Set (E _⦋0⦌)) [Small.{w} S] (hS : ∀ s ∈ S, IsCardinalCompact.{w} κ s)
    (hdet : ∀ {a b : E _⦋0⦌} (e : Edge a b), (∀ s ∈ S, SolvesBoxes
      (altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ E))
      (SSet.yonedaEquiv.symm e.edge)) → IsInvertibleEdge e) :
    ∃ T : Set (((ihom J).obj E) _⦋0⦌), Small.{w} T ∧ (∀ t ∈ T, IsCardinalCompact.{w} κ t) ∧
      ∀ {a b : ((ihom J).obj E) _⦋0⦌} (e : Edge a b), (∀ t ∈ T, SolvesBoxes
        (altSlice.forget (SSet.const t : (Δ[0] : SSet.{u}) ⟶ (ihom J).obj E))
        (SSet.yonedaEquiv.symm e.edge)) → IsInvertibleEdge e := by
  obtain ⟨T, hT, hTc, hTF⟩ := exists_small_compact_functors hJ hE S hS
  refine ⟨T, hT, hTc, fun {a b} e he => (isInvertibleEdge_iff_isIso_class e).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk (E := (ihom J).obj E) e).1
      (isInvertibleEdge_of_components e fun j => ?_))⟩
  obtain ⟨F, adj, hF⟩ := hTF j
  have hj : InfinityCat.IsInvertibleEdge (e.map (SSet.evalAt E j)) := hdet _ fun s hs => by
    have := adj.solvesBoxes_map s (he _ (hF s hs))
    rwa [SSet.yonedaEquiv_symm_comp] at this
  exact (SSet.isInvertibleEdge_iff_isIso_homMk (e.map (SSet.evalAt E j))).2
    ((isInvertibleEdge_iff_isIso_class (e.map (SSet.evalAt E j))).1 hj)

end InfinityCat
