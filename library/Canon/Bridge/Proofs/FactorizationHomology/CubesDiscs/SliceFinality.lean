import Canon.Bridge.Proofs.FactorizationHomology.Agree.FinalSlices
import Canon.Bridge.Proofs.FactorizationHomology.Finality.Diagonal

/-!
# Siftedness of slices along final maps

A map of small quasicategories which is an equivalence on maps out of the vertices with a property
into them and into a vertex, and essentially surjective between these vertices, maps the part of
the slice over the vertex to that over its image in two final steps.  So the diagonal property
which gives siftedness holds for both parts or for neither.

## Main results

* `SSet.isDiagonalEquivalence_sliceToPart_iff`
-/

open CategoryTheory Simplicial Opposite

namespace SSet

/-- Parts of slices corresponding under a map final between them have the diagonal property
together. -/
theorem isDiagonalEquivalence_sliceToPart_iff {X Z : SSet.{0}} [Quasicategory X] [Quasicategory Z]
    {P : X _⦋0⦌ → Prop} {Q : Z _⦋0⦌ → Prop} {f : X ⟶ Z} (hPQ : ∀ a, P a → Q (f.app _ a))
    {x : X _⦋0⦌}
    (hf : ∀ (a : (Δ[0] : SSet.{0}) ⟶ X) (b : X _⦋0⦌), P (yonedaEquiv a) → P b →
      Canon.IsWeakEquivalence (fibreMap f a b))
    (hx : ∀ a : (Δ[0] : SSet.{0}) ⟶ X, P (yonedaEquiv a) →
      Canon.IsWeakEquivalence (fibreMap f a x))
    (hs : ∀ q, Q q → ∃ (a : X _⦋0⦌) (e : Edge q (f.app _ a)), P a ∧ IsEquivalenceEdge_o e) :
    IsDiagonalEquivalence (sliceToPart P x) ↔
      IsDiagonalEquivalence (sliceToPart Q (f.app _ x)) := by
  have := quasicategory_fullSubcomplex (X := X) P
  have := quasicategory_fullSubcomplex (X := Z) Q
  have hp : IsRightFibration_o (sliceToPart Q (f.app _ x)) := isRightFibration_sliceToPart _
  have hpB : IsRightFibration_o (pulledSliceBase f hPQ x) :=
    hp.of_isPullback (baseChange.isPullback _ _).flip
  refine Iff.trans ?_ (isDiagonalEquivalence_baseChange_iff (isHomEquivalence_fullPartMap f hPQ hf)
    (isEssentiallySurjective_fullPartMap f hPQ hs) hp)
  exact IsDiagonalEquivalence.iff_of_final hpB (toPulledSlice f hPQ x)
    (isWeakEquivalence_baseChange_fibrewise hpB _ (isRightFibration_sliceToPart x) fun a ↦
      isWeakEquivalence_fibre_toPulledSlice f hPQ x a
        (hx _ (prop_of_mem_fullSubcomplex (yonedaEquiv a).2)))

end SSet
