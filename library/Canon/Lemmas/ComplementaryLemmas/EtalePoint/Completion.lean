import Canon.AlgebraicGeometry.EtaleCohomology.Morphism

/-!
# Completions of a point

The spectrum of a field is a complete variety over this field, and it is its only completion.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComplementaryLemmas.EtalePoint

variable {k : Type u} [Field k] {U X : Scheme.{u}}

/-- A point is a complete variety. -/
theorem isCompleteVariety_of_isIso (f : X ⟶ Spec (.of k)) [IsIso f] : IsCompleteVariety f := by
  have h : GeometricallyReduced f := ⟨fun {K} _ {W} y fst snd h => by
    have : IsIso snd := h.isIso_snd_of_isIso
    exact isReduced_of_isOpenImmersion snd⟩
  have : IsPrevariety f := by constructor
  exact { isClosedMap_snd g _ _ := (pullback.snd f g).homeomorph.isClosedMap }

/-- A point is its own completion. -/
theorem isIso_of_isCompletion (j : U ⟶ X) (f : X ⟶ Spec (.of k)) [h : IsCompletion j f]
    [IsIso (j ≫ f)] : IsIso j := by
  have := h.isOpenImmersion
  have := h.isCompleteVariety
  have : IsClosedImmersion j := .of_comp j f
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨Set.range_eq_univ.1 ?_⟩⟩
  rw [← j.isClosedEmbedding.isClosed_range.closure_eq, h.denseRange.closure_eq]

end ComplementaryLemmas.EtalePoint
