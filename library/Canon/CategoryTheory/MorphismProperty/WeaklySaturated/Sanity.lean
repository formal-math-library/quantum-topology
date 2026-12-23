import Canon.CategoryTheory.MorphismProperty.WeaklySaturated
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

namespace CategoryTheory.MorphismProperty

universe w v u

variable {C : Type u} [Category.{v} C]

/-- Degenerate case (`α = 0`, `S = ⊥`): the transfinite pushouts of the empty collection of
morphisms are exactly the isomorphisms. -/
theorem transfinitePushouts_bot :
    transfinitePushouts.{w} (⊥ : MorphismProperty C) = isomorphisms C := by
  apply le_antisymm
  · change transfiniteCompositions.{w} (⊥ : MorphismProperty C).pushouts ≤ isomorphisms C
    rw [transfiniteCompositions_le_iff, pushouts_le_iff]
    exact bot_le
  · intro X Y f (hf : IsIso f)
    exact transfiniteCompositionsOfShape_le_transfiniteCompositions _ (Shrink.{w} (Fin 1)) _
      ((((TransfiniteCompositionOfShape.id _ X).ofArrowIso
        (Arrow.isoMk (Iso.refl X) (asIso f))).ofOrderIso
          (orderIsoShrink.{w} (Fin 1)).symm).mem)

/-- Characterisation (`α = 1`): every pushout of a morphism in `S` is a transfinite pushout of
morphisms in `S`. -/
theorem pushouts_le_transfinitePushouts (S : MorphismProperty C) :
    S.pushouts ≤ transfinitePushouts.{w} S :=
  le_transfiniteCompositions _

/-- Characterisation (`α = 2`): the composite of two morphisms in `S` is a transfinite pushout
of morphisms in `S`. -/
theorem comp_mem_transfinitePushouts (S : MorphismProperty C) {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (hf : S f) (hg : S g) : transfinitePushouts.{w} S (f ≫ g) :=
  transfiniteCompositionsOfShape_le_transfiniteCompositions _ (Shrink.{w} (Fin 3)) _
    (((TransfiniteCompositionOfShape.ofComp f g (S.le_pushouts f hf)
      (S.le_pushouts g hg)).ofOrderIso (orderIsoShrink.{w} (Fin 3)).symm).mem)

/-- Non-instance: in a nonempty category the empty collection of morphisms is not weakly
saturated, since an identity is a transfinite pushout of length zero. -/
theorem not_isStableUnderTransfinitePushouts_bot [Nonempty C] :
    ¬ IsStableUnderTransfinitePushouts.{w} (⊥ : MorphismProperty C) := by
  intro h
  obtain ⟨X⟩ := ‹Nonempty C›
  have hX : transfinitePushouts.{w} (⊥ : MorphismProperty C) (𝟙 X) := by
    rw [transfinitePushouts_bot]
    exact (isomorphisms C).id_mem X
  exact h.transfinitePushouts_le (𝟙 X) hX

/-- The isomorphisms form a weakly saturated collection: stable under transfinite pushouts and
under retracts. -/
theorem isomorphisms_isStableUnderTransfinitePushouts :
    IsStableUnderTransfinitePushouts.{w} (isomorphisms C) ∧
      (isomorphisms C).IsStableUnderRetracts := by
  refine ⟨⟨?_⟩, inferInstance⟩
  change transfiniteCompositions.{w} (isomorphisms C).pushouts ≤ isomorphisms C
  rw [transfiniteCompositions_le_iff, pushouts_le_iff]

/-- Characterisation (Lurie, DAG X, Proposition 1.4.9, as a check): for every collection `T`,
the maps having the left lifting property against `T` form a weakly saturated collection:
they are stable under transfinite compositions of pushouts and under retracts. -/
theorem llp_isStableUnderTransfinitePushouts (T : MorphismProperty C) :
    IsStableUnderTransfinitePushouts.{w} T.llp ∧ T.llp.IsStableUnderRetracts := by
  refine ⟨⟨?_⟩, inferInstance⟩
  change transfiniteCompositions.{w} T.llp.pushouts ≤ T.llp
  rw [transfiniteCompositions_le_iff, pushouts_le_iff]

/-- Characterisation: a collection stable under transfinite pushouts is stable under cobase
change (pushouts along arbitrary morphisms). -/
theorem isStableUnderCobaseChange_of_isStableUnderTransfinitePushouts (S : MorphismProperty C)
    [IsStableUnderTransfinitePushouts.{w} S] : S.IsStableUnderCobaseChange := by
  rw [isStableUnderCobaseChange_iff_pushouts_le]
  exact (pushouts_le_transfinitePushouts.{w} S).trans
    IsStableUnderTransfinitePushouts.transfinitePushouts_le

/-- Genuine instance: the monomorphisms of simplicial sets (the cofibrations of the Kan–Quillen
model structure) are stable under transfinite pushouts indexed by well-ordered types in
`Type u`, being stable under cobase change and transfinite composition. With retracts they form
a weakly saturated class (Lurie, DAG X, Definition 1.4.4). -/
theorem sSet_mono_transfinitePushouts :
    IsStableUnderTransfinitePushouts.{u} (monomorphisms SSet.{u}) := by
  refine ⟨?_⟩
  change transfiniteCompositions.{u} (monomorphisms SSet.{u}).pushouts ≤ _
  rw [transfiniteCompositions_le_iff, pushouts_le_iff]

end CategoryTheory.MorphismProperty
