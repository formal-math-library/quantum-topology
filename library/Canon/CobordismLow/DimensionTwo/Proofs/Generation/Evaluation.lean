import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Extension

/-!
# Evaluation on a generated diagram

When maps out of a first diagram in chosen components extend along a map, evaluation is a weak
equivalence on the components over them as soon as it is one on the chosen components; when
every map out of the larger diagram restricts to them, it is one on all of them.

## Main results

* `CobordismLow.Local.ExtendsOver.isWeakEquivalence_eval`
* `CobordismLow.Local.ExtendsOver.isWeakEquivalence_eval_of_forall`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open Canon (mapSpace componentsSubcomplex componentsLift)

namespace CobordismLow.Local

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X Y : Diagram N} {α : X ⟶ Y}
  {T : Set (SSet.π₀ (mapSpace X (model C)))} {O : SSet.{0}}
  {e : mapSpace X (model C) ⟶ O}

/-- Evaluation over the chosen components of an extension is a weak equivalence when evaluation
on them is. -/
theorem ExtendsOver.isWeakEquivalence_eval (hC : IsTarget C) [Mono α] (h : ExtendsOver C T α)
    (he : Canon.IsWeakEquivalence ((componentsSubcomplex _ T).ι ≫ e)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _ (classesOver α T)).ι ≫
      mapSpace.precomp α (model C) ≫ e) := by
  rw [← restrictOver_ι_assoc]
  exact ((extendsOver_iff hC α T).1 h).comp he

/-- If every map out of an extension restricts to the chosen components, evaluation on all of them
is a weak equivalence when evaluation on these components is. -/
theorem ExtendsOver.isWeakEquivalence_eval_of_forall (hC : IsTarget C) [Mono α]
    (h : ExtendsOver C T α) (hall : classesOver α T = Set.univ)
    (he : Canon.IsWeakEquivalence ((componentsSubcomplex _ T).ι ≫ e)) :
    Canon.IsWeakEquivalence (mapSpace.precomp α (model C) ≫ e) := by
  have key : ∀ S : Set (SSet.π₀ (mapSpace Y (model C))), S = Set.univ →
      IsIso (componentsSubcomplex _ S).ι := by
    rintro S rfl
    exact ⟨componentsLift Set.univ (𝟙 _) fun _ ↦ Set.mem_univ _,
      (cancel_mono (componentsSubcomplex _ Set.univ).ι).1 rfl, Canon.componentsLift_ι _ _ _⟩
  have := key _ hall
  exact (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso (componentsSubcomplex _ (classesOver α T)).ι)).1
      (h.isWeakEquivalence_eval hC he)

end CobordismLow.Local
