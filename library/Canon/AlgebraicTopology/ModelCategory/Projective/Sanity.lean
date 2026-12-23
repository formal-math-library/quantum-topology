import Canon.AlgebraicTopology.ModelCategory.Projective
import Canon.AlgebraicTopology.ModelCategory.CofibrantlyGenerated.Sanity
import Canon.Lemmas.AlgebraicTopology.ModelCategory.SetDiagrams
import Canon.Lemmas.AlgebraicTopology.ModelCategory.TwoPoint

/-!
# Tests for the projective model structure

* Families in a model category carry the projective model structure, whose three classes are
  the componentwise ones.
* For diagrams on two points in the order `false ≤ true` the three classes are computed on the
  morphism `TwoPoint.mixed`.
* Diagrams of sets on any small category carry the projective model structure; on arrows of
  sets it has fewer cofibrations than the componentwise injections.
* Model structures with only the cofibrations, or only the fibrations, of the projective one
  are not projective.
-/

universe w v u v₁ u₁

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty

section General

variable {C : Type u} [Category.{v} C] [ModelCategory C] {I : Type u₁} [Category.{v₁} I]

/-- In the projective structure the trivial fibrations are the componentwise trivial
fibrations. -/
theorem IsProjectiveModelStructure.trivialFibrations_iff {M : ModelCategory (I ⥤ C)}
    (h : IsProjectiveModelStructure C I (M := M)) {F G : I ⥤ C} (f : F ⟶ G) :
    trivialFibrations (I ⥤ C) f ↔ ∀ i, trivialFibrations C (f.app i) := by
  rw [trivialFibrations, h.fibrations_eq, h.weakEquivalences_eq]
  exact ⟨fun hf i ↦ ⟨hf.1 i, hf.2 i⟩, fun hf ↦ ⟨fun i ↦ (hf i).1, fun i ↦ (hf i).2⟩⟩

/-- For families the projective cofibrations are the componentwise cofibrations. -/
theorem diagramCofibrations_discrete (J : Type w) :
    diagramCofibrations (C := C) (Discrete J) = (cofibrations C).functorCategory _ :=
  letI := discreteModelCategory C J
  (isProjectiveModelStructure_discrete C J).cofibrations_eq.symm

end General

namespace TwoPoint

/-- For the structure whose weak equivalences are all morphisms and whose fibrations are the
isomorphisms, the structure on pairs is projective; in it `mixed` is a weak equivalence and a
cofibration and is not a fibration. -/
theorem isProjectiveModelStructure_fibIso :
    letI := fibIso
    letI := discreteModelCategory Bool Bool
    IsProjectiveModelStructure Bool (Discrete Bool) ∧ weakEquivalences _ mixed ∧
      cofibrations _ mixed ∧ ¬ fibrations _ mixed :=
  ⟨@isProjectiveModelStructure_discrete Bool _ Bool fibIso, fun _ ↦ trivial, fun _ ↦ trivial,
    fun h ↦ not_isIso_mixed_true (h ⟨true⟩)⟩

/-- The model structure on pairs induced by `fibIso` has the cofibrations of the projective
structure over `weqIso`, and it is not projective over `weqIso`. -/
theorem not_isProjectiveModelStructure_of_fibIso :
    ¬ @IsProjectiveModelStructure Bool _ weqIso (Discrete Bool) _
      (@discreteModelCategory Bool _ Bool fibIso) := by
  intro h
  let := weqIso
  let := @discreteModelCategory Bool _ Bool fibIso
  exact not_isIso_mixed_true ((iff_of_eq (congrFun (congrFun (congrFun
    h.weakEquivalences_eq source) target) mixed)).1 (fun _ ↦ trivial) ⟨true⟩)

/-- The model structure on pairs induced by `cofIso` has the fibrations of the projective
structure over `weqIso`, and it is not projective over `weqIso`. -/
theorem not_isProjectiveModelStructure_of_cofIso :
    ¬ @IsProjectiveModelStructure Bool _ weqIso (Discrete Bool) _
      (@discreteModelCategory Bool _ Bool cofIso) := by
  intro h
  let := weqIso
  let := @discreteModelCategory Bool _ Bool cofIso
  exact not_isIso_mixed_true ((iff_of_eq (congrFun (congrFun (congrFun
    h.weakEquivalences_eq source) target) mixed)).1 (fun _ ↦ trivial) ⟨true⟩)

end TwoPoint

namespace SetArrows

/-- Diagrams of sets on any small category carry the projective model structure. -/
theorem isProjectiveModelStructure_diagrams (I : Type) [SmallCategory I] :
    @IsProjectiveModelStructure Type _ monoEpi I _ (diagrams I) := by
  let := monoEpi
  let := diagrams I
  refine ⟨?_, rfl, rfl⟩
  ext F G f
  exact ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩

/-- In the projective model structure on arrows of sets, a morphism that is injective on both
components need not be a cofibration: any such structure leaves out `incl`. -/
theorem IsProjectiveModelStructure.not_cofibrations_incl
    (M : ModelCategory (ComposableArrows Type 1))
    (h : @IsProjectiveModelStructure Type _ monoEpi (Fin 2) _ M) :
    (∀ i, Mono (incl.app i)) ∧ ¬ @cofibrations _ _ M.categoryWithCofibrations _ _ incl := by
  let := monoEpi
  exact ⟨incl_not_diagramCofibrations.1, fun hc ↦ incl_not_diagramCofibrations.2 (by rwa [h.cofibrations_eq] at hc)⟩

end SetArrows

end HomotopicalAlgebra
