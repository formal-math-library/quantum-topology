/-
Actions restricted to both colours of left modules.
-/
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.BarResolution.Lift
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionPairs

/-!
# The restriction of actions to the module colour and to the algebra families

The module colour and the families without module colours are disjoint, so restriction of the
functors of two variables on left modules to both at once is an isofibration to the pairs.

## Main results

* `FieldTheoryResults.DefectTriple.isIsofibration_restrictColours`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-- Restriction to the module colour and to the families of algebra colours. -/
def restrictColours :
    (FunBitensor moduleEnvelope p q : SSet.{u}) ⟶
      (FunTensor p q : SSet.{u}) ⊗ (FunBitensor algebraEnvelope p q : SSet.{u}) :=
  lift (restrictToModuleColour p q) (restrictToAlgebraFamilies p q)

/-- The module colour is not a family of algebra colours. -/
theorem moduleInclusion_app_ne {Δ : SimplexCategoryᵒᵖ} (x : E.obj Δ)
    (y : (nerve hasNoModulePoint.{u}.FullSubcategory ⊗ E).obj Δ) :
    (moduleInclusion E).app Δ x ≠ (nerveMap algebraInclusion.{u} ▷ E).app Δ y := by
  intro h
  have h' : ModuleFamily.module.{u} =
      ((y.1 : ComposableArrows hasNoModulePoint.{u}.FullSubcategory Δ.unop.len).obj 0).obj :=
    congrArg (fun z : (nerve ModuleFamily.{u} ⊗ E).obj Δ =>
      (z.1 : ComposableArrows ModuleFamily.{u} Δ.unop.len).obj 0) h
  have hy : ModuleFamily.module.{u}.points.2 = ∅ := h' ▸ (((y.1 :
    ComposableArrows hasNoModulePoint.{u}.FullSubcategory Δ.unop.len).obj 0).property)
  have h0 : (0 : Fin 1) ∈ (ModuleFamily.module.{u}).points.2 := Set.mem_univ (0 : Fin 1)
  exact Set.notMem_empty _ (hy ▸ h0)

/-- The families of algebra colours include injectively. -/
theorem mono_algebraFamilies : Mono (nerveMap algebraInclusion.{u} ▷ E) := by
  have : Mono (nerveMap algebraInclusion.{u}) := by
    exact mono_nerveMap_of_faithful _ fun a b h => ObjectProperty.FullSubcategory.ext h
  refine ⟨fun g h e => CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono (nerveMap algebraInclusion.{u})).1 ?_) ?_⟩
  · simpa using congrArg (· ≫ fst (nerve ModuleFamily.{u}) E) e
  · simpa using congrArg (· ≫ snd (nerve ModuleFamily.{u}) E) e

variable [IsSymmetricMonoidal q]

/-- **Restriction to both colours is an isofibration.** -/
theorem isIsofibration_restrictColours : InfinityCat.IsIsofibration (restrictColours p q) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have : InnerFibration q := hq.1
  have : Mono (moduleInclusion.{u} E) :=
    ((SplitMono.mk (snd _ _) (lift_snd _ _) : SplitMono (moduleInclusion E))).mono
  have := mono_algebraFamilies (E := E)
  have : Quasicategory (FunBitensor moduleEnvelope p q : SSet.{u}) :=
    SectionKan.quasicategory_fullSections q _ _
  have : Quasicategory (FunBitensor algebraEnvelope p q : SSet.{u}) :=
    SectionKan.quasicategory_fullSections q _ _
  have : Quasicategory (FunTensor p q : SSet.{u}) :=
    SectionKan.quasicategory_fullSections q _ _
  refine ⟨inferInstance, quasicategory_tensorObj _ _, ?_, fun x y f hf => ?_⟩
  · exact innerFibration_restrictPair (q := q) (moduleInclusion E)
      (nerveMap algebraInclusion ▷ E) (fun _ => moduleInclusion_app_ne) _ _ _ _
  · obtain ⟨I⟩ := hf
    obtain ⟨x', e, he, hef⟩ := exists_invertible_lift_restrictPair (q := q) (moduleInclusion E)
      (nerveMap algebraInclusion ▷ E) (fun _ => moduleInclusion_app_ne) _ _ _ _
      (fun a b hab (ha : ∀ (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌),
        IsCoCartesianEdge moduleEnvelope e → IsCoCartesianEdge p e' →
          IsCoCartesianEdge q (((homVertexEquiv _ V).symm a).app _ (e, e'))) e e' he he' =>
        (hab.isCoCartesianEdge_app_iff hq (e, e')).1 (ha e e' he he'))
      x f (CoreKan.isInvertibleEdge_of_invStruct I)
    exact ⟨x', e, @IsInvertibleEdge.nonempty_invStruct _ ‹Quasicategory
      (FunBitensor moduleEnvelope p q : SSet.{u})› _ _ _ he, hef⟩

end FieldTheoryResults.DefectTriple

end
