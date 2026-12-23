import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Canon.InfinityFoundations.Yoneda.Sanity


universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open SimplicialCategory

namespace SSet.StableIndWidening.StableYoneda

def homOfIsEmpty {A B : SSet.{u}} (hA : ∀ n, IsEmpty (A.obj n)) : A ⟶ B where
  app n := TypeCat.ofHom fun x => (hA n).elim x
  naturality _ _ _ := by ext x; exact (hA _).elim x

theorem isEmpty_obj_of_isEmpty {A : SSet.{u}} (hA : IsEmpty (A _⦋0⦌))
    (n : SimplexCategoryᵒᵖ) : IsEmpty (A.obj n) :=
  ⟨fun x => hA.elim (A.map ((SimplexCategory.const ⦋0⦌ n.unop 0).op) x)⟩

theorem quasicategory_of_isEmpty {C : SSet.{u}} (hC : IsEmpty (C _⦋0⦌)) : C.Quasicategory where
  hornFilling' n i σ₀ _ _ := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact (isEmpty_obj_of_isEmpty hC _).elim (σ₀.app _ (horn.face i j hj))

theorem nonempty_yonedaEmbedding_of_isEmpty (C : SSet.{u + 1}) (hC : IsEmpty (C _⦋0⦌)) :
    Nonempty (YonedaEmbedding.{u} C) := by
  have := quasicategory_of_isEmpty hC
  have : ∀ n, Small.{u} (C.obj n) := fun n => have := isEmpty_obj_of_isEmpty hC n; inferInstance
  obtain ⟨j, hj⟩ := InfinityFoundations.YonedaSanity.exists_isYonedaEmbedding (C := C)
  exact ⟨⟨inferInstance, j, hj.2⟩⟩

theorem nonempty_stableYonedaEmbedding_of_isEmpty {A : SSet.{u + 1}} (Y : YonedaEmbedding.{u} A)
    (hA : IsEmpty (A _⦋0⦌)) : Nonempty (StableYonedaEmbedding Y) := by
  have hE := isEmpty_obj_of_isEmpty hA
  let yo : A ⟶ (ihom A.op).obj infinityCategoryOfSpectra.{u} := homOfIsEmpty hE
  have h : yo ≫ (ihom A.op).map (stabilizationEval infinityCategoryOfPointedSpaces.{u} 0 ≫
      pointedObjectCategory.forget _) = Y.yo := by
    ext n x
    exact (hE n).elim x
  exact ⟨{
    yo := yo
    exact := ⟨fun _ _ _ c _ => hA.elim (opObjEquiv (coconeApex c)),
      fun _ _ _ c _ => hA.elim (coconeApex c)⟩
    landsInExact := fun a => hA.elim a
    omegaInfty := ⟨eqToIso (congrArg (fun r => hoObj (diagramVertex r)) h)⟩ }⟩

theorem nonempty_stableYonedaEmbedding_empty :
    Nonempty (Σ Y : YonedaEmbedding.{u}
      ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 2} : SSet.{u + 1}),
      StableYonedaEmbedding Y) := by
  have hA : IsEmpty (((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 2} : SSet.{u + 1}) _⦋0⦌) :=
    ⟨fun x => PEmpty.elim x⟩
  obtain ⟨Y⟩ := nonempty_yonedaEmbedding_of_isEmpty _ hA
  obtain ⟨S⟩ := nonempty_stableYonedaEmbedding_of_isEmpty Y hA
  exact ⟨⟨Y, S⟩⟩

theorem not_isStableCategory_empty :
    ¬ IsStableCategory ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 2} : SSet.{u + 1}) :=
  fun h => let ⟨z, _⟩ := h.exists_zero; PEmpty.elim z

end SSet.StableIndWidening.StableYoneda
