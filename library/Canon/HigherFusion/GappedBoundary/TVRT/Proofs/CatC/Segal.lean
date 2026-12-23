/-
The space of a diagram of categories of strings is a fold Segal space.
-/
import Canon.Bridge.Proofs.HigherCat.SegalSpace
import Canon.HigherCat.NFold
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Cells
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringSpace

/-!
# The space of a diagram of categories of strings

If the columns of a diagram of categories are simplicial categories of strings, the nerves of the
groupoids of chains form a 2-fold Segal space over every finite pointed set.

## Main results

* `FurtherProofs.CatC.isNFoldSegal_nerveGamma`
-/

open CategoryTheory HigherCat Opposite Simplicial BraidedDualizability.BrTensModel.Universe

namespace FurtherProofs.CatC

variable (Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}) (m : SegalGamma)

/-- The levels of the space of strings are Kan complexes. -/
theorem kanComplex_nerveGamma (k : Fin 2 → SimplexCategory) :
    SSet.KanComplex (((nerveGamma Q).obj m).obj (op k)) :=
  kanComplex_coreNerve _

/-- The first direction of the space of strings is the space of chains of a column. -/
def sliceZeroIso (k : Fin 2 → SimplexCategory) :
    columnSpace (column Q m) (op (k 1)) ≅ ((nerveGamma Q).obj m).slice 0 k :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The last direction of the space of strings is the classifying diagram of a category of
strings. -/
def sliceOneIso (k : Fin 2 → SimplexCategory) :
    classifyingSpace (Q.obj (m, op (k 0))) ≅ ((nerveGamma Q).obj m).slice 1 k :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f =>
    ((Category.comp_id _).trans
      (congrArg (coreNerve.{1}.map (X := (Q.obj (m, op (k 0)), a)) (Y := (Q.obj (m, op (k 0)), b)))
        (show ((𝟙 _, f) : _ × _) = (Q.map (𝟙 (m, op (k 0))), f) from
          Prod.ext (Q.map_id _).symm rfl))).trans (Category.id_comp _).symm

variable {Q}

/-- If the column over a finite pointed set is a simplicial category of strings, the space of
strings over it is a 2-fold Segal space. -/
theorem isNFoldSegal_nerveGamma (h : IsStringColumn (column Q m)) :
    IsNFoldSegal ((nerveGamma Q).obj m) := by
  refine ⟨fun i k => ?_, fun i k l => ?_⟩
  · refine Bridge.isSegalSpace_of_canon ?_
    fin_cases i
    · exact (h.isSegalSpace_columnSpace (op (k 1))).of_levelwise
        (TensorMoritaDiagram.isLevelwiseWeakEquivalence_of_iso (sliceZeroIso Q m k))
        fun _ => kanComplex_coreNerve _
    · exact (isSegalSpace_classifyingSpace (Q.obj (m, op (k 0)))).of_levelwise
        (TensorMoritaDiagram.isLevelwiseWeakEquivalence_of_iso (sliceOneIso Q m k))
        fun _ => kanComplex_coreNerve _
  · refine (Bridge.isWeakEquivalence_iff _).1 ?_
    fin_cases i
    · have : IsGroupoid (Q.obj (m, op ⦋0⦌)) := h.isGroupoid
      have : IsIso (Q.map ((𝟙 m, 𝟙 (op ⦋0⦌)) : (m, op ⦋0⦌) ⟶ (m, op ⦋0⦌))) :=
        inferInstanceAs (IsIso (Q.map (𝟙 (m, op ⦋0⦌))))
      exact isWeakEquivalence_coreNerve_map (Q.map ((𝟙 m, 𝟙 (op ⦋0⦌)) : (m, op ⦋0⦌) ⟶ (m, op ⦋0⦌)))
        ((l 1).const ⦋0⦌ 0)
    · have : IsIso ((freezeFunctor 1 k).map (toZero l)) :=
        (isIso_pi_iff _).2 fun j => by fin_cases j <;> exact inferInstanceAs (IsIso (𝟙 _))
      have : IsIso (((freezeFunctor 1 k).op ⋙ (nerveGamma Q).obj m).map (toZero l).op) :=
        inferInstanceAs (IsIso (((nerveGamma Q).obj m).map ((freezeFunctor 1 k).map (toZero l)).op))
      exact @Canon.IsWeakEquivalence.of_isIso _ _ _ this

end FurtherProofs.CatC
