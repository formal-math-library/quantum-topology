import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Loops
import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.HigherCat.HigherMorita
import Canon.Lemmas.HigherCat.ClassifyingGamma
import Canon.Lemmas.HigherCat.OneFoldSegal

/-!
# The higher Morita category with no tensor products is the infinity-category itself

With no tensor products a composite algebra of an infinity-category is an object, so the uple space
of composite algebras is the classifying diagram, a complete Segal space.  Hence the higher Morita
categories are exactly the complete Segal spaces that receive a Dwyer–Kan equivalence from it.

## Main result

* `Checks.MoritaMapping.isHigherMoritaCategory_zero_iff`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

noncomputable section

namespace Checks.MoritaMapping

variable {W : SSet.{u}} [SSet.Quasicategory W] (q : W ⟶ NDelta.{u} 0)

/-- The classifying diagram of an infinity-category is a complete Segal space. -/
theorem isCompleteNFoldSegal_classifyingDiagram (W : SSet.{u}) [SSet.Quasicategory W] :
    IsCompleteNFoldSegal (ofSimplicial.obj (classifyingDiagram W)) :=
  (isCompleteNFoldSegal_of_canon (Canon.isCompleteNFoldSegalSpace_classifyingDiagram W)).of_iso
    (HigherBord.classifyingDiagramIso W)

/-- With no tensor products the higher Morita categories of an infinity-category are the complete
Segal spaces with a Dwyer–Kan equivalence from its classifying diagram. -/
theorem isHigherMoritaCategory_zero_iff {X : NUpleSimplicialSpace.{u} 1} :
    IsHigherMoritaCategory q X ↔
      ∃ i : ofSimplicial.obj (classifyingDiagram W) ⟶ X, IsCompletion i := by
  have : ∀ K, Mono ((classifyingIncl.app W).app K) := fun K =>
    (isAlgEmbedding_classifyingIncl q K.unop).1
  constructor
  · rintro ⟨-, -, Y, i, ⟨ι, hι⟩, hi⟩
    have : ∀ K, Mono (ι.app K) := fun K => (hι K.unop).1
    obtain ⟨e⟩ := nonempty_iso_of_range_eq (classifyingIncl.app W) ι fun K =>
      (isAlgEmbedding_classifyingIncl q K.unop).2.trans (hι K.unop).2.symm
    exact ⟨e.hom ≫ i, hi.levelwise_comp
      (fun K => (isCompleteNFoldSegal_classifyingDiagram W).2.1 K.unop)
      (fun K => hi.1.kanComplex_level K) fun K => isWeakEquivalence_of_isIso (e.hom.app K)⟩
  · rintro ⟨i, hi⟩
    exact ⟨isDeltaMonoidal_zero q, fun k => k.elim0, _, i, ⟨_, isAlgEmbedding_classifyingIncl q⟩, hi⟩

end Checks.MoritaMapping

end
