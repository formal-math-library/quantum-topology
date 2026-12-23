import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalLast
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.InfinityCat.BarTautologicalMap

/-!
# The classifying diagram of a quasicategory

The classifying diagram of a quasicategory `C` is a complete Segal space.  It presents the same
infinity-category: the vertices of its spaces, with its structure maps, are the simplicial set `C`.

See more: Joyal–Tierney, *Quasi-categories vs Segal spaces*, Section 4.

## Main results

* `Checks.ClassifyingDiagram.isCompleteSegalSpace`
* `Checks.ClassifyingDiagram.vertexRowIso`
-/

universe u

open CategoryTheory Simplicial Opposite
open InfinityCat HigherCat

namespace Checks.ClassifyingDiagram

/-- **The classifying diagram of a quasicategory is a complete Segal space.** -/
theorem isCompleteSegalSpace (C : SSet.{u}) [SSet.Quasicategory C] :
    IsCompleteSegalSpace (classifyingDiagram C) := by
  have h := (Bridge.isCompleteNFoldSegal_of_canon
    (Canon.isCompleteNFoldSegalSpace_classifyingDiagram C)).2.2 0 fun _ => ⦋0⦌
  have e : NUpleSimplicialSpace.slice (Canon.classifyingDiagram C : NUpleSimplicialSpace 1) 0
      (zeroAfter 0 fun _ => ⦋0⦌) ≅ classifyingDiagram C := NatIso.ofComponents (fun j =>
    { hom := SSet.Subcomplex.homOfLE (core_eq_core _).ge
      inv := SSet.Subcomplex.homOfLE (core_eq_core _).le }) fun _ => rfl
  exact h.of_iso e

/-- The vertices of the spaces of the classifying diagram of `C` make up `C`. -/
noncomputable def vertexRowIso (C : SSet.{u}) :
    classifyingDiagram C ⋙ (evaluation _ _).obj (op ⦋0⦌) ≅ C :=
  NatIso.ofComponents (fun m => (BarTautological.diagramVertexEquiv C m.unop.len).toIso)
    fun θ => by
      ext v
      exact BarTautological.diagramVertexEquiv_map C θ.unop v

end Checks.ClassifyingDiagram
