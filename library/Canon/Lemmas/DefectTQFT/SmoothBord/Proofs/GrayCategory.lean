/-
Defect theories on manifolds with smooth strata give linear Gray categories.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.ComplexData
import Canon.Lemmas.DefectTQFT.SmoothBord.Gray.Realisation
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.TriangulationsMatch

/-!
# The Gray categories of defect theories on manifolds with smooth strata

A defect theory of dimension three may be defined on the piecewise linear category `DefectObj D` of
decorated complexes or on the category `DecoratedClosed F` of decorated topological manifolds with
smooth strata.  The structures `T'_Z` and `T_Z` of a theory `Z` on the second are defined by its
values on spheres and balls with smooth strata.  They are a linear Gray category and one with duals.

## Main definitions

* `DefectTQFT.smoothTPrime O Z`, `DefectTQFT.smoothTZ Z`: the structures `T'_Z` and `T_Z`.

## Main results

* `DefectTQFT.DecoratedClosed.isLinearGrayCategory`.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT

universe v u

variable {L : Fin 4 → Type u} {F : (adjacencyLevel.{u} 3).Maps L} {k : Type v} [Field k]

/-- The structure `T'_Z` of a defect theory `Z` on decorated manifolds with smooth strata, on the
diagrams in which all lines have an orientation in `O`. The objects are the bulk labels, the
1-morphisms the composable words of oriented surface labels, the 2-morphisms the sequences of lines
between them, and the 3-morphisms from `X` to `X'` the elements of the limit of the spaces `Z(S)`
over all spheres `S` with smooth strata between `X` and `X'`. The identities, the compositions of
3-morphisms and the tensorator are the values of `Z` on the balls with smooth strata of
`smoothOperations`. The source, target and folding maps of the labels are read off the adjacency
maps `F`, through the complexes that triangulate their spheres. -/
def smoothTPrime (O : Set ℤˣ) (Z : DecoratedClosed F ⥤ ModuleCat.{v} k) [Z.Braided] :
    GrayOperations.{max 1 u v, u, u, u} k False :=
  smoothOperations (A := (complexData (Nat.le_succ 3) F).reading)
    (triangulationsMatch (isTriangulationOf_complexData _ F) le_rfl) Z
    (LineLabel.isLineOrFold_glyphOn O)

/-- The structure `T_Z` of a defect theory `Z` on decorated manifolds with smooth strata: that of
`smoothTPrime` for the diagrams that may also have folds, with the duals of words and diagrams. The
evaluations, coevaluations and triangulators are the values of `Z` on the balls with smooth strata
in which a diagram is bent or the Z of a 1-morphism is pulled straight. -/
def smoothTZ (Z : DecoratedClosed F ⥤ ModuleCat.{v} k) [Z.Braided] :
    GrayDualOperations.{max 1 u v, u, u, u} k False :=
  smoothDualOperations (D := complexData (Nat.le_succ 3) F)
    (triangulationsMatch (isTriangulationOf_complexData _ F) le_rfl) Z

/-- **A defect theory of dimension three on manifolds with smooth strata gives a linear Gray
category and one with duals.** Let `E` be defect data over topological manifolds with smooth strata,
and let `Z` be a symmetric monoidal functor to vector spaces over `k` from the category of closed
surfaces and three-dimensional bordisms that are topological manifolds with smooth strata decorated
by `E`, bordisms being equal when a homeomorphism of them is a diffeomorphism on every stratum. Then
`T'_Z` is a `k`-linear Gray category, whichever orientations `O` its lines may have, and `T_Z` is a
`k`-linear Gray category with duals. -/
theorem DecoratedClosed.isLinearGrayCategory {E : ManifoldDefectData.{u} 3}
    (Z : DecoratedClosed E.adjacency ⥤ ModuleCat.{v} k) [Z.Braided] (O : Set ℤˣ) :
    (smoothTPrime O Z).IsLinearGrayCategory ∧ (smoothTZ Z).IsLinearGrayCategoryWithDuals :=
  ⟨isLinearGrayCategory_smoothOperations (D := complexData _ _) _ _
    (LineLabel.isLineOrFold_glyphOn O),
    isLinearGrayCategoryWithDuals_smoothDualOperations (D := complexData _ _) _ _⟩

end DefectTQFT

end
