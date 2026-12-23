import Canon.DerivedGeometry.AmpleSheaf
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.Comparison
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.PairSections

/-!
# The product of a pair of lines over a prestack

Points of the plane at the dg points of a prestack give a pair of sheaves on it, with a coCartesian
edge to the product of the lines along each map of positions.

## Main definitions and results

* `LanglandsStatement.PlanePoint.pairSheaf`: the pair.
* `LanglandsStatement.PlanePoint.exists_edge_lines`: the edges.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}

namespace PlanePoint

omit [Algebra ℚ k] in
/-- The algebras of the products of lines. -/
theorem toLines_toAlgebra {n : ℕ} (β : FinPtd.of.{u} 2 ⟶ FinPtd.of n) :
    mapOfEnriched (toLines (k := k) β) ≫ moduleFamilyToAlgebra k =
      mapOfEnriched ((toLeft k).comp SSet (CyclePoint.toAlgebras k)) :=
  (congrArg (· ≫ moduleFamilyToAlgebra k) (ι₁_comp_transformation _ (isNatural_pairMap
    β))).symm.trans
    (congrArg (ι₁ ≫ ·) (pairHomotopy_toAlgebra β))

variable (s : (Prestack.dgPoints Z : SSet.{u + 1}) ⟶
    SimplicialNerve (ForgetEnrichment SSet.{u} (PlanePoint k)))
  (hs : s ≫ mapOfEnriched ((toLeft k).comp SSet (CyclePoint.toAlgebras k)) =
    Prestack.dgPoints.algebra Z)

include hs

/-- The products of the lines along a map of positions are a tuple of sheaves. -/
theorem lines_mem {n : ℕ} (β : FinPtd.of.{u} 2 ⟶ FinPtd.of n)
    (hc : ∀ x, IsCoCartesianEdge (moduleFamilyProj k)
      ((mapOfEnriched (toLines (k := k) β)).app (op ⦋1⦌) x)) :
    ((homVertexEquiv _ _ (s ≫ mapOfEnriched (toLines β)), NFin.pt.{u + 1} n) :
      ((ihom (Prestack.dgPoints Z : SSet.{u + 1})).obj (moduleFamily k) ⊗ NFin.{u + 1}) _⦋0⦌) ∈
        (Prestack.QCohTensor Z).obj (op ⦋0⦌) :=
  Prestack.vertex_mem_QCohTensor _ _ _
    ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (toLines_toAlgebra β)).trans hs))
    ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (toLines_toNFin β)).trans (SSet.comp_const _
      _)))
    fun _ => hc _

/-- The pair of lines over the points of the plane. -/
def pairSheaf : (Prestack.QCohTensor Z : SSet.{u + 1}) _⦋0⦌ :=
  ⟨_, lines_mem s hs (𝟙 (FinPtd.of.{u} 2)) isCoCartesianEdge_pair⟩

/-- The edge from a pair of sheaves to its product along a map of positions. -/
theorem exists_edge_lines {n : ℕ} (β : FinPtd.of.{u} 2 ⟶ FinPtd.of n)
    {t : (Prestack.QCohTensor Z : SSet.{u + 1}) _⦋0⦌}
    (ht : (homVertexEquiv _ _).symm t.1.1 = s ≫ mapOfEnriched (toLines β))
    (hn : t.1.2 = NFin.pt.{u + 1} n) :
    ∃ e : SSet.Edge (pairSheaf s hs) t,
      IsCoCartesianEdge (Prestack.qcohProj Z) e.edge ∧ (Prestack.qcohProj Z).app _ e.edge =
        (nerve.edgeMk (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of n from β)).edge := by
  let c := nerve.edgeMk (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of n from β)
  refine Prestack.exists_coCartesian_edge (s ▷ Δ[1] ≫ pairHomotopy β) (c.ofEq rfl hn.symm)
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ ?_ fun y => ?_
  · exact (congrArg (s ▷ Δ[1] ≫ ·) (pairHomotopy_toAlgebra β)).trans
      (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) hs)
  · exact congrArg (s ▷ Δ[1] ≫ ·) (pairHomotopy_toNFin β)
  · refine (congrArg (s ≫ ·) (ι₀_comp_transformation _ (isNatural_pairMap β))).trans ?_
    exact ((homVertexEquiv _ _).symm_apply_apply _).symm
  · exact (congrArg (s ≫ ·) (ι₁_comp_transformation _ (isNatural_pairMap β))).trans ht.symm
  · refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr
      (isCoCartesianMap_lineMap_one (sId (ForgetEnrichment.to SSet.{u}
        ((s.app _ y).obj ⟨⟨0⟩⟩)).alg _) β)
    refine Eq.trans ?_ (pairHomotopy_app_edge β (s.app _ y))
    exact congrArg (fun z => (pairHomotopy β).app (op ⦋1⦌) (z, yonedaEquiv (𝟙 Δ[1])))
      (SSet.σ_naturality_apply s 0 y)

end PlanePoint

end LanglandsStatement
