/-
Decorated spheres as complexes and as manifolds.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.ClosedComplexes
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.LocalModels
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.PiecewiseLinearSphere
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.SphereModel
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.TriangulationsMatch

/-!
# Decorated spheres

Labelled complexes and manifolds with smooth strata have the same decorated spheres of a given
dimension if the decorated spheres around their strata are the same.

Route: as a bordism without ends, a decorated sphere is triangulated by a complex, and homeomorphic
complexes are piecewise linearly homeomorphic.

## Main results

* `DefectTQFT.DefectData.isSphere_of_homeomorph`: the spheres among the complexes.
* `DefectTQFT.spheresAgree`
-/

universe u

namespace DefectTQFT

open OrientedStratified StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} (n + 1)}

/-- **A modelled complex whose space is a sphere** is a decorated sphere, in positive dimension at
most three. -/
theorem DefectData.isSphere_of_homeomorph (hn : n + 1 ≤ 3) {P : StratifiedComplex D.Label 0}
    (hP : ∀ v ∈ P.vertices, IsModelledAt D.adjacency P v) (h : P.Space ≃ₜ UnitSphere (n + 1)) :
    D.IsSphere P :=
  have ⟨o, _, hg⟩ := exists_isTopIso_joinSphere n.succ_pos hP h
  ⟨hP, o, equivalent_of_isTopIso hn (isModelledAt_underlying n.succ_pos hP)
    (isSphere_closed n.succ_pos o).1 hg⟩

/-- **Decorated spheres of complexes are those of manifolds with smooth strata**, in positive
dimension at most three, when the spheres around strata are. -/
theorem spheresAgree (hn : n + 1 ≤ 3) {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
    (hF : D.IsTriangulationOf F) : SpheresAgree D F where
  exists_manifold P := exists_mem_modelledSpheres (by omega) hF
  exists_complex M hM := by
    obtain ⟨W, h, hh⟩ := exists_defectBordism hF hn (.empty D F) (.empty D F)
      (.ofClosed M hM.1 hM.2.2.2)
    have hP : ∀ v ∈ W.complex.vertices, IsModelledAt D.adjacency W.complex v := fun v hv =>
      W.isModelled v hv (by simp [DefectObj.vertices_empty]) (by simp [DefectObj.vertices_empty])
    exact ⟨W.complex, DefectData.isSphere_of_homeomorph hn hP h, h,
      isTriangulation_ofClosed_iff.1 hh⟩
  equivalent_iff hP hP' h1 h2 hh hh' := by
    refine ⟨hh.equivalent (by omega) h1 h2 (fun x =>
      Decorated.isProductAt_of_isModelledAt (hh.isModelledAt (by omega) hF hP.1 h1 x)) hh',
      fun h => ?_⟩
    obtain ⟨g, hg⟩ := hh.exists_isTopIso hh' h
    exact equivalent_of_isTopIso (by omega) hP.1 hP'.1 hg

end DefectTQFT
