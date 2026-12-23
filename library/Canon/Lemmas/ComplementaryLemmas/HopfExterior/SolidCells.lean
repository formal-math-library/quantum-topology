/-
The Euler characteristic of the triangulated solid torus.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.SolidTriangulation
import Canon.Lemmas.EulerStructure.SphereCanonical

/-!
# The Euler characteristic of the triangulated solid torus

The triangulation of the solid torus has as many simplices of even as of odd dimension.

* `ComplementaryLemmas.HopfExterior.signedCellSum_one_solid`
-/

open Set AbstractSimplicialComplex Topology.CWComplex

noncomputable section

namespace ComplementaryLemmas.HopfExterior

/-- It can be decided whether a set of vertices is a simplex of the solid torus. -/
abbrev decidableMemSolidFaces :
    DecidablePred (· ∈ (hollowTriangleCircle.prodComplex discTriangulation).faces) := fun s =>
  inferInstanceAs (Decidable (((s.image (Fin.divNat (m := 3) (n := 4))).Nonempty ∧
    s.image (Fin.divNat (m := 3) (n := 4)) ≠ Finset.univ) ∧
      ((s.image (Fin.modNat (m := 3) (n := 4))).Nonempty ∧
        ¬ ({0, 1, 2} ⊆ s.image (Fin.modNat (m := 3) (n := 4)))) ∧
          ∀ k ∈ s, ∀ l ∈ s, Fin.divNat (m := 3) (n := 4) k < Fin.divNat (m := 3) (n := 4) l →
            Fin.modNat (m := 3) (n := 4) k ≤ Fin.modNat (m := 3) (n := 4) l))

set_option maxRecDepth 100000 in
/-- The triangulation of the solid torus has as many simplices of even as of odd dimension. -/
theorem signedCellSum_one_solid :
    letI := solidTriangulation.cwComplex
    signedCellSum (fun _ : Σ n, Topology.RelCWComplex.cell (univ : Set SolidTorus) n =>
      (1 : ℤ)) = 0 := by
  rw [TriangulationB.signedCellSum_eq_finsum_faces]
  show ∑ᶠ s : {s : Finset (Fin (3 * 4)) //
    s ∈ (hollowTriangleCircle.prodComplex discTriangulation).faces},
      (-1 : ℤ) ^ (s.1.card - 1) • (1 : ℤ) = 0
  let _ := decidableMemSolidFaces
  rw [finsum_eq_sum_of_fintype]
  decide +kernel

end ComplementaryLemmas.HopfExterior
