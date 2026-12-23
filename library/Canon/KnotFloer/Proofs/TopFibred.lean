/-
The top knot Floer group of a fibred knot is infinite cyclic.
-/
import Canon.KnotFloer.Proofs.Fibred.FibredTop
import Canon.KnotFloer.Statements
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.BottomEvaluations
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.MiddleSigns
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.SignedEndsAssembly
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.TopVertexEvaluations
import Canon.Lemmas.FloerApplications.Signs.Grid.Proofs.SignedRectangles
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Moves
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.FirstVertexSigned
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.MiddleVertexSigned
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedEndsAssembly
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TopVertexEvaluations

/-!
# The top group of a fibred knot

## Main results

* `KnotFloer.top_addEquiv_int_of_isFibred_proved`
-/

open scoped Manifold DirectSum

namespace KnotFloer

/-- The knot Floer group of a fibred knot at its genus is infinite cyclic.

Route: the diagram with one top generator is
`FarFloer.FibredDetection.exists_hasSingleTop_of_isFibred`, read off a surface exterior of the
knot.  In place of the first Chern class evaluated on the fibre, the level of a generator counts its
points over middle fibres (`Canon.Sutured.FilledFlow.Reading.isLevel_neg_fibreCount`).  In place of
invariance of the knot Floer complex, moves keep only a line at the top level
(`FarFloer.Signs.isKeptByRigidMoves_hasTopLine`), with the signs of systems of orientations; the
identification with grid homology is `FarFloer.Signs.hasRectangleCounts`.  In place of detection of
the genus, the group at the genus is non-zero by the Euler characteristic and the degree of the
Alexander polynomial (`FarFloer.FibredDetection.coeff_genus_ne_zero_of_isFibred`).  Genus zero is
`FarFloer.FibredDetection.top_addEquiv_int_of_genus_eq_zero`. -/
theorem top_addEquiv_int_of_isFibred_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsFibred K)
    {n : ℕ} (G : Grid.Diagram n) (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n) :
    Nonempty
      ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ)) ≃+ ℤ) :=
  FarFloer.FibredDetection.nonempty_top_addEquiv_int_of_isFibred
    (FarFloer.Signs.isKeptByRigidMoves_hasTopLine
      (FarFloer.Signs.hasSignedEnds_of_gluedSigns (Fin.forall_fin_succ.2
        ⟨FarFloer.Signs.hasGluedSigns_top, Fin.forall_fin_two.2
          ⟨FarFloer.Signs.hasGluedSigns_middle, FarFloer.Signs.hasGluedSigns_first⟩⟩))
      (FarFloer.Based.hasHatSignedEnds_of_gluedSigns (Fin.forall_fin_succ.2
        ⟨FarFloer.Based.hasHatGluedSigns_top, Fin.forall_fin_two.2
          ⟨FarFloer.Based.hasHatGluedSigns_middle, FarFloer.Based.hasHatGluedSigns_bottom⟩⟩)))
    (fun G hn => FarFloer.Signs.hasRectangleCounts G hn) hK G hG S i

end KnotFloer
