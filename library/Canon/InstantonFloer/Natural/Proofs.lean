/-
Reduced singular instanton homology detects the unknot: proof.
-/
import Canon.Bridge.Proofs.Knot.GenusZeroUnknot
import Canon.InstantonFloer.Natural.Statements
import Canon.Lemmas.InstantonFloer.MeridianExists
import Canon.Lemmas.FurtherProofs.SingularDetection.Proofs.SliceRank
import Canon.Lemmas.FurtherProofs.SingularDetection.Unknot

/-!
# Reduced singular instanton homology detects the unknot: the proof

## Main results

* `SingularInstanton.two_le_rank`: the rank for **knotted knots**.
* `SingularInstanton.reducedHomology_detects_unknot_proved`: **detection of the unknot**.
-/

open scoped Manifold Quaternion
open SingularInstanton FurtherProofs

noncomputable section

namespace SingularInstanton

/-- **Knotted knots** have reduced homology of rank at least two. -/
theorem two_le_rank {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ¬K.IsotopicB Knot.unknot.toSphere) {t : ℝ} {v : TangentSpace (𝓡 3) (K 0 t)}
    (D : MeridianDisk K 0 t v) {A₀ : Form} (a : AuxData D.arcLink A₀)
    (J : TangentField D.arcLink.link) : 2 ≤ Module.rank ℤ (reducedHomology D a J) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_presents_equiv_homology a J
  have h := Nat.pos_of_ne_zero fun h =>
    hK (Knot.isotopicB_unknot_toSphere_of_genus_eq_zero K h)
  exact (SingularDetection.two_le_rank_homology h D hN).trans_eq e.toIntLinearEquiv.rank_eq.symm

-- the instance that the file of the statement finds
attribute [local instance 10] GaugeAnalysis.isManifold_sphere_three in
/-- **Reduced singular instanton homology detects the unknot.**

Route: the published proof computes the group of the unknot from one flat connection
(Proposition 4.1), identifies the rational group of a knot with the sutured instanton homology of
its exterior by excision along tori (Proposition 1.4), and uses that the latter has rank at least
two when the knot is knotted.  Here the complex is that of a closed orbifold
(`FurtherProofs.Orbifold.exists_presents`), whose homology depends on the link and the arc only
(`FurtherProofs.Orbifold.FloerSlice.nonempty_equiv_of_presents`).  The Hopf link with its arc has
one flat connection (`FurtherProofs.Orbifold.exists_hopfSlice`), so its homology is `ℤ`
(`FurtherProofs.Orbifold.exists_presents_greatDisk`).  Departure: in place of the isomorphism of
Proposition 1.4 excision gives an inequality of ranks
(`FurtherProofs.SingularDetection.exists_finrank_le_rank`).  For a knot of positive genus the
capped Seifert surface of least genus has an eigenvalue that is not zero, so the ranks are at least
two (`FurtherProofs.SingularDetection.two_le_finrank_maxGenEigenspace`); knots of genus zero are
unknotted (`Knot.isotopicB_unknot_toSphere_of_genus_eq_zero`). -/
theorem reducedHomology_detects_unknot_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ t : ℝ, ∃ v : TangentSpace (𝓡 3) (K 0 t), Nonempty (MeridianDisk K 0 t v)) ∧
      (∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K 0 t)) (D : MeridianDisk K 0 t v),
        (∃ A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ], Nonempty (AuxData D.arcLink A₀)) ∧
          Nonempty (TangentField D.arcLink.link)) ∧
      ∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K 0 t)) (D : MeridianDisk K 0 t v)
        (A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ]) (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link),
        (K.IsotopicB Knot.unknot.toSphere → Nonempty (reducedHomology D a J ≃+ ℤ)) ∧
          (Module.rank ℤ (reducedHomology D a J) = 1 ↔ K.IsotopicB Knot.unknot.toSphere) ∧
          (¬K.IsotopicB Knot.unknot.toSphere → 2 ≤ Module.rank ℤ (reducedHomology D a J)) := by
  refine ⟨exists_nonempty_meridianDisk K 0, fun t v D => ⟨?_, nonempty_tangentField _⟩,
    fun t v D A₀ a J => ⟨fun h => nonempty_reducedHomology_equiv_int h D a J,
      ⟨fun h => ?_, fun h => ?_⟩, fun h => two_le_rank h D a J⟩⟩
  · obtain ⟨A₀, a, -⟩ := exists_auxData D
    exact ⟨A₀, ⟨a⟩⟩
  · by_contra hK
    exact absurd ((two_le_rank hK D a J).trans_eq h) (by norm_num)
  · obtain ⟨e⟩ := nonempty_reducedHomology_equiv_int h D a J
    exact e.toIntLinearEquiv.rank_eq.trans (Module.rank_self ℤ)

end SingularInstanton
