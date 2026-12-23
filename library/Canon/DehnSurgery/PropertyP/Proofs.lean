/-
Non-trivial knots have Property P: proof.
-/
import Canon.Bridge.Proofs.DehnSurgery.GordonLuecke
import Canon.DehnSurgery.PropertyP.Statements
import Canon.Lemmas.DehnSurgery.KnotFillingAbelianization
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Riemannian.SphericalSpaceForm.Proofs

/-!
# Property P

* `DehnSurgery.propertyP_proved`: non-trivial knots have Property P.
-/

open scoped Manifold ContDiff

namespace DehnSurgery

/-- The proof of `DehnSurgery.propertyP`.

Route: a surgery with trivial fundamental group is the 3-sphere by the Poincaré conjecture
(`Riemannian.poincare_and_elliptisation_proved`), and surgery along a slope other than the
meridian gives the 3-sphere only on the unknot, by the theorem of Gordon and Luecke
(`Manifold3.IsOrientedDehnSurgery.isotopicB_unknot_of_homeomorph_sphere`). This replaces
Kronheimer and Mrowka's instanton argument and the cyclic surgery theorem. -/
theorem propertyP_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K)
    (p q : ℤ) (hq : q ≠ 0)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : IsKnotFilling T p q M) :
    (∀ x : M, Nontrivial (FundamentalGroup M x)) ∧ ¬ SimplyConnectedSpace M := by
  have hpath := hM.pathConnectedSpace
  obtain ⟨hT, oM, hs⟩ := hM
  have hT2 : T2Space M := hs.1
  have hcpt : CompactSpace M := by
    obtain ⟨-, -, e, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := id hs
    exact Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
      (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  have hnot : ∀ x : M, ¬ Subsingleton (FundamentalGroup M x) := by
    intro x hx
    have hsc : SimplyConnectedSpace M :=
      simply_connected_iff_loops_nullhomotopic.2 ⟨hpath, fun y γ => by
        have : Subsingleton (FundamentalGroup M y) :=
          (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x).injective.subsingleton
        exact Quotient.exact (Subsingleton.elim (α := FundamentalGroup M y) ⟦γ⟧ ⟦Path.refl y⟧)⟩
    obtain ⟨φ⟩ := (Riemannian.poincare_and_elliptisation_proved M ⟨oM⟩ x inferInstance).2 hsc
    exact hK (hs.isotopicB_unknot_of_homeomorph_sphere hT hq φ.toHomeomorph)
  refine ⟨fun x => not_subsingleton_iff_nontrivial.1 (hnot x), fun hsc => ?_⟩
  obtain ⟨x⟩ := hpath.nonempty
  exact hnot x inferInstance

end DehnSurgery
