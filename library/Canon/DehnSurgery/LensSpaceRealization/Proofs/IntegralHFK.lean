/-
Lens space surgery knots have the integral knot Floer homology of Berge knots: the proof.
-/
import Canon.DehnSurgery.LensSpaceRealization.Proofs.OrientedModel
import Canon.DehnSurgery.LensSpaceRealization.Statements
import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.IntegralGroups
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.SurgerySlope

/-!
# Lens space surgeries have the knot Floer homology of a Berge knot

* `Knot.exists_isDoublyPrimitive_surgery_integralHFK_proved`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

open FurtherProofs.LensSpaceIntegral

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

/-- The proof of `Knot.exists_isDoublyPrimitive_surgery_integralHFK`.

Route: Greene's proof, with these lemmas for the results it cites. The knot of the Berge list with
the surgery and the Alexander polynomial of the given one is
`FurtherProofs.LensSpaceIntegral.exists_isDoublyPrimitive_alexander`; his classification of the
linear changemaker lattices is `FurtherProofs.LensSpaceIntegral.exists_isBergeParameter_of_chain`.
Departures: for correction terms stand the torsion of the lens space
(`FurtherProofs.TorsionIdentity.exists_torsion_identity`) and Walker's formula
(`FurtherProofs.IntegralGamma.gamma_sub_dedekindSum_eq`), for Donaldson's theorem Elkies' basis of
a glued lattice (`FurtherProofs.LensSpaceIntegral.exists_isBergeParameter_and_degree_le`), and for
Rasmussen's comparison of the knots in the lens space the equality of their polynomials
(`FurtherProofs.LensSpaceIntegral.eq_of_torsion`). For Ozsváth–Szabó's theorem that the polynomial
determines the groups stand staircases modulo two
(`FurtherProofs.LensSpaceIntegral.exists_isStaircaseOf_of_lensSpace_surgery`) and groups without
torsion (`FurtherProofs.LensSpaceIntegral.isAddTorsionFree_gridHomology_of_lensSpace_surgery`): by
the surgery triangles (`FurtherProofs.LensSpaceIntegral.exists_hatTriangles`) the hooks of the
knot complex have rank one modulo every prime. Negative slopes are mirrored. -/
theorem exists_isDoublyPrimitive_surgery_integralHFK_proved
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (p : ℤ) (_hp : p ≠ 0)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![1] oM)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : ∃ (n : ℕ) (q : ℤ), 1 ≤ n ∧ IsCoprime (n : ℤ) q ∧
      Nonempty (L ≃ₜ Manifold3.LensSpace n q))
    (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T' : Tube B)
      (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M')
      (_ : IsManifold (𝓡 3) ∞ M') (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![p] ![1] oM' ∧
        oM'.HomeomorphPreserves oL h' ∧
        (∃ (a : ℕ) (G : Grid.Diagram a), G.Presents K ∧ Nonempty (Grid.SignAssignment a)) ∧
        (∃ (b : ℕ) (G' : Grid.Diagram b), G'.Presents B ∧ Nonempty (Grid.SignAssignment b)) ∧
        ∀ (a b : ℕ) (G : Grid.Diagram a) (G' : Grid.Diagram b), G.Presents K → G'.Presents B →
          ∀ (S : Grid.SignAssignment a) (S' : Grid.SignAssignment b) (i : Fin a) (j : Fin b)
            (d s : ℤ),
            Nonempty (G.gridHomology ℤ S.sign {i} d (fun _ => (s : ℚ)) ≃+
              G'.gridHomology ℤ S'.sign {j} d (fun _ => (s : ℚ))) := by
  obtain ⟨n, q₀, hn, hnq, ⟨g⟩⟩ := hL
  obtain ⟨q, hLq⟩ := FarFloer.LensSpace.exists_isOrientedLensSpace_of_homeomorph hn hnq oL g
  have hpn := natAbs_eq_of_surgery hT hM hLq h
  have hgrid : ∀ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∃ (a : ℕ) (G : Grid.Diagram a), G.Presents K ∧ Nonempty (Grid.SignAssignment a) := fun K =>
    let ⟨a, G, _, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
    ⟨a, G, hG, Grid.nonempty_signAssignment a⟩
  rcases (show p = (n : ℤ) ∨ p = -(n : ℤ) by omega) with rfl | rfl
  · obtain ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh', H⟩ :=
      exists_isDoublyPrimitive_sparse hT hn hM hLq hh
    refine ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh', hgrid K, hgrid B,
      fun a b G G' hG hG' S S' i j d s => ?_⟩
    obtain ⟨hs, hs', ⟨e⟩⟩ := H a b G G' hG hG' i j d s
    exact hs.nonempty_addEquiv hs' S S' e
  -- a negative slope is the positive slope of the mirror image
  obtain ⟨T₀, hT₀, hM₀⟩ := exists_surgery_mirror hT hM
  rw [neg_neg] at hM₀
  obtain ⟨q', hLq'⟩ := FarFloer.LensSpace.exists_isOrientedLensSpace_of_homeomorph hn hnq (-oL) g
  obtain ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh', H⟩ :=
    exists_isDoublyPrimitive_sparse hT₀ hn hM₀ hLq' hh.neg_neg
  obtain ⟨T'', hT'', hM''⟩ := exists_surgery_mirror hT' hM'
  refine ⟨_, T'', M', i₁, i₂, i₃, -oM', h', hB.mapDiffeo _, hT'', hM'', ?_, hgrid K, hgrid _,
    fun a b G G' hG hG' S S' i j d s => ?_⟩
  · have := hh'.neg_neg
    rwa [Manifold.Orientation.neg_neg] at this
  rw [← Link.sphereMirror_eq_reflected] at hG'
  have hGm := GridConcordance.presents_reflectCols hG
  rw [Link.sphereMirror_eq_reflected] at hGm
  have hG'm := GridConcordance.presents_reflectCols hG'
  rw [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq] at hG'm
  obtain ⟨hs, hs', e⟩ := H a b _ _ hGm hG'm i j (-d) (-s)
  obtain ⟨e'⟩ := nonempty_gridHomology_equiv_of_reflectCols hG.comp_eq hG'.comp_eq e
  exact (hs.of_reflectCols hG.comp_eq).nonempty_addEquiv (hs'.of_reflectCols hG'.comp_eq) S S' e'

end Knot

end
