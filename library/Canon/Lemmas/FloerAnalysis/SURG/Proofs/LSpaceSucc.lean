/-
The slope after an L-space surgery is an L-space surgery.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.FloerAnalysis.MovesConnectDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.LSP.Proofs.HatRank
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LSpaceAssembly

/-!
# The slope after an L-space surgery

Let `S³_p(K)`, `p ≥ 1`, be an L-space.  The exact triangle of the surgeries of slopes `∞`, `p`
and `p + 1` bounds the hat rank of `S³_{p+1}(K)` by `p + 1`, and the Euler characteristic bounds
the dimension of its combinatorial hat homology below by `|H₁| = p + 1`, so it is an L-space as
well (Ozsváth and Szabó).

## Main result

* `FloerAnalysis.Surgery.isLSpace_succ_of_isLSpace`: the slope after an L-space surgery.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Surgery

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The slope after an L-space surgery.** If the filling of slope `p ≥ 1` of a knot is an
L-space, so is the surgery of slope `p + 1`, given invariance along moves and the exact triangles
of twisted tubes.

Route: the triangle bounds the hat rank by `p + 1`
(`FloerAnalysis.Surgery.exists_surgeryRanks_of_isLSpace`), the order of `H₁` bounds it below
(`HeegaardFloer.IsHatHomology.firstHomologyOrder_le_finrank`). -/
theorem isLSpace_succ_of_isLSpace (I : BP.MoveInputs)
    (htri : ∀ (U : Knot.Tube K) (M₀ : Type) [TopologicalSpace M₀] [T2Space M₀]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
      (o₀ : Manifold.Orientation (𝓡 3) M₀),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 0) (fun _ => 1)
        o₀ →
      ∀ (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
        (o₁ : Manifold.Orientation (𝓡 3) M₁),
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 1) (fun _ => 1)
          o₁ →
        HasHatTriangle (Manifold.sphereOrientation 3) o₀ o₁)
    {p : ℤ} (hp : 1 ≤ p) (hY : DehnSurgery.IsKnotFilling T p 1 Y) (hL : IsLSpace Y)
    (hM : DehnSurgery.IsKnotFilling T (p + 1) 1 M) : IsLSpace M := by
  obtain ⟨hcY, hnY⟩ := compactSpace_and_connectedSpace_of_isKnotFilling hY
  obtain ⟨hcM, hnM⟩ := compactSpace_and_connectedSpace_of_isKnotFilling hM
  have hcount : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CodeCells.CountsPolygons D J := fun D A hD => by
    obtain ⟨G, h1, h2, hG⟩ := counts_in_nice_diagrams_polygonDomain D A hD
    exact ⟨G, h1, h2, fun J hJ x y φ hw hi =>
      ⟨fun f hf hf' => ((hG J hJ x y φ hw hi).1 f hf hf').2, (hG J hJ x y φ hw hi).2⟩⟩
  obtain ⟨R, hR, hRp, hstep⟩ := exists_surgeryRanks_of_isLSpace I
    (fun N _ _ _ _ _ _ o => (moves_connect_pointed_diagrams_proved o).2.2)
    (fun o => (moves_connect_pointed_diagrams_proved o).2.2) hcount
    (fun _ hnice => CodeCells.indexOneDomainsArePolygons hnice) htri hp hY hL
  obtain ⟨N₀, _, _, _, _, _, oN₀, oM, e, hN₀, -, he⟩ := exists_diffeomorph_of_isKnotFilling hM
  have hRM : IsHatRank oM (R (p + 1)) := (hR _ N₀ oN₀ hN₀).of_diffeomorph e he
  obtain ⟨hz, oM', hs⟩ := id hM
  have hord := (isRationalHomologySphere_and_firstHomologyOrder hz (by omega) hs).2
  obtain ⟨V, _, _, hV⟩ := exists_isHatHomology_of_smooth oM
  have hrank : finrank (ZMod 2) V = R (p + 1) :=
    (isHatRank_of_isHatHomology I (moves_connect_pointed_diagrams_proved oM).2.2 hcount
      (fun _ hnice => CodeCells.indexOneDomainsArePolygons hnice) hV).unique hRM
  have hlow := hV.firstHomologyOrder_le_finrank oM
  have hup := hstep p le_rfl
  refine ⟨by omega, V, inferInstance, inferInstance, hV, ?_⟩
  omega

end FloerAnalysis.Surgery

end
