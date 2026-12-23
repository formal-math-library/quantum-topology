/-
The smoothed boundary of a shadowed manifold in the row of its shadow.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Positive
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.RowUntwists
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.Sum
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.LevelConnected
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori.Parameters
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.SettingRow

/-!
# The boundary in the row of a shadow

The level set around a triangulated shadow is cut into the regions of the blocks of its row and
the solid tori over its triangles.  Read in a smoothing of the boundary the pictures of the blocks
preserve orientation, and twice the framings of the tori with the halves of the bands add up over
each region to twice its gleam.

Route: `exists_positiveCornerPictures`, `IsCornerPictures.exists_rowTori`,
`IsSetting.sum_two_mul_add_rowHalves` and `IsSetting.sum_sideTurns_eq_gleam`.

## Main results

* `Canon.ShadowRow.exists_rowPictures`: the pictures.
-/

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open Canon.CraneYetter
open scoped Manifold ContDiff

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E]

open Classical in
/-- **The smoothed boundary is pictured in the row**, with framings adding up to the gleams. -/
theorem exists_rowPictures (W : SimplicialComplex ℝ E) (oW : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hc : IsConnected W.space) (X : Set E)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hcol : PolyhedronCollapses W.space X)
    (T : SimplicialComplex ℝ E) (ε : T.RegionOrientation) (hT : T.faces.Finite)
    (hTX : T.space = X) (L : ∀ Y : Regions X, RegionLineField oW X Y.1) (g : Regions X → ℤ)
    (hg : ∀ Y, IsHalfTurnCount (L Y).gleam (g Y))
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (h : (W.boundary 4).space ≃ₜ M) (hs : oW.IsBoundarySmoothing h o) :
    ∃ (T' : SimplicialComplex ℝ E) (ε' : T'.RegionOrientation) (F' : T'.GermFrame)
      (_ : Nonempty (Triangle T')) (hK : IsSpineComplex T')
      (region' : Finset E → Regions X) (n : Triangle T' → ℤ),
      IsSurfaceRefinement T' T ∧ IsInducedOrientation ε ε' ∧
      (∀ t ∈ T'.faces, t.card = 3 →
        (region' t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y)) ∧
      ∀ [Fintype (Triangle T')] [Fintype (RowBlock ε' F')],
        (∀ Y, g Y = ∑ Δ with region' Δ.1 = Y, (2 * n Δ + rowHalves ε' F' Δ)) ∧
        ∀ turn : Triangle T' → ℝ → ℝ, (∀ Δ, Continuous (turn Δ) ∧
          (∀ x ≤ 1 / 4, turn Δ x = 0) ∧ ∀ x, 3 / 4 ≤ x → turn Δ x = n Δ) →
            IsPicturedIn (rowData ε' F' hK n) turn o := by
  obtain ⟨K, cube, hS⟩ := exists_isSetting hW oW hX hT hTX
  obtain ⟨hK, href, hne, ε', F, region, hind, -, hreg⟩ := hS.exists_row hX.1 hT ε
  have := hne
  obtain ⟨ends, θ, hθ⟩ := hS.exists_vertexAngles
  obtain ⟨Y, Φ, ⟨o', h', hs', hY⟩, hflat⟩ := exists_levelManifold hW oW hX hcol
    hS.isManifold.1 hS.isSubdivision hS.fullSet_eq
  -- pictures in the corners, each preserving orientation along `Φ.symm`
  obtain ⟨U⟩ := nonempty_rowUntwist ε' F
  obtain ⟨reg, face, coord, rim, angle, P, hP, hpos'⟩ :=
    exists_positiveCornerPictures hK hS.isManifold.1 (fun v hv => (hθ v hv).1)
      (fun v hv => (hθ v hv).2.1) U (e := fun y => (Φ.symm y : E))
      (continuous_subtype_val.comp Φ.symm.continuous)
      (Subtype.val_injective.comp Φ.symm.injective)
      (by rw [Set.range_comp', Φ.symm.range_coe, Set.image_univ, Subtype.range_coe])
  have hpos := fun ξ => (hpos' ξ).1
  have hends : ∀ v t, (ends v t false : Finset E) ∪ ends v t true = t := fun v t =>
    (hθ v ((restrict K X).down_closed t.2.1
      (Finset.singleton_subset_iff.2 t.2.2.1) (Finset.singleton_nonempty v))).2.1.union_ends t
  -- turned pictures and framings
  obtain ⟨φ, hφ⟩ := hS.exists_fibreParameters
  obtain ⟨H, H', chart, lo, hi, place, turn, base, n, coord₁, angle₁, Q, Ang, hiso, hsym, hid,
    hcoord, hC, htor, hAng, hpos₁⟩ :=
    hP.exists_rowTori hK hS.isManifold.1 hends Φ.symm hpos
      (fun Δ => (hφ Δ).1) (fun Δ => (hφ Δ).2)
  refine ⟨restrict K X, ε', F, hne, hK, region, n, href, hind, hreg, ?_⟩
  intro _ _
  refine ⟨fun Y' => ?_, fun turn' hturn' => ?_⟩
  · -- the turns along the sides add up to twice the gleam
    choose p κ A hp hεp hA using fun Δ => hS.exists_listedFrame (ε := ε') Δ
    have hsum := hS.sum_two_mul_add_rowHalves hW hK hS.isManifold.1 hP hends hflat hpos
      (fun Δ => (hφ Δ).1) (fun Δ => (hφ Δ).2) hiso hsym hid hcoord hC htor hAng hX.1 hreg hp hεp
      hA Y'
    have hB7 := hS.sum_sideTurns_eq_gleam hX.1 hK hp hεp hA
      (ν := fun Δ => cornerDirection (A Δ) (cube (p Δ 0))) (fun Δ z hz => by
        have hord : (restrict K X).IsOrderedFace (p Δ) := by
          by_contra hn
          exact one_ne_zero ((hεp Δ).symm.trans (ε'.toFun_eq_zero _ hn))
        rw [coe_cornerDirection (hS.cornerNormal_ne_zero (hA Δ) hord ⟨0, rfl⟩ (by rwa [hp Δ])),
          Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div])
      (Ψ := edgePath coord H') (fun v w hf _ hlt => hP.isEdgeIsotopy_edgePath hK hiso hsym hid
        (fun ξ η k hk l hl he => mirror_of_faceChart hcoord ξ η k hk l hl he) hf hlt) Y' (L Y')
    exact_mod_cast (hg Y').trans (hB7.symm.trans hsum.symm)
  · exact hP.isPicturedIn hK (hS.isConnected_levelSet hc hX.1.1 hcol) n Q
      (fun Δ => (hC.bijOn_chart Δ).image_eq) htor Φ.symm hpos₁ hturn'
      (areOrientedHomeomorphic_of_smoothings hs ⟨o', h', hs', hY⟩)

end Canon.ShadowRow

end
