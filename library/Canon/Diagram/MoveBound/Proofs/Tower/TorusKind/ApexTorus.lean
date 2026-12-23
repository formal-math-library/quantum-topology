/-
Flat tori and the two boundary tori of a piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.ApexParity
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Flat
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.FlatTorus

/-!
# The torus of flat coordinates and the frontier

Let the frontier of the manifold of a coned gluing be two preconnected sets.  The torus of
connected developing flat coordinates of Euler characteristic zero is then a polyhedron in the
interior that separates the two when the coordinates tell the apexes apart, and that has a side
without frontier points when they do not.

## Main results

* `LowDimensionalTopology.Tower.exists_apexTorus`.
-/

open Set NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.TorusUniqueness (IsInnerTorus)
open LowDimensionalTopology.Tower.Carried (wallSetoid)
open Port (IsPLManifoldSet)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space) [PathConnectedSpace K.space] (x₀ : K.space)

/-- **The torus of flat coordinates**: an inner torus, a bounded polyhedron in the interior, with
the translations keeping a class as its group; it separates the two parts of the frontier when the
coordinates tell the apexes apart, and has a side without frontier points when they do not. -/
theorem exists_apexTorus {P L : ℕ} {c : E3 × ℝ → E3} {ci : E3 → E3 × ℝ}
    (hc : ContinuousOn c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hcX : MapsTo c (frontier K.space ×ˢ Icc (0 : ℝ) 1) K.space)
    (hinv : LeftInvOn ci c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hc0 : ∀ y ∈ frontier K.space, c (y, 0) = y)
    (htop : frontier (K.space \ c '' (frontier K.space ×ˢ Ico (0 : ℝ) 1)) =
      c '' (frontier K.space ×ˢ {1}))
    (hP : HasPiecesOn P c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hL : HasPiecesOn L ci (c '' (frontier K.space ×ˢ Icc (0 : ℝ) 1)))
    {A B : Set K.space} (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAB : ∀ p : K.space, (p : E3) ∈ frontier K.space ↔ p ∈ A ∪ B)
    {y : Fin (conedTets hK).card × Fin 10 → ℕ}
    (hy : IsFlatCoordinates (conedGluing hK hX) y)
    (hcon : (conedGluing hK hX).IsConnectedCoordinates y)
    (hD : FlagMove.Develops (endPerm y) (sidePerm y) ((conedGluing hK hX).sheetPerm hy.matching)
      fun φ => conedTranslation hK hX x₀ (φ.tetrahedron, φ.face))
    (hχ : (conedGluing hK hX).HasEulerCharacteristic y 0) {w : ℕ}
    (hw : ∀ t (k : Fin 7), y (t, k.castLE (by norm_num)) ≤ w) :
    Nonempty (flatSurface y (conedGluing hK hX) ≃ₜ Circle × Circle) ∧
      ∃ F : Set K.space, IsInnerTorus F ∧ Subtype.val '' F ⊆ interior K.space ∧
        IsPolyhedronWith ((conedTets hK).card * (7 * w *
          (6 * ((P * L + 1 + P) * ((complexVertices hK).card + 2)) ^ 2 + 128 * 200 ^ 12 + 2)
            ^ 12)) (Subtype.val '' F) ∧
        (∀ ψ (M : Subgroup (FundamentalGroup K.space x₀)), (∀ a, a ∈ M ↔
            wallSetoid hy.matching (isEdgePlaced_conedTranslation hK hX x₀).mul_partner ψ
              (translate a ψ)) →
          ∃ (p : F) (r : Path (p : K.space) x₀), M = (FundamentalGroup.map (⟨Subtype.val,
            continuous_subtype_val⟩ : C(F, K.space)) p).range.map
              (FundamentalGroup.fundamentalGroupMulEquivOfPath r).toMonoidHom) ∧
        (IsApexSeparating hK hX y → ∀ a ∈ A, ∀ a' ∈ B,
          connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ a') ∧
        (¬ IsApexSeparating hK hX y → ∃ q, q ∉ F ∧
          ∀ p ∈ connectedComponentIn Fᶜ q, (p : E3) ∉ frontier K.space) := by
  obtain ⟨b, -, hb0, hb1, hS, e, hfr, hH, hint, hpoly⟩ :=
    exists_flatImage hK hX hc hcX hinv hc0 htop hP hL hy hw (b₀ := 0) one_pos
  obtain ⟨htor, hF, hgroup⟩ :=
    exists_flatTorus hK hX hy hS e x₀ hcon hD (isEdgePlaced_conedTranslation hK hX x₀).mul_partner
      hχ hb1 hfr hH
  refine ⟨htor, _, hF, hint, hpoly, hgroup, fun hsep a ha a' ha' =>
    (hsep.separates hy hb0 hb1 hS e hfr hA hB hAB ha ha').2.2, fun hns => ?_⟩
  obtain ⟨T⟩ := htor
  exact exists_component_without_frontier hy hns hb0 ⟨_, (T.symm (1, 1)).2⟩ hS e hfr

end LowDimensionalTopology.Tower

end
