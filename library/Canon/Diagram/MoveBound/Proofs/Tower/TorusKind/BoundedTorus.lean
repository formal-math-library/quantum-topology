/-
A bounded inner torus parallel to no boundary torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.Recursion
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.InnerTorusState
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Input
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.LeastTorus
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.TorsionFree

/-!
# Bounded tori

A polyhedral toral piece in space that is not geometrically atoroidal has connected least
coordinates among the carried states of the torus kind.  No split of them is proper, so they are
an indecomposable solution of the matching equations of the coned gluing and are bounded by the
size of the piece.  Their torus is then a bounded polyhedron in the interior, sixty storeys high,
and parallel to no boundary torus.

## Main results

* `LowDimensionalTopology.Tower.exists_bounded_torus`: `LowDimensionalTopology.Tower.HasBoundedTori 60`.
-/

open Set Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.TorusUniqueness LowDimensionalTopology.Tower.Carried
open Port (IsPLManifoldSet)
open TopManifold (IsTopologicalManifold)
open Diagram (iteratedExp)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space) [PathConnectedSpace K.space] (x₀ : K.space) {u : ℕ}
  {c : E3 × ℝ → E3} {ci : E3 → E3 × ℝ}

/-- **Indecomposable developing torus coordinates of the input of the torus kind give a bounded
inner torus** whose group is that of the translations keeping a class. -/
theorem exists_polyhedron_of_indecomposable (hcardT : (conedTets hK).card ≤ 5 * (128 * u + 4) ^ 12)
    (hcardV : (complexVertices hK).card ≤ 4 * (128 * u + 4) ^ 12)
    (hc : ContinuousOn c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hcX : MapsTo c (frontier K.space ×ˢ Icc (0 : ℝ) 1) K.space)
    (hinv : LeftInvOn ci c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hc0 : ∀ y ∈ frontier K.space, c (y, 0) = y)
    (htop : frontier (K.space \ c '' (frontier K.space ×ˢ Ico (0 : ℝ) 1)) =
      c '' (frontier K.space ×ˢ {1}))
    (hP : HasPiecesOn (iteratedExp 30 (u + 30)) c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hL : HasPiecesOn (iteratedExp 30 (u + 30)) ci (c '' (frontier K.space ×ˢ Icc (0 : ℝ) 1)))
    (hman : Canon.IsTopologicalManifoldWithBoundary 3 K.space)
    {x : Fin (conedTets hK).card × Fin 10 → ℕ} (hx : IsFlatCoordinates (conedGluing hK hX) x)
    (hcon : (conedGluing hK hX).IsConnectedCoordinates x)
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) ((conedGluing hK hX).sheetPerm hx.matching)
      fun φ => conedTranslation hK hX x₀ (φ.tetrahedron, φ.face))
    (hχ : (conedGluing hK hX).HasEulerCharacteristic x 0)
    (hind : IsIndecomposableSolution (conedGluing hK hX).matchingEquations x) :
    Nonempty (flatSurface x (conedGluing hK hX) ≃ₜ Circle × Circle) ∧
      ∃ F : Set K.space, IsInnerTorus F ∧ Subtype.val '' F ⊆ interior K.space ∧
        IsPolyhedronWith (iteratedExp 60 (u + 10)) (Subtype.val '' F) ∧
        ∀ ψ (M : Subgroup (FundamentalGroup K.space x₀)), (∀ a, a ∈ M ↔
            wallSetoid hx.matching (isEdgePlaced_conedTranslation hK hX x₀).mul_partner ψ
              (translate a ψ)) →
          ∃ (p : F) (r : Path (p : K.space) x₀), M = (FundamentalGroup.map (⟨Subtype.val,
            continuous_subtype_val⟩ : C(F, K.space)) p).range.map
              (FundamentalGroup.fundamentalGroupMulEquivOfPath r).toMonoidHom := by
  have hw : ∀ t (k : Fin 7),
      x (t, k.castLE (by norm_num)) ≤ 2 * solutionBound 1 (16 * (conedTets hK).card) :=
    fun t k => ((Finset.single_le_sum (f := x) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ _)).trans ((conedGluing hK hX).sum_le_of_indecomposable hind)).trans
        (Nat.le_mul_of_pos_left _ two_pos)
  obtain ⟨htor, F, hF, hFi, hpoly, hgroup, -⟩ :=
    exists_torusImage hK hX x₀ hc hcX hinv hc0 htop hP hL hx hcon hD hχ hman hw
  exact ⟨htor, F, hF, hFi, hpoly.mono (flatSize_le hcardT hcardV), hgroup⟩

/-- **A bounded torus parallel to no component of the boundary**, in each polyhedral toral piece
that is not geometrically atoroidal. -/
theorem exists_bounded_torus : HasBoundedTori 60 := by
  classical
  intro u P hu hPc hman hirr _ hT hg
  obtain ⟨K, hK, rfl, hX, hpc, hcardT, hcardV, c, ci, hc, hcX, hinv, hc0, htop, hP, hL⟩ :=
    exists_conedInput hu hPc hman
  obtain ⟨x₀⟩ : Nonempty K.space := hPc.nonempty.to_subtype
  set κ := conedTranslation hK hX x₀
  have hκ := isEdgePlaced_conedTranslation hK hX x₀
  have hrev := hasNoReversedEdge_conedGluing hK hX
  have hint : ∀ d : Fin (conedTets hK).card → Fin 4 → Fin 4 → ℤ,
      IsEdgeCocycle (conedGluing hK hX) d → IsExactCocycle (conedGluing hK hX) d :=
    fun d hd => isExactCocycle_conedGluing hK hX finrank_euclideanSpace_fin hd
  have hG : ∀ a : FundamentalGroup K.space x₀, a * a = 1 → a = 1 := fun a ha =>
    eq_one_of_mul_self_piece_in_space (isCompact_iff_compactSpace.2 hT.compactSpace) hman hirr ha
  obtain ⟨m, Q, hQ, hQs, hQC⟩ :=
    exists_carried_state_of_not_isGeomAtoroidal hK hX hman x₀ hT hg
  obtain ⟨x, hx, hcon, Λ, ⟨hΛ, hnp⟩, hcar⟩ :=
    exists_isLeastAmong_connected hrev hκ hint Q hQ hQs hQC
  obtain ⟨hflat, hχ⟩ := isFlatCoordinates_of_isLeastAmong hK hX x₀ hx hcon hG hΛ hcar
  have hind := isIndecomposableSolution_of_class hK hX x₀ hc hcX hinv hc0 htop hP hL hx hcon hG
    hΛ hcar ⟨hΛ, hnp⟩ hT (fun _ => True) (fun _ _ _ => Or.inl trivial)
    (fun _ _ _ _ _ => Or.inl trivial) fun z _ _ _ _ _ _ _ M hM _ =>
      or_iff_not_imp_right.2 fun h => ⟨hM, h⟩
  obtain ⟨htor, F, hF, hFi, hpoly, hgroup⟩ := exists_polyhedron_of_indecomposable hK hX x₀ hcardT
    hcardV hc hcX hinv hc0 htop hP hL hT.isOrientableManifold.1 hflat hcon hx.develops hχ hind
  refine ⟨Subtype.val '' F, hFi, hpoly, ?_, fun a _ W => ?_⟩
  · rwa [preimage_image_eq _ Subtype.val_injective]
  · rw [preimage_image_eq _ Subtype.val_injective]
    refine not_isParallelBy_of_isLeastAmong hK hX x₀ hx hcon hG hΛ hcar hnp hgroup htor
      (fun q hq => ?_) a W
    obtain ⟨b, -, hb1, hb⟩ := exists_apexWeight_lt_of_flatSurface hK hX hflat
    exact ((hb q hq).trans hb1).ne

end LowDimensionalTopology.Tower

end
