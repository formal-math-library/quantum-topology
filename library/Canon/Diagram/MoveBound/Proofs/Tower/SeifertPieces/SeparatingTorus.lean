/-
A bounded torus of a drilled level between its two tori.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledCable
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledToral
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.FibreWinding
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SideWinding
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.WindingTorus

/-!
# The bounded separating torus of a drilled level

In a level with one torus drilled along a fibre, the strip map and a map that winds along the fibre
have independent windings on an inner torus that separates the two tori and dependent windings on
one with a side in the interior.  The cabling torus has independent windings and is not
peripheral, so a bounded torus that is not peripheral separates the two tori.

## Main results

* `LowDimensionalTopology.Tower.IsCollarDrilled.exists_separatingTorus`.
-/

open Set Topology
open Diagram
open NormalSurfaces.TorusUniqueness (IsToralPiece IsInnerTorus)

noncomputable section

namespace LowDimensionalTopology.Tower.IsCollarDrilled

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Set E3} {h : ∀ x : X, FundamentalGroup X x} {t N u : ℕ}
  {c : E3 × ℝ → E3} {ci : E3 → E3 × ℝ} {χ : ℂ → E3} {d : E3 → ℂ} {τ : SolidTori 1}

/-- **A bounded torus separates the torus of a drilled level from that of the tube.** -/
theorem exists_separatingTorus (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hT : IsToralPiece X) (S : Manifold3.SeifertFibration X)
    (hu : IsPolyhedronWith u (X \ τ.openSet)) :
    ∃ T ⊆ interior (X \ τ.openSet), IsPolyhedronWith (iteratedExp 60 (u + 10)) T ∧
      IsInnerTorus (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet)) ∧
      (∀ y : (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet)),
        ¬ IsPeripheral (y : ↥(X \ τ.openSet))
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
            C((Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet)), ↥(X \ τ.openSet))) y).range) ∧
      ∀ a b : ↥(X \ τ.openSet), (a : E3) ∈ frontier X → (b : E3) ∈ frontier τ.openSet →
        connectedComponentIn (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet))ᶜ a ≠
          connectedComponentIn (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet))ᶜ b := by
  have hXc := hX.polyhedron.isCompact
  obtain ⟨hY, -, hYl, hincl⟩ := hd.exists_isFibreClass hX
  replace hYl := hYl hu
  obtain ⟨Φ, hΦ⟩ := hX.exists_circleHom_fibre_ne_one hconn hT S
  obtain ⟨F, hF⟩ := hd.exists_stripMap hXc
  have hfr := frontier_drilled hXc.isClosed hd.closure_subset
  have hYcl : IsClosed (X \ τ.openSet) := hu.isCompact.isClosed
  have hpre : ∀ {T : Set E3}, IsPreconnected T → T ⊆ frontier (X \ τ.openSet) →
      IsPreconnected (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet)) := fun hT hTf => by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 (hTf.trans hYcl.frontier_subset)]
  have htube : IsPreconnected (frontier τ.openSet) := by
    rw [frontier_openSet_eq]; exact τ.isPreconnected_torus 0
  have hne : (frontier τ.openSet).Nonempty := by
    rw [frontier_openSet_eq]
    exact ⟨_, mem_image_of_mem _ ((mk_mem_prod (mem_univ (1 : Circle))
      (mem_sphere_zero_iff_norm.2 norm_one : (1 : ℂ) ∈ Metric.sphere 0 1)))⟩
  obtain ⟨a₀, ha₀⟩ := hconn.nonempty
  obtain ⟨b₀, hb₀⟩ := hne
  have hmem : ∀ {z}, z ∈ frontier X ∪ frontier τ.openSet → z ∈ X \ τ.openSet :=
    fun hz => hYcl.frontier_subset (hfr ▸ hz)
  obtain ⟨T, hTi, hTp, hTt, hTnp, hTsep⟩ := exists_windingTorus hu hYl.isConnected hYl.isManifold
    hYl.isIrreducible (hd.isToralPiece hX) F
    (Φ.comp ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩)
    (A := Subtype.val ⁻¹' frontier X) (B := Subtype.val ⁻¹' frontier τ.openSet)
    (hpre hconn.isPreconnected (hfr ▸ subset_union_left)) (hpre htube (hfr ▸ subset_union_right))
    ⟨⟨a₀, hmem (Or.inl ha₀)⟩, ha₀⟩ ⟨⟨b₀, hmem (Or.inr hb₀)⟩, hb₀⟩
    (fun p => by rw [hfr]; rfl)
    (fun V hV hVi a ha b hb hsep y => by
      obtain ⟨⟨e, he, -, heV⟩, -⟩ := hV
      let E : Circle × Circle ≃ₜ V :=
        (he.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
          (Homeomorph.setCongr heV)
      have : LocallyPathConnectedSpace Circle :=
        ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
      have : LocallyPathConnectedSpace V :=
        E.symm.isOpenEmbedding.locallyPathConnectedSpace
      have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
      have : ConnectedSpace V := E.surjective.connectedSpace E.continuous
      have : PathConnectedSpace V := pathConnectedSpace_iff_connectedSpace.2 inferInstance
      have hVc : IsClosed V :=
        heV ▸ (isCompact_range (he.continuous.comp (by fun_prop))).isClosed
      obtain ⟨s, r, hsr⟩ := hd.exists_toAdd_mul_ne_of_separates hX hconn Φ hΦ hF hVc
        (fun z hz => hVi (mem_image_of_mem _ hz)) ha hb hsep y
      exact ⟨s, r, hsr⟩)
    (fun V hV q hq hmiss y s r =>
      toAdd_mul_eq_of_side hu.isCompact hYl.isManifold hV hq hmiss _ _ y s r)
    (by
      obtain ⟨S₀, x, p, hS, hnp, hdet⟩ :=
        hd.exists_cablingTorus hX hconn hT hYl hincl Φ hΦ hF ⟨a₀, hmem (Or.inl ha₀)⟩
      exact ⟨S₀, x, _, p, hS, hnp, hdet⟩)
  exact ⟨T, hTi, hTp, hTt, hTnp, fun a b ha hb => hTsep a ha b hb⟩

end LowDimensionalTopology.Tower.IsCollarDrilled

end
