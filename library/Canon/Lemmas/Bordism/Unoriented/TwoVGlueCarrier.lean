/-
The manifold of a vertical gluing of two bordisms between bordisms.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Lemmas.Topology.GluedSpace
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Bordism.Unoriented.TwoCollar
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The manifold of a vertical gluing

For bordisms between bordisms `W₁ : TwoBordism S T` and `W₂ : TwoBordism T U`, the space
`Unoriented.BordismB.TwoBordism.VGlueCarrier W₁ W₂` is the union of `W₁` and `W₂` in which the
target face of `W₁` is identified with the source face of `W₂`, both being copies of `T`.  It is
a compact Hausdorff space, and the collars of `T` in `W₁` and `W₂` make it a smooth manifold with
corners: `W₁` and `W₂` minus the common face are open submanifolds, and the two collars fit
together to a smooth bicollar of `T`.

## Main definitions

* `Unoriented.BordismB.TwoBordism.VGlueCarrier W₁ W₂`: the glued space, with its smooth
  structure.
* `Unoriented.BordismB.TwoBordism.vglueInl W₁ W₂`, `vglueInr W₁ W₂`: the maps from `W₁` and
  `W₂`.

## Main results

The clauses of `Unoriented.BordismB.TwoBordism.IsVGluing` which concern the manifold and the two
maps only: `continuous_vglueInl`, `injective_vglueInl`, `range_vglueInl_union_range_vglueInr`,
`vglueInl_eq_vglueInr_iff`, `isLocalDiffeomorphAt_vglueInl`,
`isLocalDiffeomorphAt_verticalBicollar_vglue`, and their companions for the second piece.

The collar of the source of `W₁` and the collar of the target of `W₂`, followed by the two maps,
are collars in the glued space with disjoint images
(`isLocalDiffeomorph_vglueInl_sourceCollar`, `isLocalDiffeomorph_vglueInr_targetCollar`,
`disjoint_range_vglue_sourceCollar_targetCollar`).  The boundary of the glued space consists of
the boundary points of `W₁` and `W₂` away from the common face and of the boundary points of
`T` (`mem_boundary_vglue_iff`).
-/

namespace Unoriented

open scoped Manifold ContDiff
open Topology Set Function

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T U : BordismB M N}

/-- The space underlying a vertical gluing of two bordisms between bordisms: the disjoint union
of `W₁` and `W₂` in which each point `W₁.targetCollar (0, q)` of the target face of `W₁` is
identified with the point `W₂.sourceCollar (0, q)` of the source face of `W₂`. -/
def VGlueCarrier (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) : Type :=
  GluedSpace (fun q : T.carrier => W₁.targetCollar (Manifold.halfLineMk 0, q))
    (fun q : T.carrier => W₂.sourceCollar (Manifold.halfLineMk 0, q))

variable (W₁ : TwoBordism S T) (W₂ : TwoBordism T U)

/-- The map from the first bordism into the glued space. -/
def vglueInl (w : W₁.carrier) : VGlueCarrier W₁ W₂ :=
  GluedSpace.inl _ _ w

/-- The map from the second bordism into the glued space. -/
def vglueInr (w : W₂.carrier) : VGlueCarrier W₁ W₂ :=
  GluedSpace.inr _ _ w

/-- The glued space carries the quotient topology of the disjoint union. -/
instance VGlueCarrier.instTopologicalSpace : TopologicalSpace (VGlueCarrier W₁ W₂) :=
  inferInstanceAs (TopologicalSpace (GluedSpace _ _))

instance VGlueCarrier.instCompactSpace : CompactSpace (VGlueCarrier W₁ W₂) :=
  inferInstanceAs (CompactSpace (GluedSpace _ _))

instance VGlueCarrier.instT2Space : T2Space (VGlueCarrier W₁ W₂) :=
  GluedSpace.t2Space W₁.isClosedEmbedding_targetCollar_zero W₂.isClosedEmbedding_sourceCollar_zero

/-- The smooth atlas of the glued space: the charts of `W₁` and of `W₂` away from the common
face, and the charts of the bicollar made of the collar of the target of `W₁` and the collar of
the source of `W₂`. -/
instance VGlueCarrier.instChartedSpace :
    ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1)))
      (VGlueCarrier W₁ W₂) :=
  Manifold.gluedChartedSpace W₁.isLocalDiffeomorph_targetCollar W₁.injective_targetCollar
    W₂.isLocalDiffeomorph_sourceCollar W₂.injective_sourceCollar (fun _ => rfl) (fun _ => rfl)

instance VGlueCarrier.instIsManifold :
    IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (VGlueCarrier W₁ W₂) :=
  Manifold.isManifold_gluedChartedSpace W₁.isLocalDiffeomorph_targetCollar
    W₁.injective_targetCollar W₂.isLocalDiffeomorph_sourceCollar W₂.injective_sourceCollar
    (fun _ => rfl) (fun _ => rfl)

/-- The map from the first bordism into the glued space is continuous. -/
theorem continuous_vglueInl : Continuous (vglueInl W₁ W₂) :=
  GluedSpace.continuous_inl

/-- The map from the second bordism into the glued space is continuous. -/
theorem continuous_vglueInr : Continuous (vglueInr W₁ W₂) :=
  GluedSpace.continuous_inr

/-- The map from the first bordism into the glued space is injective. -/
theorem injective_vglueInl : Injective (vglueInl W₁ W₂) :=
  GluedSpace.inl_injective W₁.isClosedEmbedding_targetCollar_zero.injective
    W₂.isClosedEmbedding_sourceCollar_zero.injective

/-- The map from the second bordism into the glued space is injective. -/
theorem injective_vglueInr : Injective (vglueInr W₁ W₂) :=
  GluedSpace.inr_injective W₁.isClosedEmbedding_targetCollar_zero.injective
    W₂.isClosedEmbedding_sourceCollar_zero.injective

/-- Every point of the glued space comes from one of the two bordisms. -/
theorem range_vglueInl_union_range_vglueInr :
    range (vglueInl W₁ W₂) ∪ range (vglueInr W₁ W₂) = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact Or.inl ⟨w, rfl⟩
  · exact Or.inr ⟨w, rfl⟩

/-- Two points of the two bordisms have the same image in the glued space exactly when they are
the same point of the common face. -/
theorem vglueInl_eq_vglueInr_iff (w₁ : W₁.carrier) (w₂ : W₂.carrier) :
    vglueInl W₁ W₂ w₁ = vglueInr W₁ W₂ w₂ ↔ ∃ q : T.carrier,
      w₁ = W₁.targetCollar (Manifold.halfLineMk 0, q) ∧
        w₂ = W₂.sourceCollar (Manifold.halfLineMk 0, q) :=
  GluedSpace.inl_eq_inr_iff W₁.isClosedEmbedding_targetCollar_zero.injective
    W₂.isClosedEmbedding_sourceCollar_zero.injective

/-- Away from the common face, the map from the first bordism into the glued space is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_vglueInl (w : W₁.carrier)
    (hw : w ∉ W₁.targetCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (vglueInl W₁ W₂) w :=
  Manifold.isLocalDiffeomorphAt_glue_inl W₁.isLocalDiffeomorph_targetCollar
    W₁.injective_targetCollar W₂.isLocalDiffeomorph_sourceCollar W₂.injective_sourceCollar
    (fun _ => rfl) (fun _ => rfl) (image_coord_zero W₁.targetCollar ▸ hw)

/-- Away from the common face, the map from the second bordism into the glued space is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_vglueInr (w : W₂.carrier)
    (hw : w ∉ W₂.sourceCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (vglueInr W₁ W₂) w :=
  Manifold.isLocalDiffeomorphAt_glue_inr W₁.isLocalDiffeomorph_targetCollar
    W₁.injective_targetCollar W₂.isLocalDiffeomorph_sourceCollar W₂.injective_sourceCollar
    (fun _ => rfl) (fun _ => rfl) (image_coord_zero W₂.sourceCollar ▸ hw)

/-- The bicollar of the common face in the glued space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_verticalBicollar_vglue (p : ℝ × T.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (verticalBicollar W₁ W₂ (vglueInl W₁ W₂) (vglueInr W₁ W₂)) p :=
  Manifold.isLocalDiffeomorphAt_glueBicollar W₁.isLocalDiffeomorph_targetCollar
    W₁.injective_targetCollar W₂.isLocalDiffeomorph_sourceCollar W₂.injective_sourceCollar
    (fun _ => rfl) (fun _ => rfl) p

/-- The collar of the source of `W₁`, followed by the map into the glued space, is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_vglueInl_sourceCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      fun p => vglueInl W₁ W₂ (W₁.sourceCollar p) :=
  fun p => IsLocalDiffeomorphAt.comp _ _ (W₁.isLocalDiffeomorph_sourceCollar p)
    (isLocalDiffeomorphAt_vglueInl W₁ W₂ _ (by
      rintro ⟨q, -, hq⟩
      exact W₁.sourceCollar_ne_targetCollar p q hq.symm))

/-- The collar of the target of `W₂`, followed by the map into the glued space, is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_vglueInr_targetCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      fun p => vglueInr W₁ W₂ (W₂.targetCollar p) :=
  fun p => IsLocalDiffeomorphAt.comp _ _ (W₂.isLocalDiffeomorph_targetCollar p)
    (isLocalDiffeomorphAt_vglueInr W₁ W₂ _ (by
      rintro ⟨q, -, hq⟩
      exact W₂.sourceCollar_ne_targetCollar q p hq))

/-- The collar of the source of `W₁` and the collar of the target of `W₂` have disjoint images
in the glued space. -/
theorem disjoint_range_vglue_sourceCollar_targetCollar :
    Disjoint (range fun p => vglueInl W₁ W₂ (W₁.sourceCollar p))
      (range fun p => vglueInr W₁ W₂ (W₂.targetCollar p)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
  obtain ⟨q, hq, -⟩ := (vglueInl_eq_vglueInr_iff W₁ W₂ _ _).1 hp'.symm
  exact W₁.sourceCollar_ne_targetCollar p _ hq

/-- Away from the common face, a point of `W₁` is a boundary point of the glued space exactly
when it is a boundary point of `W₁`. -/
theorem isBoundaryPoint_vglueInl_iff {w : W₁.carrier}
    (hw : w ∉ W₁.targetCollar '' {p | p.1.1 0 = 0}) :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsBoundaryPoint (vglueInl W₁ W₂ w) ↔
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsBoundaryPoint w :=
  ((isLocalDiffeomorphAt_vglueInl W₁ W₂ w hw).isBoundaryPoint_iff (by simp)).symm

/-- Away from the common face, a point of `W₂` is a boundary point of the glued space exactly
when it is a boundary point of `W₂`. -/
theorem isBoundaryPoint_vglueInr_iff {w : W₂.carrier}
    (hw : w ∉ W₂.sourceCollar '' {p | p.1.1 0 = 0}) :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsBoundaryPoint (vglueInr W₁ W₂ w) ↔
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsBoundaryPoint w :=
  ((isLocalDiffeomorphAt_vglueInr W₁ W₂ w hw).isBoundaryPoint_iff (by simp)).symm

/-- A point of the common face `T` is a boundary point of the glued space exactly when it is a
boundary point of `T`. -/
theorem isBoundaryPoint_vglue_seam_iff (q : T.carrier) :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsBoundaryPoint
        (vglueInl W₁ W₂ (W₁.targetCollar (Manifold.halfLineMk 0, q))) ↔
      (𝓡∂ (m + 1)).IsBoundaryPoint q := by
  have hb0 : vglueInl W₁ W₂ (W₁.targetCollar (Manifold.halfLineMk 0, q)) =
      verticalBicollar W₁ W₂ (vglueInl W₁ W₂) (vglueInr W₁ W₂) (0, q) := by
    simp [verticalBicollar]
  rw [hb0, ← (isLocalDiffeomorphAt_verticalBicollar_vglue W₁ W₂ (0, q)).isBoundaryPoint_iff
    (by simp)]
  have h : ((0 : ℝ), q) ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))).boundary (ℝ × T.carrier) ↔
      q ∈ (𝓡∂ (m + 1)).boundary T.carrier := by
    rw [ModelWithCorners.boundary_of_boundaryless_left]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  exact h

/-- The boundary points of the glued space: the boundary points of `W₁` and of `W₂` away from
the common face `T`, and the boundary points of `T`. -/
theorem mem_boundary_vglue_iff (x : VGlueCarrier W₁ W₂) :
    x ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (VGlueCarrier W₁ W₂) ↔
      (∃ w, w ∉ W₁.targetCollar '' {p | p.1.1 0 = 0} ∧
        w ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W₁.carrier ∧ vglueInl W₁ W₂ w = x) ∨
      (∃ w, w ∉ W₂.sourceCollar '' {p | p.1.1 0 = 0} ∧
        w ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W₂.carrier ∧ vglueInr W₁ W₂ w = x) ∨
      ∃ q, q ∈ (𝓡∂ (m + 1)).boundary T.carrier ∧
        vglueInl W₁ W₂ (W₁.targetCollar (Manifold.halfLineMk 0, q)) = x := by
  have hzero : (Manifold.halfLineMk 0).1 0 = 0 := (halfLine_coord_eq_zero_iff _).2 rfl
  constructor
  · intro hx
    have hc : x ∈ range (vglueInl W₁ W₂) ∪ range (vglueInr W₁ W₂) :=
      range_vglueInl_union_range_vglueInr W₁ W₂ ▸ mem_univ x
    rcases hc with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ W₁.targetCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨⟨t, q⟩, hq, rfl⟩ := hw
        obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 hq
        exact Or.inr (Or.inr ⟨q, (isBoundaryPoint_vglue_seam_iff W₁ W₂ q).1 hx, rfl⟩)
      · exact Or.inl ⟨w, hw, (isBoundaryPoint_vglueInl_iff W₁ W₂ hw).1 hx, rfl⟩
    · by_cases hw : w ∈ W₂.sourceCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨⟨t, q⟩, hq, rfl⟩ := hw
        obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 hq
        have hs : vglueInr W₁ W₂ (W₂.sourceCollar (Manifold.halfLineMk 0, q)) =
            vglueInl W₁ W₂ (W₁.targetCollar (Manifold.halfLineMk 0, q)) :=
          ((vglueInl_eq_vglueInr_iff W₁ W₂ _ _).2 ⟨q, rfl, rfl⟩).symm
        rw [hs] at hx ⊢
        exact Or.inr (Or.inr ⟨q, (isBoundaryPoint_vglue_seam_iff W₁ W₂ q).1 hx, rfl⟩)
      · exact Or.inr (Or.inl ⟨w, hw, (isBoundaryPoint_vglueInr_iff W₁ W₂ hw).1 hx, rfl⟩)
  · rintro (⟨w, hw, hb, rfl⟩ | ⟨w, hw, hb, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (isBoundaryPoint_vglueInl_iff W₁ W₂ hw).2 hb
    · exact (isBoundaryPoint_vglueInr_iff W₁ W₂ hw).2 hb
    · exact (isBoundaryPoint_vglue_seam_iff W₁ W₂ q).2 hq

end TwoBordism

end BordismB

end

end Unoriented
