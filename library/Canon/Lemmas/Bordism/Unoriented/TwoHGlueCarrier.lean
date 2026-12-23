/-
The manifold of a horizontal gluing of two bordisms between bordisms.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Lemmas.Topology.GluedSpace
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Bordism.Unoriented.TwoCollar
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The manifold of a horizontal gluing

For bordisms between bordisms `W : TwoBordism S T` and `W' : TwoBordism S' T'`, where `S`, `T`
go from `M` to `N` and `S'`, `T'` from `N` to `P`, the space
`Unoriented.BordismB.TwoBordism.HGlueCarrier W W'` is the union of `W` and `W'` in which the
side of `W` over `N` is identified with the side of `W'` over `N`, both being copies of the
cylinder over `N`.  It is a compact Hausdorff space, and the collars of the cylinder in `W` and
`W'` make it a smooth manifold with corners: `W` and `W'` minus the common side are open
submanifolds, and the two collars fit together to a smooth bicollar of the cylinder.

## Main definitions

* `Unoriented.BordismB.TwoBordism.HGlueCarrier W W'`: the glued space, with its smooth
  structure.
* `Unoriented.BordismB.TwoBordism.hglueInl W W'`, `hglueInr W W'`: the maps from `W` and `W'`.

## Main results

The clauses of `Unoriented.BordismB.TwoBordism.IsHGluing` which concern the manifold and the two
maps only: `continuous_hglueInl`, `injective_hglueInl`, `range_hglueInl_union_range_hglueInr`,
`hglueInl_eq_hglueInr_iff`, `isLocalDiffeomorphAt_hglueInl`,
`isLocalDiffeomorphAt_horizontalBicollar_hglue`, and their companions for the second piece.

The collar of the side of `W` over `M` and the collar of the side of `W'` over `P`, followed by
the two maps, are collars in the glued space with disjoint images
(`isLocalDiffeomorph_hglueInl_inCollar`, `isLocalDiffeomorph_hglueInr_outCollar`,
`disjoint_range_hglue_inCollar_outCollar`).  The boundary of the glued space consists of the
boundary points of `W` and `W'` away from the common side and of the boundary points of the
cylinder over `N` (`mem_boundary_hglue_iff`).
-/

namespace Unoriented

open scoped Manifold ContDiff
open Topology Set Function

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N P : ClosedManifold m} {S T : BordismB M N} {S' T' : BordismB N P}

/-- The space underlying a horizontal gluing of two bordisms between bordisms: the disjoint
union of `W` and `W'` in which each point `W.outCollar (0, c)` of the side of `W` over `N` is
identified with the point `W'.inCollar (0, c)` of the side of `W'` over `N`. -/
def HGlueCarrier (W : TwoBordism S T) (W' : TwoBordism S' T') : Type :=
  GluedSpace (fun c : (BordismB.cylinder N).carrier => W.outCollar (Manifold.halfLineMk 0, c))
    (fun c : (BordismB.cylinder N).carrier => W'.inCollar (Manifold.halfLineMk 0, c))

variable (W : TwoBordism S T) (W' : TwoBordism S' T')

/-- The map from the first bordism into the glued space. -/
def hglueInl (w : W.carrier) : HGlueCarrier W W' :=
  GluedSpace.inl _ _ w

/-- The map from the second bordism into the glued space. -/
def hglueInr (w : W'.carrier) : HGlueCarrier W W' :=
  GluedSpace.inr _ _ w

/-- The glued space carries the quotient topology of the disjoint union. -/
instance HGlueCarrier.instTopologicalSpace : TopologicalSpace (HGlueCarrier W W') :=
  inferInstanceAs (TopologicalSpace (GluedSpace _ _))

instance HGlueCarrier.instCompactSpace : CompactSpace (HGlueCarrier W W') :=
  inferInstanceAs (CompactSpace (GluedSpace _ _))

instance HGlueCarrier.instT2Space : T2Space (HGlueCarrier W W') :=
  GluedSpace.t2Space W.isClosedEmbedding_outCollar_zero W'.isClosedEmbedding_inCollar_zero

/-- The smooth atlas of the glued space: the charts of `W` and of `W'` away from the common
side, and the charts of the bicollar made of the collars of that side in `W` and in `W'`. -/
instance HGlueCarrier.instChartedSpace :
    ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1)))
      (HGlueCarrier W W') :=
  Manifold.gluedChartedSpace W.isLocalDiffeomorph_outCollar W.injective_outCollar
    W'.isLocalDiffeomorph_inCollar W'.injective_inCollar (fun _ => rfl) (fun _ => rfl)

instance HGlueCarrier.instIsManifold :
    IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (HGlueCarrier W W') :=
  Manifold.isManifold_gluedChartedSpace W.isLocalDiffeomorph_outCollar
    W.injective_outCollar W'.isLocalDiffeomorph_inCollar W'.injective_inCollar
    (fun _ => rfl) (fun _ => rfl)

/-- The map from the first bordism into the glued space is continuous. -/
theorem continuous_hglueInl : Continuous (hglueInl W W') :=
  GluedSpace.continuous_inl

/-- The map from the second bordism into the glued space is continuous. -/
theorem continuous_hglueInr : Continuous (hglueInr W W') :=
  GluedSpace.continuous_inr

/-- The map from the first bordism into the glued space is injective. -/
theorem injective_hglueInl : Injective (hglueInl W W') :=
  GluedSpace.inl_injective W.isClosedEmbedding_outCollar_zero.injective
    W'.isClosedEmbedding_inCollar_zero.injective

/-- The map from the second bordism into the glued space is injective. -/
theorem injective_hglueInr : Injective (hglueInr W W') :=
  GluedSpace.inr_injective W.isClosedEmbedding_outCollar_zero.injective
    W'.isClosedEmbedding_inCollar_zero.injective

/-- Every point of the glued space comes from one of the two bordisms. -/
theorem range_hglueInl_union_range_hglueInr :
    range (hglueInl W W') ∪ range (hglueInr W W') = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact Or.inl ⟨w, rfl⟩
  · exact Or.inr ⟨w, rfl⟩

/-- Two points of the two bordisms have the same image in the glued space exactly when they are
the same point of the common side. -/
theorem hglueInl_eq_hglueInr_iff (w : W.carrier) (w' : W'.carrier) :
    hglueInl W W' w = hglueInr W W' w' ↔ ∃ c : (BordismB.cylinder N).carrier,
      w = W.outCollar (Manifold.halfLineMk 0, c) ∧
        w' = W'.inCollar (Manifold.halfLineMk 0, c) :=
  GluedSpace.inl_eq_inr_iff W.isClosedEmbedding_outCollar_zero.injective
    W'.isClosedEmbedding_inCollar_zero.injective

/-- Away from the common side, the map from the first bordism into the glued space is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_hglueInl (w : W.carrier)
    (hw : w ∉ W.outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (hglueInl W W') w :=
  Manifold.isLocalDiffeomorphAt_glue_inl W.isLocalDiffeomorph_outCollar
    W.injective_outCollar W'.isLocalDiffeomorph_inCollar W'.injective_inCollar
    (fun _ => rfl) (fun _ => rfl) (image_coord_zero W.outCollar ▸ hw)

/-- Away from the common side, the map from the second bordism into the glued space is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_hglueInr (w : W'.carrier)
    (hw : w ∉ W'.inCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (hglueInr W W') w :=
  Manifold.isLocalDiffeomorphAt_glue_inr W.isLocalDiffeomorph_outCollar
    W.injective_outCollar W'.isLocalDiffeomorph_inCollar W'.injective_inCollar
    (fun _ => rfl) (fun _ => rfl) (image_coord_zero W'.inCollar ▸ hw)

/-- The bicollar of the common side in the glued space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_horizontalBicollar_hglue (p : ℝ × (BordismB.cylinder N).carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (horizontalBicollar W W' (hglueInl W W') (hglueInr W W')) p :=
  Manifold.isLocalDiffeomorphAt_glueBicollar W.isLocalDiffeomorph_outCollar
    W.injective_outCollar W'.isLocalDiffeomorph_inCollar W'.injective_inCollar
    (fun _ => rfl) (fun _ => rfl) p

/-- The collar of the side of `W` over `M`, followed by the map into the glued space, is a
local diffeomorphism. -/
theorem isLocalDiffeomorph_hglueInl_inCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      fun p => hglueInl W W' (W.inCollar p) :=
  fun p => IsLocalDiffeomorphAt.comp _ _ (W.isLocalDiffeomorph_inCollar p)
    (isLocalDiffeomorphAt_hglueInl W W' _ (by
      rintro ⟨q, -, hq⟩
      exact W.inCollar_ne_outCollar p q hq.symm))

/-- The collar of the side of `W'` over `P`, followed by the map into the glued space, is a
local diffeomorphism. -/
theorem isLocalDiffeomorph_hglueInr_outCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      fun p => hglueInr W W' (W'.outCollar p) :=
  fun p => IsLocalDiffeomorphAt.comp _ _ (W'.isLocalDiffeomorph_outCollar p)
    (isLocalDiffeomorphAt_hglueInr W W' _ (by
      rintro ⟨q, -, hq⟩
      exact W'.inCollar_ne_outCollar q p hq))

/-- The collar of the side of `W` over `M` and the collar of the side of `W'` over `P` have
disjoint images in the glued space. -/
theorem disjoint_range_hglue_inCollar_outCollar :
    Disjoint (range fun p => hglueInl W W' (W.inCollar p))
      (range fun p => hglueInr W W' (W'.outCollar p)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
  obtain ⟨q, hq, -⟩ := (hglueInl_eq_hglueInr_iff W W' _ _).1 hp'.symm
  exact W.inCollar_ne_outCollar p _ hq

/-- Away from the common side, a point of `W` is a boundary point of the glued space exactly
when it is a boundary point of `W`. -/
theorem isBoundaryPoint_hglueInl_iff {w : W.carrier}
    (hw : w ∉ W.outCollar '' {p | p.1.1 0 = 0}) :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsBoundaryPoint (hglueInl W W' w) ↔
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsBoundaryPoint w :=
  ((isLocalDiffeomorphAt_hglueInl W W' w hw).isBoundaryPoint_iff (by simp)).symm

/-- Away from the common side, a point of `W'` is a boundary point of the glued space exactly
when it is a boundary point of `W'`. -/
theorem isBoundaryPoint_hglueInr_iff {w : W'.carrier}
    (hw : w ∉ W'.inCollar '' {p | p.1.1 0 = 0}) :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsBoundaryPoint (hglueInr W W' w) ↔
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsBoundaryPoint w :=
  ((isLocalDiffeomorphAt_hglueInr W W' w hw).isBoundaryPoint_iff (by simp)).symm

/-- A point of the common side, the cylinder over `N`, is a boundary point of the glued space
exactly when it is a boundary point of the cylinder. -/
theorem isBoundaryPoint_hglue_seam_iff (c : (BordismB.cylinder N).carrier) :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsBoundaryPoint
        (hglueInl W W' (W.outCollar (Manifold.halfLineMk 0, c))) ↔
      (𝓡∂ (m + 1)).IsBoundaryPoint c := by
  have hb0 : hglueInl W W' (W.outCollar (Manifold.halfLineMk 0, c)) =
      horizontalBicollar W W' (hglueInl W W') (hglueInr W W') (0, c) := by
    simp [horizontalBicollar]
  rw [hb0, ← (isLocalDiffeomorphAt_horizontalBicollar_hglue W W' (0, c)).isBoundaryPoint_iff
    (by simp)]
  have h : ((0 : ℝ), c) ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))).boundary
      (ℝ × (BordismB.cylinder N).carrier) ↔
      c ∈ (𝓡∂ (m + 1)).boundary (BordismB.cylinder N).carrier := by
    rw [ModelWithCorners.boundary_of_boundaryless_left]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  exact h

/-- The boundary points of the glued space: the boundary points of `W` and of `W'` away from
the common side, and the boundary points of the cylinder over `N`. -/
theorem mem_boundary_hglue_iff (x : HGlueCarrier W W') :
    x ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (HGlueCarrier W W') ↔
      (∃ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} ∧
        w ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier ∧ hglueInl W W' w = x) ∨
      (∃ w, w ∉ W'.inCollar '' {p | p.1.1 0 = 0} ∧
        w ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W'.carrier ∧ hglueInr W W' w = x) ∨
      ∃ c, c ∈ (𝓡∂ (m + 1)).boundary (BordismB.cylinder N).carrier ∧
        hglueInl W W' (W.outCollar (Manifold.halfLineMk 0, c)) = x := by
  constructor
  · intro hx
    have hc : x ∈ range (hglueInl W W') ∪ range (hglueInr W W') :=
      range_hglueInl_union_range_hglueInr W W' ▸ mem_univ x
    rcases hc with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨⟨t, c⟩, hc, rfl⟩ := hw
        obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 hc
        exact Or.inr (Or.inr ⟨c, (isBoundaryPoint_hglue_seam_iff W W' c).1 hx, rfl⟩)
      · exact Or.inl ⟨w, hw, (isBoundaryPoint_hglueInl_iff W W' hw).1 hx, rfl⟩
    · by_cases hw : w ∈ W'.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨⟨t, c⟩, hc, rfl⟩ := hw
        obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 hc
        have hs : hglueInr W W' (W'.inCollar (Manifold.halfLineMk 0, c)) =
            hglueInl W W' (W.outCollar (Manifold.halfLineMk 0, c)) :=
          ((hglueInl_eq_hglueInr_iff W W' _ _).2 ⟨c, rfl, rfl⟩).symm
        rw [hs] at hx ⊢
        exact Or.inr (Or.inr ⟨c, (isBoundaryPoint_hglue_seam_iff W W' c).1 hx, rfl⟩)
      · exact Or.inr (Or.inl ⟨w, hw, (isBoundaryPoint_hglueInr_iff W W' hw).1 hx, rfl⟩)
  · rintro (⟨w, hw, hb, rfl⟩ | ⟨w, hw, hb, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact (isBoundaryPoint_hglueInl_iff W W' hw).2 hb
    · exact (isBoundaryPoint_hglueInr_iff W W' hw).2 hb
    · exact (isBoundaryPoint_hglue_seam_iff W W' c).2 hc

end TwoBordism

end BordismB

end

end Unoriented
