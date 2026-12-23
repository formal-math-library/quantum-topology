import Canon.Bridge.Proofs.CGP.State.Recolour.Cobordism
import Canon.Bridge.Proofs.CGP.State.Recolour.StraightRow
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Variation

/-!
# Pictures of recoloured graphs

The picture of a recoloured graph is the recoloured picture. So a recoloured graph shows the
recoloured diagram in a cube where the graph shows a diagram, and recoloured variations of a
cobordism are variations of the recoloured one.

## Main results

* `Canon.Skein.RibbonPicture.ofGraph_recolour`
* `Canon.Skein.ShowsInCube.recolour`
* `Canon.DecoratedCobordism.IsVariation.recolour`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace Skein

open RibbonTangle (IsEnd)

universe u u' v v' w

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} (f : κ → κ')
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f id)) (t.map (Prod.map f id)))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

namespace RibbonPicture

/-- The picture of a graph with new colours and coupons is the picture with them. -/
theorem ofGraph_recolour [IsManifold I ∞ M] (T : EmbeddedRibbonGraph κ Coupon I M) :
    ofGraph (T.recolour f fun c => g (T.label c).box) = (ofGraph T).mapColours f g := by
  refine Prod.ext (Set.ext fun d => ?_) ?_
  · constructor
    · rintro ⟨e, t, ht, r, hr, rfl⟩
      refine ⟨_, ⟨e, t, ht, r, hr, rfl⟩, ?_⟩
      rcases e with e | e <;> rfl
    · rintro ⟨_, ⟨e, t, ht, r, hr, rfl⟩, rfl⟩
      refine ⟨e, t, ht, r, hr, ?_⟩
      rcases e with e | e <;> rfl
  · show range _ = _ '' range _
    exact range_comp (fun c : (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel κ Coupon =>
      (c.1, c.2.mapColours f g)) fun c => (fun p : Icc (0 : ℝ × ℝ) 1 => T.coupon c p, T.label c)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- New colours commute with maps. -/
theorem map_mapColours (j : M → N) (P : RibbonPicture κ Coupon I M) :
    ((P.mapColours f g).map j : RibbonPicture κ' Coupon' J N) =
      (P.map j : RibbonPicture κ Coupon J N).mapColours f g :=
  by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' _) = _ '' (_ '' _)
    rw [image_image, image_image]
    rfl
  · show _ '' (_ '' _) = _ '' (_ '' _)
    rw [image_image, image_image]

end RibbonPicture

variable {f g}

section Cube

variable [IsManifold I ∞ M]

/-- A graph with new colours shows the diagram with new colours where the graph shows the
diagram. -/
theorem ShowsInCube.recolour {φ : EuclideanSpace ℝ (Fin 3) → M}
    {T : EmbeddedRibbonGraph κ Coupon I M} {s t : List (TangleEnd κ)}
    {d : SlicedTangle κ Coupon s t} {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    {P : SpacePicture κ Coupon} (h : ShowsInCube φ T d δ x x' P) :
    ShowsInCube φ (T.recolour f fun c => g (T.label c).box) (d.mapColours f g) δ
      (x ∘ Fin.cast (List.length_map _)) (x' ∘ Fin.cast (List.length_map _))
      (P.mapColours f g) where
  restrict_eq := by
    rw [RibbonPicture.ofGraph_recolour, RibbonPicture.restrict_mapColours, h.restrict_eq,
      RibbonPicture.map_mapColours]
  isDrawing := by
    rw [RibbonPicture.restrict_mapColours]
    exact h.isDrawing.mapColours
  below := h.below.mapColours
  above := h.above.mapColours

end Cube

end Skein

namespace DecoratedCobordism

open Skein (RibbonPicture)
open UnrolledWeightModule (Recolouring)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M M' : DecoratedCobordism S T}
  {ψ : M'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M.Carrier} {K : Set M.Carrier}

/-- Recolouring keeps variations. -/
theorem IsVariation.recolour (h : M.IsVariation M' ψ K) (θ : Recolouring r) :
    (M.recolour θ).IsVariation (M'.recolour θ) ψ K where
  isOrientationPreserving := h.isOrientationPreserving
  weight := h.weight
  inCollar := h.inCollar
  outCollar := h.outCollar
  picture := by
    show ((RibbonPicture.ofGraph (M'.graph.recolourAlong θ)).map ψ :
      RibbonPicture _ _ (collarModel 2) M.Carrier).restrict Kᶜ =
        (RibbonPicture.ofGraph (M.graph.recolourAlong θ)).restrict Kᶜ
    simp only [EmbeddedRibbonGraph.recolourAlong, RibbonPicture.ofGraph_recolour,
      RibbonPicture.map_mapColours, RibbonPicture.restrict_mapColours]
    exact congrArg _ h.picture
  exists_class := h.exists_class

end DecoratedCobordism

end Canon

end
