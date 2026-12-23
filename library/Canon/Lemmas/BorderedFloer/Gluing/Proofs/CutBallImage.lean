/-
Cut balls and lifts of seamed discs carried along embeddings.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SeamHalf

/-!
# Images of cut balls

A map injective and continuous on the body carries a cut ball to a cut ball of the image, and a
lift of a seamed disc to a lift of the image disc.

## Main results

* `BorderedFloer.Gluing.IsBallCut.map`: the cut ball.
* `BorderedFloer.Gluing.IsSeamLift.map`: the lift.
-/

noncomputable section

open Set Metric Function Topology

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {g : X → X'}

/-- The image of a cut ball. -/
theorem IsBallCut.map {ι : Type*} {U F : Set X} {c : ι → Set X} {G : E3 → X}
    {d : ι × Bool → E2 → E3} (h : IsBallCut U F c G d) (hc : ContinuousOn g U) (hi : InjOn g U) :
    IsBallCut (g '' U) (g '' F) (fun i => g '' c i) (g ∘ G) d := by
  have hm : MapsTo G (closedBall 0 1) U := h.image_eq ▸ mapsTo_image G _
  exact
    { subset := image_mono h.subset
      continuousOn_map := hc.comp h.continuousOn_map hm
      image_eq := by rw [image_comp, h.image_eq]
      continuousOn_disc := h.continuousOn_disc
      mapsTo_disc := h.mapsTo_disc
      disc_injective := h.disc_injective
      apply_disc := fun i z hz => congrArg g (h.apply_disc i z hz)
      eq_or_of_apply_eq := fun hx hy e => h.eq_or_of_apply_eq hx hy (hi (hm hx) (hm hy) e)
      mem_iff := fun hx => by
        rw [comp_apply, hi.mem_image_iff h.subset (hm hx), h.mem_iff hx]
      rim_eq := fun p => by rw [image_comp, h.rim_eq] }

variable {J K : Type*} {U F : Set X} {c : K ⊕ J → Set X} {G : E3 → X}
  {d : (K ⊕ J) × Bool → E2 → E3} {κ : E2 → X} {e : J × Bool → ℝ → E2} {l : E2 → E3}

omit [TopologicalSpace X'] in
/-- The image of a lift. -/
theorem IsSeamLift.map (hl : IsSeamLift F c G κ e l) (h : IsBallCut U F c G d) (hi : InjOn g U) :
    IsSeamLift (g '' F) (fun i => g '' c i) (g ∘ G) (g ∘ κ) e l where
  continuousOn_lift := hl.continuousOn_lift
  injOn_lift := hl.injOn_lift
  mapsTo_lift := hl.mapsTo_lift
  apply_lift x hx := congrArg g (hl.apply_lift x hx)
  mapsTo_disc _ hx := mem_image_of_mem g (hl.mapsTo_disc hx)
  edge_mem p u hu := mem_image_of_mem g (hl.edge_mem p u hu)
  exists_edge x hx i hxi :=
    hl.exists_edge x hx i ((hi.mem_image_iff ((h.curve_subset i).trans h.subset)
      (h.subset (hl.mapsTo_disc hx))).1 hxi)

end BorderedFloer.Gluing
