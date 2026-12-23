import Canon.Lemmas.CGP.SurgeryChart
import Canon.Lemmas.DGGPR.CouponLegs

/-!
# The coupons of a surgery presentation

The coupons of a surgery presentation of a ribbon graph in a closed bordism are those of the graph,
with the ribbons attached to them.

## Main results

* `DGGPR.CobordismGraph.exists_coupon_of_isSurgeryPresentation`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Metric

noncomputable section

universe v u

namespace DGGPR.CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {G : CobordismGraph (S := S) (S' := S') W} {T : InManifold C W.orientation} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → W.carrier}
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}

/-- The legs of a coupon in a surgery presentation. -/
theorem map_legs_eq_of_isSurgeryPresentation (hT : T.figure = G.figure)
    (h : CGP.IsSurgeryPresentation Tb φ Λ κ T) {hG : G.nhd.Nonempty}
    {c : Fin Λ.graph.coupons} {c' : Fin G.diagram.graph.coupons}
    (hsame : IsSameCoupon (G.chart hG ∘ unitSquare.domRestrict (G.diagram.plaque c'))
      ((φ ∘ CGP.sphereChart) ∘ unitSquare.domRestrict (Λ.plaque c))) (top : Bool) :
    (Λ.graph.legs c top).map (fun b => (Λ.colouring.ribbon b.1, Λ.graph.upward b !top)) =
      (G.diagram.graph.legs c' top).map fun b =>
        (G.diagram.colouring.ribbon b.1, G.diagram.graph.upward b !top) := by
  obtain ⟨hφ, -, hκ, hfig⟩ := h
  let N : Set (ℝ × ℝ × ℝ) := {p | ∀ i s, p ≠ Λ.strand (κ i) s}
  have hL : ∀ p ∈ N, CGP.sphereChart p ∈ L.complement := fun p hp =>
    CGP.sphereChart_mem_complement_of_forall_ne (fun i => (hκ i).2.2) hp
  have hN : ∀ q ∈ unitSquare, Λ.plaque c q ∈ N := fun q hq i s e => by
    have hs := (Λ.annular_periodic (κ i) (hκ i).1).1.sub_int_mul_eq (x := s) ⌊s⌋
    rw [mul_one] at hs
    obtain ⟨e', top', hb, -⟩ := Λ.strand_plaque (κ i) c (s - ⌊s⌋) q
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ hq (hs.trans e.symm)
    exact Bool.false_ne_true ((Λ.annular_eq_false_of_mem_legs hb).symm.trans (hκ i).1)
  refine G.map_legs_eq_of_isSameCoupon hN
    (hφ.injOn.comp CGP.sphereChart_injective.injOn hL)
    (fun q hq => (CGP.contMDiffAt_comp_sphereChart hφ (hL _ (hN q hq))).1.mdifferentiableAt
      (by simp)) (fun q hq y _ => ?_) hsame top
  rw [← hT, hfig]
  exact ⟨fun ⟨z, ⟨hz, hzN⟩, e⟩ => ⟨z, hz, hzN, e⟩, fun ⟨z, hz, hzN, e⟩ => ⟨z, ⟨hz, hzN⟩, e⟩⟩

/-- **The coupons of a surgery presentation** are those of the graph, with their legs. -/
theorem exists_coupon_of_isSurgeryPresentation (hT : T.figure = G.figure)
    (h : CGP.IsSurgeryPresentation Tb φ Λ κ T) (c : Fin Λ.graph.coupons) :
    ∃ c' : Fin G.diagram.graph.coupons,
      Arrow.mk (Λ.colouring.coupon c) = Arrow.mk (G.diagram.colouring.coupon c') ∧
      ∀ top, (Λ.graph.legs c top).map (fun b => (Λ.colouring.ribbon b.1, Λ.graph.upward b !top)) =
        (G.diagram.graph.legs c' top).map fun b =>
          (G.diagram.colouring.ribbon b.1, G.diagram.graph.upward b !top) := by
  have hw : ((φ ∘ CGP.sphereChart) ∘ unitSquare.domRestrict (Λ.plaque c),
      Arrow.mk (Λ.colouring.coupon c)) ∈ G.figure.2 := by
    rw [← hT, h.2.2.2]
    exact ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩
  obtain ⟨hG, _, ⟨c', rfl⟩, harr, hsame⟩ := (G.mem_figure_snd_iff _).1 hw
  exact ⟨c', harr, map_legs_eq_of_isSurgeryPresentation hT h hsame⟩

end DGGPR.CobordismGraph
end
