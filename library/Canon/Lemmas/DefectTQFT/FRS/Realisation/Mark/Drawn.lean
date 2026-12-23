/-
Drawn networks as parts in the annuli around zones.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Linking
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Point
import Canon.Lemmas.DefectTQFT.FRS.Realisation.FixedDisc
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Part
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.ZoneAgree

/-!
# Drawn networks in annuli

In a disc around a zone which the embedding fixes, which contains or misses each small disc and
in which the net is connected, a drawn network is planar and connected in the annulus outside the
zone and enters it in one point.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.isAnnulusPart`: the part in the annulus.
* `DefectTQFT.FRS.IsDrawnAlong.isAnnulusPart_of_connected`: the same for a connected network.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}
  {b : X.Bulk} {W : Net.Disc X.carrier}

/-- A concentric disc shrunk to the radius of a zone is the zone. -/
theorem Model.shrink_eq_zone (P : Model D) {h0 : 0 < (P.zone b).radius}
    {hle : (P.zone b).radius ≤ W.radius} (hch : W.chart = (P.zone b).chart)
    (hce : W.centre = (P.zone b).centre) : W.shrink (P.zone b).radius h0 hle = P.zone b := by
  revert h0 hle
  generalize P.zone b = Z at hch hce ⊢
  intro h0 hle
  cases W; cases Z
  simp only at hch hce
  subst hch hce
  rfl

/-- A disc with the centre and chart of a zone is centred at the insertion. -/
theorem Model.centrePt_eq_bulkPt (P : Model D) (hch : W.chart = (P.zone b).chart)
    (hce : W.centre = (P.zone b).centre) : W.centrePt = X.bulkPt b := by
  rw [← P.zone_centre b, Net.Disc.centrePt, Net.Disc.centrePt, Net.Disc.coord, Net.Disc.coord,
    hch, hce]

omit [RightRigidCategory C] in
/-- A disc around a zone, off the boundary line, lies inside the surface. -/
theorem Model.subset_interior_of_lt_centre (hoff : W.radius < W.centre 0) :
    W.carrier ⊆ (𝓡∂ 2).interior X.carrier := fun x hx => by
  rw [← ModelWithCorners.compl_boundary]
  exact W.not_isBoundaryPoint hoff hx

/-- A point at which the embedding rests near the disc is fixed. -/
theorem Model.push_eq_of_eventually (P : Model D)
    (hrest : ∀ x ∈ W.carrier, ∀ᶠ y in 𝓝 x, P.push y = y) {x : X.carrier} (hx : x ∈ W.carrier) :
    P.push x = x :=
  (hrest x hx).self_of_nhds

namespace IsDrawnAlong

variable (hK : IsDrawnAlong P G V E disc K) (hoff : W.radius < W.centre 0)
  (hfix : ∀ x ∈ W.carrier, P.push x = x)
  (hzone : ∀ b', b' ≠ b → Disjoint (P.zone b').carrier W.carrier)
  (hsep : ∀ q ∈ V ∪ E, (disc q).openPart ⊆ W.openPart ∨ Disjoint (disc q).openPart W.carrier)
include hK hoff hfix hzone hsep

/-- A coupon with a point in the annulus lies inside it, beyond the collar. -/
theorem plaque_subset_annulus {c : Fin K.graph.coupons} {p : ℝ × ℝ}
    (hp : p ∈ RibbonGraphB.unitSquare) (h : K.plaque c p ∈ W.carrier \ (P.zone b).openPart) :
    K.plaque c '' RibbonGraphB.unitSquare ⊆ W.openPart \ (P.zone b).carrier ∧ K.IsFanOrEdge c := by
  have hint := Model.subset_interior_of_lt_centre (X := X) hoff
  have hdeep : ∀ x ∈ W.carrier, 1 < P.depth x := fun x hx => by
    have := P.one_lt_depth_push (hint hx)
    rwa [hfix _ hx] at this
  have hz : K.plaque c p ∉ P.zones := fun hm => by
    obtain ⟨b', hb'⟩ := mem_iUnion.1 hm
    rcases eq_or_ne b' b with rfl | hne
    exacts [h.2 hb', disjoint_left.1 (hzone b' hne) ((P.zone b').openPart_subset_carrier hb') h.1]
  obtain ⟨q, hq, hsub⟩ := hK.coupon_in_disc c fun hs => hz (hs (mem_image_of_mem _ hp))
  have hqW : (disc q).openPart ⊆ W.openPart := by
    refine (hsep q hq).resolve_right fun hd => ?_
    rcases hsub (mem_image_of_mem _ hp) with ⟨y, hy, e⟩ | ⟨-, h1, -⟩
    · obtain rfl := P.injective_push (e.trans (hfix _ h.1).symm)
      exact disjoint_left.1 hd hy h.1
    · exact absurd (hdeep _ h.1) h1.le.not_gt
  have hall : K.plaque c '' RibbonGraphB.unitSquare ⊆ W.openPart := by
    intro x hx
    rcases hsub hx with ⟨y, hy, rfl⟩ | ⟨-, h1, h2⟩
    · rw [hfix _ (W.openPart_subset_carrier (hqW hy))]
      exact hqW hy
    · have := hint (W.openPart_subset_carrier (hqW h2))
      rw [← ModelWithCorners.compl_boundary] at this
      exact absurd (P.proj_mem_boundary h1.le) this
  refine ⟨fun x hx => ⟨hall hx, fun hxZ => ?_⟩, ?_⟩
  · obtain ⟨p', hp', rfl⟩ := hx
    exact h.2 (hK.plaque_subset_openPart hp' hxZ (mem_image_of_mem _ hp))
  · rcases hK.planar.coupon c p hp
      (P.mem_reach_compl_zones (by linarith [hdeep _ h.1]) hz) with hc | ⟨-, x₀, hx₀, hcr, -⟩
    · exact hc.1
    · have h0 : (x₀, (0 : ℝ)) ∈ RibbonGraphB.unitSquare :=
        ⟨Ioo_subset_Icc_self hx₀, left_mem_Icc.2 zero_le_one⟩
      exact absurd (hdeep _ (W.openPart_subset_carrier (hall (mem_image_of_mem _ h0))))
        (((hcr _ h0).1).2 rfl).le.not_gt

/-- A drawn network is a part in the annulus around a zone in a disc which the embedding fixes, if
it is connected there. -/
theorem isAnnulusPart_of_connected (hch : W.chart = (P.zone b).chart)
    (hce : W.centre = (P.zone b).centre) (hlt : (P.zone b).radius < W.radius)
    (hcut : Net.CutsCleanly ∅ G W)
    (hconn : _root_.IsPreconnected
      ((P.push ⁻¹' K.trace ∩ W.carrier) \ (P.zone b).openPart)) :
    IsAnnulusPart K W (P.zone b).radius (P.zone b).radius_pos hlt.le := by
  have hint := Model.subset_interior_of_lt_centre (X := X) hoff
  have hreach : ∀ x ∈ W.carrier \ (P.zone b).openPart,
      1 < P.depth x ∧ x ∈ P.reach P.zonesᶜ := fun x hx => by
    have hd := P.one_lt_depth_push (hint hx.1)
    rw [hfix x hx.1] at hd
    refine ⟨hd, P.mem_reach_compl_zones (by linarith) fun hm => ?_⟩
    obtain ⟨b', hb'⟩ := mem_iUnion.1 hm
    rcases eq_or_ne b' b with rfl | hne
    exacts [hx.2 hb', disjoint_left.1 (hzone b' hne) ((P.zone b').openPart_subset_carrier hb') hx.1]
  have hcoupon := fun (c : Fin K.graph.coupons) (p : ℝ × ℝ) =>
    hK.plaque_subset_annulus hoff hfix hzone hsep (c := c) (p := p)
  have hsh := P.shrink_eq_zone (h0 := (P.zone b).radius_pos) (hle := hlt.le) hch hce
  refine ⟨fun e he => ?_, ⟨fun c p hp hm => ?_, fun c p hp hm => ?_, ?_, ?_, ?_⟩,
    fun c => ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [hsh] at *
  · have hfree : ¬ K.graph.IsFree e := fun hf => by
      rcases hK.free_end e hf with h | h
      · have h : P.depth _ < 1 / 2 := h
        linarith [(hreach _ he).1]
      · obtain ⟨b', hb'⟩ := mem_iUnion.1 h
        rcases eq_or_ne b' b with rfl | hne
        exacts [he.2 hb',
          disjoint_left.1 (hzone b' hne) ((P.zone b').openPart_subset_carrier hb') he.1]
    simp only [RibbonGraphB.IsFree, K.annular_eq, true_and, not_forall, not_not] at hfree
    exact hfree
  · exact (hcoupon c p hp hm).1.trans (sdiff_le_sdiff W.openPart_subset_carrier
      (P.zone b).openPart_subset_carrier)
  · exact (hcoupon c p hp hm).2
  · exact fun r s hs hm => hK.planar.slice r s hs (hreach _ hm).2
  · exact fun r s hs hm => hK.planar.framing r s hs (hreach _ hm).2
  · exact fun r s hs hm => hK.planar.inner r s hs (hreach _ hm).2 (hreach _ hm).1
  · by_cases h : Disjoint (K.plaque c '' RibbonGraphB.unitSquare)
        (W.carrier \ (P.zone b).openPart)
    · exact Or.inr h
    · obtain ⟨_, ⟨p, hp, rfl⟩, hm⟩ := not_disjoint_iff.1 h
      exact Or.inl (hcoupon c p hp hm).1
  · refine P.cutsCleanly_of_fixed hint hfix hcut fun x hx => hK.eventually_trace_iff fun q hq hm =>
      (hsep q hq).elim (fun h => (mem_ball.1 (h hm).2).ne (mem_sphere.1 hx.2))
        fun h => disjoint_left.1 h hm (W.rim_subset_carrier hx)
  · exact (hK.zone_exit b).2
  · exact (hK.zone_exit b).1
  · have he : K.trace ∩ (W.carrier \ (P.zone b).openPart) =
        (P.push ⁻¹' K.trace ∩ W.carrier) \ (P.zone b).openPart := by
      ext x
      refine ⟨fun h => ⟨⟨?_, h.2.1⟩, h.2.2⟩, fun h => ⟨?_, h.1.2, h.2⟩⟩
      · rw [mem_preimage, hfix x h.2.1]; exact h.1
      · have := h.1.1
        rwa [mem_preimage, hfix x h.1.2] at this
    rw [he]
    exact hconn

end IsDrawnAlong

/-- **A drawn network in the annulus around a zone.** -/
theorem IsDrawnAlong.isAnnulusPart (hK : IsDrawnAlong P G V E disc K)
    (hoff : W.radius < W.centre 0) (hfix : ∀ x ∈ W.carrier, P.push x = x)
    (hzone : ∀ b', b' ≠ b → Disjoint (P.zone b').carrier W.carrier)
    (hsep : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    (hch : W.chart = (P.zone b).chart) (hce : W.centre = (P.zone b).centre)
    (hlt : (P.zone b).radius < W.radius) (honly : ∀ b', X.bulkPt b' ∈ W.carrier → b' = b)
    (hcut : Net.CutsCleanly ∅ G W) (hconn : _root_.IsPreconnected (G ∩ W.carrier)) :
    IsAnnulusPart K W (P.zone b).radius (P.zone b).radius_pos hlt.le :=
  hK.isAnnulusPart_of_connected hoff hfix hzone
    (fun q hq => (hsep q hq).imp (fun h => (disc q).openPart_subset_carrier.trans h)
      fun h => h.mono_left (disc q).openPart_subset_carrier)
    hch hce hlt hcut (hK.isPreconnected_outside_zone W b honly hsep hconn)

end DefectTQFT.FRS

end
