/-
A network nice in a half disc, read in a folded half disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Fold
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Leg
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Plane

/-!
# Networks in folded half discs

In a folded half disc a network which is nice in the half disc has above the line its figure of the
half ball, and below it only points of the vertical through the centre and of the band; deep in
the collar there is the ribbon of the insertion at the centre.

## Main results

* `DefectTQFT.FRS.IsFold.below_mem_foldBand`, `DefectTQFT.FRS.IsFold.trace_of_straight`: the points
  of the network below the line.
* `DefectTQFT.FRS.IsFold.exists_preimage`: points of the collar near the centre.
-/

open CategoryTheory MonoidalCategory Set Filter Metric RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc upper)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {W : Disc X.carrier} {R R' rb τ θ ε d₀ : ℝ} {Ψ : Plane → X.carrier}
  {N : Network X}

/-- The coupons of a half disc part over the half disc are deeper than some depth beyond `1 / 2`. -/
theorem IsHalfBall.exists_coupon_depth (hB : IsHalfBall P W R N) :
    ∃ d ∈ Ioo (1 / 2 : ℝ) 1, ∀ c, N.plaque c '' unitSquare ⊆ P.reach W.openPart →
      ∀ q ∈ unitSquare, d < P.depth (N.plaque c q) := by
  set S : Set X.carrier :=
    ⋃ c ∈ {c | N.plaque c '' unitSquare ⊆ P.reach W.openPart}, N.plaque c '' unitSquare
  have hS : IsCompact S := (toFinite _).isCompact_biUnion fun c _ => N.isCompact_image_plaque c
  obtain ⟨d, hd, hle⟩ := hS.exists_forall_le' P.continuous_depth.continuousOn (a := (1 / 2 : ℝ))
    fun x hx => by
      obtain ⟨c, hc, q, hq, rfl⟩ := mem_iUnion₂.1 hx
      rcases hB.planar.coupon c q hq (P.reach_mono
        (W.openPart_subset_carrier.trans hB.carrier_subset) (hc (mem_image_of_mem _ hq))) with
        ⟨-, h⟩ | ⟨-, -, -, -, -, h⟩
      · linarith [h q hq]
      · exact h q hq
  obtain ⟨e, h1, h2⟩ := exists_between (show (1 / 2 : ℝ) < min d 1 from lt_min hd (by norm_num))
  exact ⟨e, ⟨h1, h2.trans_le (min_le_right _ _)⟩, fun c hc q hq => (h2.trans_le
    (min_le_left _ _)).trans_le (hle _ (mem_iUnion₂.2 ⟨c, hc, mem_image_of_mem _ hq⟩))⟩

/-- Where a coordinate point of the half ball is. -/
theorem IsHalfBall.coord_symm_spec (hB : IsHalfBall P W R N) {w : Plane}
    (hw : w ∈ closedBall W.centre R ∩ upper) :
    W.coord (W.coord.symm w) = w ∧ W.coord.symm w ∈ W.chart.source :=
  ⟨W.coord.right_inv (hB.target hw), W.coord_source ▸ W.coord.map_target (hB.target hw)⟩

/-- A point of the line near the centre. -/
theorem mem_closedBall_line {c w : Plane} (hc : c 0 = 0) (hw : w 0 = 0) :
    dist w c = |w 1 - c 1| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [hc, hw, Real.sqrt_sq_eq_abs]

namespace IsFold

variable (hΨ : IsFold P W R' rb τ θ ε Ψ) (hW : W.centre 0 = 0) (hB : IsHalfBall P W R N)
  (hR : R' + ε ≤ R) (hε : 0 ≤ ε)
include hΨ hW hB hR hε

omit hB in
/-- The chart lies in the reach of the half ball. -/
theorem mem_reach {z : Plane} (hz : z ∈ foldDomain W.centre R' τ) :
    Ψ z ∈ P.reach (halfBall W R) := by
  rcases lt_or_ge (z 0) 0 with h0 | h0
  · obtain ⟨hd, w, hw0, hwz, hp⟩ := hΨ.below z hz h0
    obtain ⟨h1, h2⟩ := abs_lt.1 (foldDomain_subset hW hz).2
    obtain ⟨h3, h4⟩ := abs_le.1 hwz
    refine Or.inr ⟨hd.1.le, hd.2, ?_⟩
    rw [hp]
    refine mem_image_of_mem _ ⟨mem_closedBall.2 ?_, hw0.ge⟩
    rw [mem_closedBall_line hW hw0]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [hΨ.above z hz h0]
    refine P.push_mem_reach_iff.2 (mem_image_of_mem _ ⟨mem_closedBall.2 ?_, h0⟩)
    linarith [mem_ball.1 hz.1]

omit hε in
/-- Below the line one is nearly over the same place. -/
theorem place_near {z w : Plane} (hz : z ∈ foldDomain W.centre R' τ) (h0 : z 0 < 0) (hw : w 0 = 0)
    (hwR : |w 1 - W.centre 1| ≤ R) (he : P.proj (Ψ z) = W.coord.symm w) : |w 1 - z 1| ≤ ε := by
  obtain ⟨-, w', hw0, hwz, hp⟩ := hΨ.below z hz h0
  obtain ⟨h1, h2⟩ := abs_lt.1 (foldDomain_subset hW hz).2
  obtain ⟨h3, h4⟩ := abs_le.1 hwz
  have hmem : ∀ {v : Plane}, v 0 = 0 → |v 1 - W.centre 1| ≤ R →
      v ∈ closedBall W.centre R ∩ upper := fun {v} hv hvR =>
    ⟨mem_closedBall.2 ((mem_closedBall_line hW hv).trans_le hvR), hv.ge⟩
  have e := congrArg W.coord (he.symm.trans hp)
  rw [(hB.coord_symm_spec (hmem hw hwR)).1,
    (hB.coord_symm_spec (hmem hw0 (abs_le.2 ⟨by linarith, by linarith⟩))).1] at e
  rwa [e]

/-- Straight below the line one is over the same place. -/
theorem place_straight {z : Plane} (hz : z ∈ foldDomain W.centre R' τ) (hs : z 0 ≤ -(θ * τ))
    (h0 : z 0 < 0) {w : Plane} (hw : w 0 = 0) (hwR : |w 1 - W.centre 1| ≤ R)
    (he : P.proj (Ψ z) = W.coord.symm w) : z 1 = w 1 := by
  have h1 := (foldDomain_subset hW hz).2
  have hv : ((!₂[0, z 1] : Plane) ∈ closedBall W.centre R ∩ upper) ∧
      w ∈ closedBall W.centre R ∩ upper := by
    refine ⟨⟨mem_closedBall.2 ?_, by simp [upper]⟩,
      mem_closedBall.2 ((mem_closedBall_line hW hw).trans_le hwR), hw.ge⟩
    rw [mem_closedBall_line hW (by simp)]
    obtain ⟨-, w', hw0, hwz, -⟩ := hΨ.below z hz h0
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [(abs_nonneg (w' 1 - z 1)).trans hwz]
  have e := congrArg W.coord (((hΨ.straight z hz hs).2).symm.trans he)
  rw [(hB.coord_symm_spec hv.1).1, (hB.coord_symm_spec hv.2).1] at e
  simpa using congrArg (fun p : Plane => p 1) e

variable (h : IsHalfDiscPart P N W) (hθ : 1 - θ / 2 < d₀) (hτ : 0 < τ)
  (hd₀ : ∀ c, N.plaque c '' unitSquare ⊆ P.reach W.openPart →
    ∀ q ∈ unitSquare, d₀ < P.depth (N.plaque c q)) (hrb : W.radius + ε ≤ rb)
include h hθ hτ hd₀ hrb

/-- **The network below the line** lies on the vertical through the centre or in the band, and
deep there only below an insertion. -/
theorem below_mem_foldBand {z : Plane} (hz : z ∈ foldDomain W.centre R' τ) (h0 : z 0 < 0)
    (hT : Ψ z ∈ N.trace) :
    z ∈ foldBand W.centre rb θ τ ∧
      (z 0 ≤ -(θ * τ) → z 1 = W.centre 1 ∧ ∃ b, X.bdryPt b = W.centrePt) := by
  obtain ⟨hd, w, hw0, hwz, hp⟩ := hΨ.below z hz h0
  obtain ⟨h1, h2⟩ := abs_lt.1 (foldDomain_subset hW hz).2
  obtain ⟨h3, h4⟩ := abs_le.1 hwz
  have hwR : |w 1 - W.centre 1| ≤ R := abs_le.2 ⟨by linarith, by linarith⟩
  have hm := hΨ.mem_reach hW hR hε hz
  rcases hT with hT | hT
  · obtain ⟨c, q, hq, he⟩ := mem_iUnion.1 hT
    have hc := (hB.coupon c).resolve_right fun hdis =>
      hdis.notMem_of_mem_left ⟨q, hq, he⟩ hm
    have hshallow : -(θ * τ) < z 0 := by
      by_contra hs
      have hs' := (hΨ.straight z hz (not_lt.1 hs)).1
      have hb : 1 - θ / 2 < 1 + z 0 / (2 * τ) := hs' ▸ hθ.trans (he ▸ hd₀ c hc q hq)
      have : z 0 / (2 * τ) ≤ -(θ * τ) / (2 * τ) :=
        div_le_div_of_nonneg_right (not_lt.1 hs) (by positivity)
      rw [show -(θ * τ) / (2 * τ) = -(θ / 2) by field_simp] at this
      linarith
    refine ⟨⟨h0, Or.inr ⟨hshallow.le, ?_⟩⟩, fun hs => absurd hs (not_le.2 hshallow)⟩
    have hmem := P.proj_mem_of_mem_reach (he ▸ hc (mem_image_of_mem _ hq)) hd.2.le
    rw [hp] at hmem
    have hball := mem_ball.1 hmem.2
    rw [(hB.coord_symm_spec ⟨mem_closedBall.2 ((mem_closedBall_line hW hw0).trans_le hwR),
      hw0.ge⟩).1, mem_closedBall_line hW hw0] at hball
    obtain ⟨h5, h6⟩ := abs_lt.1 hball
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨r, s, hs, he⟩ := mem_iUnion.1 hT
    replace he : (N.strand r s).1 = Ψ z := he
    obtain ⟨b, hb, hproj⟩ := hB.planar.outer r s hs (he ▸ hm) (he ▸ hd.2)
    have hpt := (h.leg_range hB hb hs (he ▸ hm)).1
    have hpc : P.proj (Ψ z) = W.coord.symm W.centre := by rw [← he, hproj, hpt]; rfl
    have hcR : |W.centre 1 - W.centre 1| ≤ R := by simpa using hB.pos.le
    have hnear := hΨ.place_near hW hB hR hz h0 hW hcR hpc
    refine ⟨⟨h0, ?_⟩, fun hs' => ⟨hΨ.place_straight hW hB hR hε hz hs' h0 hW hcR hpc, b, hpt⟩⟩
    rcases le_or_gt (z 0) (-(θ * τ)) with hs' | hs'
    · exact Or.inl (hΨ.place_straight hW hB hR hε hz hs' h0 hW hcR hpc)
    · refine Or.inr ⟨hs'.le, ?_⟩
      rw [abs_sub_comm] at hnear
      linarith [W.radius_pos]

omit hR hε hrb in
/-- **Deep below an insertion is its ribbon.** -/
theorem trace_of_straight {b : X.Bdry} (hb : X.bdryPt b = W.centrePt) {z : Plane}
    (hz : z ∈ foldDomain W.centre R' τ) (hs : z 0 ≤ -(θ * τ)) (h0 : z 0 < 0)
    (hzc : z 1 = W.centre 1) : Ψ z ∈ N.trace := by
  obtain ⟨hdep, hproj⟩ := hΨ.straight z hz hs
  obtain ⟨c, r, -, hr, hcW, -, ⟨q, hq, hqe⟩, hlow⟩ := h.exists_field_leg hB hb
  obtain ⟨hd, -⟩ := hΨ.below z hz h0
  have hle : P.depth (Ψ z) ≤ 1 - θ / 2 := by
    rw [hdep]
    have : z 0 / (2 * τ) ≤ -(θ * τ) / (2 * τ) := div_le_div_of_nonneg_right hs (by positivity)
    rw [show -(θ * τ) / (2 * τ) = -(θ / 2) by field_simp] at this
    linarith
  obtain ⟨s, hs', hse⟩ := intermediate_value_Icc zero_le_one (P.continuousOn_depth_strand N r)
    (show P.depth (Ψ z) ∈ Icc _ _ from
      ⟨hlow.le.trans hd.1.le, ((hle.trans_lt hθ).trans (hqe ▸ hd₀ c hcW q hq)).le⟩)
  refine Or.inr (mem_iUnion.2 ⟨r, s, hs', ?_⟩)
  refine P.isCollar.2.2.2.2.injOn (show _ ≤ (1 : ℝ) from hse.le.trans hd.2.le) hd.2.le
    (Prod.ext ?_ hse)
  show P.proj (N.strand r s).1 = P.proj (Ψ z)
  rw [((h.leg_line b r hr).2.2 s hs').2, hb, hproj]
  exact congrArg W.coord.symm (by ext i; fin_cases i <;> simp [hW, hzc])

omit h hd₀ in
/-- **Points of the collar near the centre.**  They have coordinates below the line, in the band
if they are shallow. -/
theorem exists_preimage {x : X.carrier} (hx : P.depth x ∈ Ioo (1 / 2 : ℝ) 1)
    {w : Plane} (hw : w 0 = 0) (hwr : |w 1 - W.centre 1| ≤ W.radius)
    (he : P.proj x = W.coord.symm w) :
    ∃ z ∈ foldDomain W.centre R' τ, Ψ z = x ∧ z 0 < 0 ∧ |z 1 - W.centre 1| ≤ rb ∧
      (d₀ ≤ P.depth x → -(θ * τ) < z 0) ∧
      (z 0 ≤ -(θ * τ) → z 1 = w 1 ∧ P.depth x = 1 + z 0 / (2 * τ)) := by
  have hwR : |w 1 - W.centre 1| ≤ R := hwr.trans hB.radius_lt.le
  obtain ⟨z, hz, rfl⟩ := hΨ.mem x hx w hw (hwr.trans (by linarith)) he
  have h0 : z 0 < 0 := by
    by_contra h0
    rw [hΨ.above z hz (not_lt.1 h0)] at hx
    exact absurd hx.2 (not_lt.2 (P.one_le_depth_push _))
  obtain ⟨h3, h4⟩ := abs_le.1 (hΨ.place_near hW hB hR hz h0 hw hwR he)
  obtain ⟨h5, h6⟩ := abs_le.1 hwr
  refine ⟨z, hz, rfl, h0, abs_le.2 ⟨by linarith, by linarith⟩, fun hd => ?_, fun hs =>
    ⟨hΨ.place_straight hW hB hR hε hz hs h0 hw hwR he, (hΨ.straight z hz hs).1⟩⟩
  by_contra hs
  rw [(hΨ.straight z hz (not_lt.1 hs)).1] at hd
  have : z 0 / (2 * τ) ≤ -(θ * τ) / (2 * τ) :=
    div_le_div_of_nonneg_right (not_lt.1 hs) (by positivity)
  rw [show -(θ * τ) / (2 * τ) = -(θ / 2) by field_simp] at this
  linarith

end IsFold

end DefectTQFT.FRS

end
