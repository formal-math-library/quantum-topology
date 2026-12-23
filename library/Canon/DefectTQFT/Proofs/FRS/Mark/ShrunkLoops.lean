/-
Loops around the fragments of squeezed models.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.FreeCut
import Canon.DefectTQFT.Proofs.FRS.Mark.Loops
import Canon.DefectTQFT.Proofs.FRS.Mark.Ring
import Canon.DefectTQFT.Proofs.FRS.Mark.SlabFigures
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ShrinkAgree
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.RingPart

/-!
# Loops in squeezed models

Let the zone of a bulk insertion be squeezed by a slide, the fragment being that of a drawn
network.  The squeezed fragment still leaves along a radius, outside the heights of its columns.
A network with this fragment which is in the slice off the zones is slid back to one with the old
fragment, a loop is added there, and the slide brings it to a looped network.

## Main results

* `DefectTQFT.FRS.Model.IsShrinking.hasStraightExit`: the radius of the squeezed fragment.
* `DefectTQFT.FRS.Model.IsShrinking.hasLoops`: loops can be added in the squeezed model.
-/

open CategoryTheory MonoidalCategory Set Filter Metric DGGPR
open RibbonGraphB (unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open _root_.DefectTQFT.Net (polar)

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier}

/-- A fragment in the region agreeing with one which leaves along a radius does so as well. -/
theorem HasStraightExit.congr {P' : Model D} {d : X.Bulk} {r β : ℝ}
    (hexit : HasStraightExit P d r β) (hzone : P'.zone d = P.zone d) (hr : P'.ref.IsInRegion D)
    (hag : Network.AgreeOn D.height P'.ref P.ref (P.zone d).openPart) :
    HasStraightExit P' d r β := by
  set z := P.zone d
  have hsub : z.openRing r z.radius ⊆ z.openPart := fun x hx => ⟨hx.1, mem_ball.2 hx.2.2⟩
  have hpos : ∀ x ∈ z.openRing r z.radius, 0 < D.height x := fun x hx =>
    height_pos_of_interior D (P.zone_interior d (z.openPart_subset_carrier (hsub hx)))
  have hlev : P'.ref.IsLevelIn (z.openRing r z.radius) :=
    hr.isLevelIn_of_agreeOn (hag.mono hsub) (z.isOpen_openRing _ _) hpos hexit.level
  refine ⟨hexit.pos, hzone ▸ hexit.lt, fun ρ hρ t => ?_, fun c => ?_, hzone.symm ▸ hlev⟩
  · rw [hzone] at hρ ⊢
    have hoff : z.radius < z.centre 0 :=
      radius_lt_centre_of_interior (P.zone_interior d (z.openPart_subset_carrier
        z.centrePt_mem_openPart))
    have hx : z.coord.symm (polar z.centre ρ t) ∈ z.openRing r z.radius :=
      ((Net.Disc.polar_mem_openRing hoff ⟨hexit.pos.le.trans hρ.1.le, hρ.2.le⟩ t).1).2 hρ
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (hexit.trace_iff ρ hρ t)
    · exact hag.mem_trace (fun i s hs e => hlev.slice i s hs (e ▸ hx)) h (hsub hx) (hpos _ hx)
    · exact hag.symm.mem_trace (fun i s hs e => hexit.level.slice i s hs (e ▸ hx)) h (hsub hx)
        (hpos _ hx)
  · rw [hzone]
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ hx
    obtain ⟨c', hc'⟩ := hag.exists_plaque hq (hsub hx)
    exact disjoint_left.1 (hexit.coupon c') (hc' (mem_image_of_mem _ hq)) hx

namespace Model.IsShrinking

variable {K₀ : Network X} {b₀ : X.Bulk} {c a b : ℝ}
  {ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier} (h : P.IsShrinking K₀ b₀ c a b ψ)

include h

/-- At time one the zone moves by the homothety. -/
theorem apply_one {x : X.carrier} (hx : x ∈ (P.zone b₀).carrier) :
    ψ.toFun 1 x ∈ (P.zone b₀).chart.source ∧
      (P.zone b₀).coord (ψ.toFun 1 x) =
        (P.zone b₀).centre + c • ((P.zone b₀).coord x - (P.zone b₀).centre) ∧
      dist ((P.zone b₀).coord (ψ.toFun 1 x)) (P.zone b₀).centre =
        c * dist ((P.zone b₀).coord x) (P.zone b₀).centre := by
  obtain ⟨h1, h2⟩ := h.squeeze.apply_of_mem 1 hx
  have h3 := h.squeeze.dist_apply 1 hx
  have e : 1 + Real.smoothTransition 1 * (c - 1) = c := by
    rw [Real.smoothTransition.one_of_one_le le_rfl]; ring
  rw [e] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- Rings go onto rings. -/
theorem apply_one_mem_openRing_iff (r : ℝ) (x : X.carrier) :
    ψ.toFun 1 x ∈ (P.zone b₀).openRing (c * r) (c * (P.zone b₀).radius) ↔
      x ∈ (P.zone b₀).openRing r (P.zone b₀).radius := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hm := h.squeeze.mem_openPart_of_apply_mem 1
      (show ψ.toFun 1 x ∈ h.squeeze.zone.openPart from ⟨hx.1, mem_ball.2 hx.2.2⟩)
    obtain ⟨-, -, hd⟩ := h.apply_one ((P.zone b₀).openPart_subset_carrier hm)
    have hlt : c * r < dist ((P.zone b₀).coord (ψ.toFun 1 x)) (P.zone b₀).centre := hx.2.1
    rw [hd] at hlt
    exact ⟨hm.1, lt_of_mul_lt_mul_left hlt h.squeeze.pos.le, mem_ball.1 hm.2⟩
  · obtain ⟨hs, -, hd⟩ := h.apply_one (show x ∈ (P.zone b₀).carrier from
      ⟨hx.1, mem_closedBall.2 hx.2.2.le⟩)
    refine ⟨hs, ?_⟩
    show dist ((P.zone b₀).coord (ψ.toFun 1 x)) (P.zone b₀).centre ∈ Ioo _ _
    rw [hd]
    exact ⟨mul_lt_mul_of_pos_left hx.2.1 h.squeeze.pos, mul_lt_mul_of_pos_left hx.2.2 h.squeeze.pos⟩

/-- Points of polar coordinates keep their angles. -/
theorem apply_one_polar {ρ : ℝ} (hρ : ρ ∈ Icc 0 (P.zone b₀).radius) (t : ℝ) :
    ψ.toFun 1 ((P.zone b₀).coord.symm (polar (P.zone b₀).centre ρ t)) =
      (P.zone b₀).coord.symm (polar (P.zone b₀).centre (c * ρ) t) := by
  set z := P.zone b₀
  have hoff : z.radius < z.centre 0 :=
    radius_lt_centre_of_interior (P.zone_interior b₀ (z.openPart_subset_carrier
      z.centrePt_mem_openPart))
  obtain ⟨h1, h2⟩ := Net.Disc.polar_point hoff hρ t
  obtain ⟨hs, hc, -⟩ := h.apply_one h1
  rw [h2] at hc
  rw [show polar z.centre (c * ρ) t = z.centre + c • (polar z.centre ρ t - z.centre) by
    simp [polar, smul_smul], ← hc, z.coord.left_inv (by rw [z.coord_source]; exact hs)]

/-- The points of the ribbons over the zone at heights from `a` on lie in a smaller disc than the
squeezed zone. -/
theorem exists_columns_low : ∃ ρm < c * (P.zone b₀).radius, 0 ≤ ρm ∧ ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (K₀.strand r s).1 ∈ (P.zone b₀).carrier → a ≤ |(K₀.strand r s).2| →
      dist ((P.zone b₀).coord (K₀.strand r s).1) (P.zone b₀).centre ≤ ρm := by
  set z := P.zone b₀
  have hcR : 0 < c * z.radius := mul_pos h.squeeze.pos z.radius_pos
  have hin : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (K₀.strand r s).1 ∈ z.carrier →
      a ≤ |(K₀.strand r s).2| → (K₀.strand r s).1 ∈ h.squeeze.zone.openPart := by
    intro r s hs hx hle
    have ht : (K₀.strand r s).2 ≠ 0 := fun e => by
      rw [e, abs_zero] at hle
      exact h.pos.not_ge hle
    by_cases hb : (K₀.strand r s).1 ∈ range X.bulkPt
    · obtain ⟨d, hd⟩ := hb
      obtain rfl := P.zone_eq_of_mem (hd ▸ hx)
        ((P.zone d).openPart_subset_carrier (P.bulkPt_mem_zone d))
      rw [← hd, ← P.zone_centre b₀]
      exact h.squeeze.zone.centrePt_mem_openPart
    · obtain ⟨d, hd, -⟩ := h.tidy.slab r s hs ht hb
      obtain rfl := P.zone_eq_of_mem hx ((P.zone d).openPart_subset_carrier hd)
      exact by_contra fun hn => (h.low r s hs ht hd hn).not_ge hle
  have hone : ∀ r, ∃ ρ, 0 ≤ ρ ∧ ρ < c * z.radius ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (K₀.strand r s).1 ∈ z.carrier → a ≤ |(K₀.strand r s).2| →
        dist (z.coord (K₀.strand r s).1) z.centre ≤ ρ := by
    intro r
    set S := Icc (0 : ℝ) 1 ∩ K₀.strand r ⁻¹' (z.carrier ×ˢ {t | a ≤ |t|})
    have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
      ((K₀.strand_contMDiffOn r).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
        (z.isClosed_carrier.prod (isClosed_le continuous_const continuous_abs))) inter_subset_left
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, hcR, fun s hs hx ht =>
        absurd (show s ∈ S from ⟨hs, hx, ht⟩) (he ▸ notMem_empty s)⟩
    have hco : ContinuousOn (fun s => dist (z.coord (K₀.strand r s).1) z.centre) S := by
      refine continuous_dist.comp_continuousOn (ContinuousOn.prodMk ?_ continuousOn_const)
      have hce := z.chart.continuousOn_extend (I := 𝓡∂ 2)
      rw [z.chart.extend_source] at hce
      exact hce.comp ((continuous_fst.comp_continuousOn (K₀.strand_contMDiffOn r).continuousOn).mono
        inter_subset_left) fun s hs => hs.2.1.1
    obtain ⟨s₀, hs₀, hmax⟩ := hS.exists_isMaxOn hne hco
    refine ⟨_, dist_nonneg, mem_ball.1 (hin r s₀ hs₀.1 hs₀.2.1 hs₀.2.2).2, fun s hs hx ht => ?_⟩
    exact hmax ⟨hs, hx, ht⟩
  choose ρ hρ0 hρ hle using hone
  rcases isEmpty_or_nonempty (Fin K₀.graph.ribbons) with he | hne
  · exact ⟨0, hcR, le_rfl, fun r => (IsEmpty.false r).elim⟩
  · obtain ⟨r₀, hr₀⟩ := Finite.exists_max ρ
    exact ⟨ρ r₀, hρ r₀, hρ0 r₀, fun r s hs hx ht => (hle r s hs hx ht).trans (hr₀ r)⟩

/-- **The squeezed fragment leaves along the same radius**, in a thinner ring. -/
theorem hasStraightExit (hK : IsDrawnAlong P G V E disc K₀) (hKr : K₀.IsInRegion D) {r β : ℝ}
    (hexit : HasStraightExit P b₀ r β) :
    ∃ r', c * r ≤ r' ∧ HasStraightExit (h.model h.network) b₀ r' β := by
  obtain ⟨ρm, hρm, hρm0, hlow⟩ := h.exists_columns_low
  set z := P.zone b₀
  have hc := h.squeeze.pos
  set r' := max (c * r) ρm with hr'
  have hcr' : c * (r' / c) = r' := mul_div_cancel₀ r' hc.ne'
  have hr'R : r' < c * z.radius := max_lt (mul_lt_mul_of_pos_left hexit.lt hc) hρm
  have hrr' : r ≤ r' / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact le_max_left _ _
  have hsub : z.openRing r z.radius ⊆ z.openPart := fun x hx => ⟨hx.1, mem_ball.2 hx.2.2⟩
  have hpos : ∀ x ∈ z.openRing r z.radius, 0 < D.height x := fun x hx =>
    height_pos_of_interior D (P.zone_interior b₀ (z.openPart_subset_carrier (hsub hx)))
  have hag : Network.AgreeOn D.height K₀ P.ref (z.openRing r z.radius) :=
    hK.agree.mono fun x hx => Or.inr (mem_iUnion.2 ⟨b₀, hsub hx⟩)
  have hlev : K₀.IsLevelIn (z.openRing r z.radius) :=
    hKr.isLevelIn_of_agreeOn hag (z.isOpen_openRing _ _) hpos hexit.level
  -- the ribbons over the thinner ring come from the old ring, in the slice
  have hsrc : ∀ i : Fin K₀.graph.ribbons, ∀ s ∈ Icc (0 : ℝ) 1,
      (h.network.strand i s).1 ∈ z.openRing r' (c * z.radius) →
        (K₀.strand i s).2 = 0 ∧ (K₀.strand i s).1 ∈ z.openRing r z.radius := by
    intro i s hs hx
    rw [h.network_strand] at hx
    set σ := heightCutoff a b (K₀.strand i s).2 with hσ
    have hm := h.squeeze.mem_openPart_of_apply_mem σ
      (show ψ.toFun σ (K₀.strand i s).1 ∈ h.squeeze.zone.openPart from ⟨hx.1, mem_ball.2 hx.2.2⟩)
    have hmc := z.openPart_subset_carrier hm
    rcases le_or_gt a |(K₀.strand i s).2| with hle | hlt
    · have h1 := hlow i s hs hmc hle
      have h2 : r' < dist (z.coord (ψ.toFun σ (K₀.strand i s).1)) z.centre := hx.2.1
      rw [h.squeeze.dist_apply σ hmc] at h2
      exact absurd (h2.trans_le ((mul_le_of_le_one_left dist_nonneg
        (h.squeeze.factor_mem σ).2).trans h1)) (le_max_right _ _).not_gt
    · rw [hσ, heightCutoff_of_abs_le h.pos.le h.lt hlt.le, ← hcr',
        h.apply_one_mem_openRing_iff] at hx
      have hx' := z.openRing_mono hrr' le_rfl hx
      exact ⟨hlev.slice i s hs hx', hx'⟩
  have hzone : (h.model h.network).zone b₀ = h.squeeze.zone := h.zone_self _
  refine ⟨r', le_max_left _ _, (mul_pos hc hexit.pos).trans_le (le_max_left _ _),
    hzone.symm ▸ hr'R, fun ρ hρ t => ?_, fun d => ?_, ?_⟩
  · rw [hzone] at hρ ⊢
    show z.coord.symm (polar z.centre ρ t) ∈ h.network.trace ↔ _
    have hρc : ρ / c ∈ Ioo r z.radius :=
      ⟨hrr'.trans_lt ((div_lt_div_iff_of_pos_right hc).2 hρ.1),
        (div_lt_iff₀' hc).2 hρ.2⟩
    have hI : ρ / c ∈ Icc 0 z.radius := ⟨hexit.pos.le.trans hρc.1.le, hρc.2.le⟩
    have hx : z.coord.symm (polar z.centre (ρ / c) t) ∈ z.openRing r z.radius :=
      ((Net.Disc.polar_mem_openRing (radius_lt_centre_of_interior (P.zone_interior b₀
        (z.openPart_subset_carrier z.centrePt_mem_openPart))) hI t).1).2 hρc
    have hx' : ψ.toFun 1 (z.coord.symm (polar z.centre (ρ / c) t)) ∈
        z.openRing r' (c * z.radius) := by
      rw [← hcr', h.apply_one_mem_openRing_iff]
      exact ⟨hx.1, by
        show dist (z.coord (z.coord.symm _)) z.centre ∈ Ioo (r' / c) z.radius
        rw [(Net.Disc.polar_mem_openRing (a := r) (b := z.radius) (radius_lt_centre_of_interior
          (P.zone_interior b₀ (z.openPart_subset_carrier z.centrePt_mem_openPart))) hI t).2]
        exact ⟨(div_lt_div_iff_of_pos_right hc).2 hρ.1, hρc.2⟩⟩
    have e : z.coord.symm (polar z.centre ρ t) =
        ψ.toFun 1 (z.coord.symm (polar z.centre (ρ / c) t)) := by
      rw [h.apply_one_polar hI, mul_div_cancel₀ ρ hc.ne']
    rw [e]
    refine (K₀.mem_trace_slabMotion_iff ψ h.pos h.lt fun i s hs he => ?_).trans
      (Iff.trans ⟨fun hm => ?_, fun hm => ?_⟩ (hexit.trace_iff _ hρc t))
    · rcases he with he | he
      · exact (hsrc i s hs (mem_of_eq_of_mem he hx')).1
      · exact hlev.slice i s hs (mem_of_eq_of_mem he hx)
    · exact hag.mem_trace (fun i s hs e => hlev.slice i s hs (e ▸ hx)) hm hx (hpos _ hx)
    · exact hag.symm.mem_trace (fun i s hs e => hexit.level.slice i s hs (e ▸ hx)) hm hx
        (hpos _ hx)
  · rw [hzone]
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ hx
    have hx' : ψ.toFun 1 (K₀.plaque d q) ∈ z.openRing r' (c * z.radius) := hx
    rw [← hcr', h.apply_one_mem_openRing_iff] at hx'
    have hx'' := z.openRing_mono hrr' le_rfl hx'
    obtain ⟨d', hd'⟩ := hag.exists_plaque hq hx''
    exact disjoint_left.1 (hexit.coupon d') (hd' (mem_image_of_mem _ hq)) hx''
  · rw [hzone]
    refine ⟨fun i s hs hx => (congrArg Prod.snd (h.network_strand i s)).trans (hsrc i s hs hx).1,
      fun i s hs hx => hlev.colour i s hs (hsrc i s hs hx).2, fun i s hs hx => ?_⟩
    obtain ⟨h0, hxr⟩ := hsrc i s hs hx
    obtain ⟨β', γ, hβ', hf⟩ := hlev.framing i s hs hxr
    refine ⟨β', γ, hβ', ?_⟩
    set F := K₀.slabMotion ψ h.pos h.lt
    show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (K₀.strand i s)
      (K₀.framing i s) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        β' • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) + γ • curveVelocity (F.moved.strand i) s
    have hvel : curveVelocity (F.moved.strand i) s = _ :=
      curveVelocity_diffeomorph F.toDiffeomorph (K₀.strand_contMDiffOn i) hs
    rw [hf]
    refine ((map_combination _ 1 β' γ (curveVelocity (K₀.strand i) s) _).2).trans
      (congrArg₂ (· + ·) (congrArg (β' • ·) ?_) (congrArg (γ • ·) hvel.symm))
    exact (mfderiv_slabLift_one ψ (contDiff_heightCutoff a b)
      (heightCutoff_eventuallyEq h.pos.le h.lt (by rw [h0, abs_zero]; exact h.pos)) _).trans
      (Prod.ext (ContinuousLinearMap.map_zero _) rfl)

end Model.IsShrinking

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {P : Model D}
  {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K₀ : Network X} {b₀ : X.Bulk}
  {c a b : ℝ} {ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier}

namespace Model.IsShrinking

variable (h : P.IsShrinking K₀ b₀ c a b ψ)

include h in
/-- A network with the squeezed fragment, slid back, has the old fragment and is in the slice off
the zones. -/
theorem agreeOn_slidBack (hK : IsDrawnAlong P G V E disc K₀) {N : Network X}
    (href : Network.AgreeOn D.height N h.network h.squeeze.zone.openPart)
    (hslice : ∀ z ∈ N.strandFigure D.height, 1 < (h.model h.network).depth z.1.1 →
      z.1.1 ∉ (h.model h.network).zones → z.1.2 = 0) :
    Network.AgreeOn D.height (N.slabMotion ψ.symm h.pos h.lt).moved P.ref (P.zone b₀).openPart ∧
      ∀ z ∈ (N.slabMotion ψ.symm h.pos h.lt).moved.strandFigure D.height,
        1 < P.depth z.1.1 → z.1.1 ∉ P.zones → z.1.2 = 0 := by
  set Φ := slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1
  set z₀ := P.zone b₀
  set N' := (N.slabMotion ψ.symm h.pos h.lt).moved
  have hNfig := N.strandFigure_eq_slabMotion ψ h.pos h.lt (D := D) h.height
  have hKfig : h.network.strandFigure D.height = movePoint Φ '' K₀.strandFigure D.height :=
    K₀.strandFigure_slabMotion ψ h.pos h.lt h.height
  have hzones : ∀ {y : X.carrier}, y ∈ z₀.carrier → y ∉ h.squeeze.zone.openPart →
      y ∉ (h.model h.network).zones := fun {y} hy hn hm => by
    obtain ⟨d, hd⟩ := mem_iUnion.1 hm
    rcases eq_or_ne d b₀ with rfl | hne
    · rw [h.zone_self] at hd
      exact hn hd
    · rw [h.zone_of_ne _ hne] at hd
      exact disjoint_left.1 (P.zone_disjoint d b₀ hne) ((P.zone d).openPart_subset_carrier hd) hy
  have hin : ∀ w ∈ N'.strandFigure D.height, w.1.1 ∈ z₀.openPart →
      (Φ w.1).1 ∈ h.squeeze.zone.openPart := by
    intro w hw hx
    by_contra hn
    have hx' : w.1.1 ∈ z₀.carrier := z₀.openPart_subset_carrier hx
    obtain ⟨h1, h2⟩ := h.squeeze.apply_of_mem (1 * heightCutoff a b w.1.2) hx'
    have hd := h.squeeze.dist_apply (1 * heightCutoff a b w.1.2) hx'
    have hmem : (Φ w.1).1 ∈ z₀.carrier := ⟨h1, mem_closedBall.2 (hd.trans_le
      ((mul_le_of_le_one_left dist_nonneg (h.squeeze.factor_mem _).2).trans
        (mem_closedBall.1 hx'.2)))⟩
    have h0 : w.1.2 = 0 := hslice (movePoint Φ w) (hNfig.1 ▸ mem_image_of_mem _ hw)
      (h.deep _ (h.zone_subset_support hmem)) (hzones hmem hn)
    refine hn ?_
    show ψ.toFun (1 * heightCutoff a b w.1.2) w.1.1 ∈ _
    rw [h0, heightCutoff_of_abs_le h.pos.le h.lt (by simpa using h.pos.le), _root_.one_mul]
    exact h.squeeze.apply_one_mem_openPart hx
  refine ⟨Network.AgreeOn.trans ⟨?_, ?_⟩
    (hK.agree.mono fun x hx => Or.inr (mem_iUnion.2 ⟨b₀, hx⟩)), fun w hw hdeep hout => ?_⟩
  · ext w
    constructor
    · rintro ⟨hw, hx⟩
      obtain ⟨w₀, hw₀, e⟩ := hKfig ▸ ((Set.ext_iff.1 href.1 (movePoint Φ w)).1
        ⟨hNfig.1 ▸ mem_image_of_mem _ hw, hin w hw hx⟩).1
      obtain rfl : w₀ = w := by
        rw [← movePoint_slabLift_symm ψ a b w₀, e, movePoint_slabLift_symm]
      exact ⟨hw₀, hx⟩
    · rintro ⟨hw, hx⟩
      refine ⟨?_, hx⟩
      have hin' : (Φ w.1).1 ∈ h.squeeze.zone.openPart := by
        obtain ⟨i, s, hs, -, _, -, _, -, _, rfl⟩ := hw
        show ψ.toFun (1 * heightCutoff a b (K₀.strand i s).2) (K₀.strand i s).1 ∈ _
        rw [_root_.one_mul]
        exact (h.strand_mem_zone_iff i hs).2 hx
      obtain ⟨hmw, -⟩ := (Set.ext_iff.1 href.1 (movePoint Φ w)).2
        ⟨hKfig ▸ mem_image_of_mem _ hw, hin'⟩
      obtain ⟨w', hw', e⟩ := hNfig.1 ▸ hmw
      rwa [show w = w' by
        rw [← movePoint_slabLift_symm ψ a b w, ← e, movePoint_slabLift_symm]]
  · have hcK : h.network.couponFigure = (fun w => (Φ ∘ w.1, w.2)) '' K₀.couponFigure :=
      (K₀.slabMotion ψ h.pos h.lt).couponFigure_moved
    have hbase : ∀ {M : Network X}, ∀ w ∈ M.couponFigure, ∀ q,
        (Φ (w.1 q)).1 ∈ h.squeeze.zone.openPart ↔ (w.1 q).1 ∈ z₀.openPart := by
      rintro M w ⟨e, -, ρ, hρ, -⟩ q
      rw [hρ q]
      show ψ.toFun (1 * heightCutoff a b 0) _ ∈ _ ↔ _
      rw [heightCutoff_of_abs_le h.pos.le h.lt (by simpa using h.pos.le), _root_.one_mul]
      exact h.apply_one_mem_zone_iff _
    have hinj : Function.Injective
        fun w : (unitSquare → X.carrier × ℝ) × Arrow C => ((Φ ∘ w.1, w.2) : _ × Arrow C) :=
      fun w w' e => Prod.ext (funext fun q => Φ.injective (congrFun (congrArg Prod.fst e) q))
        (congrArg Prod.snd e :)
    ext w
    constructor
    · rintro ⟨hw, q, hq⟩
      obtain ⟨hmw, -⟩ := (Set.ext_iff.1 href.2 _).1
        ⟨hNfig.2 ▸ mem_image_of_mem _ hw, q, (hbase w hw q).2 hq⟩
      obtain ⟨w', hw', e⟩ := hcK ▸ hmw
      exact ⟨hinj e ▸ hw', q, hq⟩
    · rintro ⟨hw, q, hq⟩
      obtain ⟨hmw, -⟩ := (Set.ext_iff.1 href.2 _).2
        ⟨hcK ▸ mem_image_of_mem _ hw, q, (hbase w hw q).2 hq⟩
      obtain ⟨w', hw', e⟩ := hNfig.2 ▸ hmw
      exact ⟨hinj e ▸ hw', q, hq⟩
  · refine hslice (movePoint Φ w) (hNfig.1 ▸ mem_image_of_mem _ hw)
      ((h.lt_depth_iff le_rfl _ w.1.1).2 hdeep) fun hm => hout ?_
    obtain ⟨e, he⟩ := mem_iUnion.1 hm
    refine mem_iUnion.2 ⟨e, ?_⟩
    rcases eq_or_ne e b₀ with rfl | hne
    · rw [h.zone_self] at he
      exact h.squeeze.mem_openPart_of_apply_mem _ he
    · rw [h.zone_of_ne _ hne] at he
      exact (ψ.toFun_mem_iff
        (Or.inr ((h.apart e hne).mono_right (P.zone e).openPart_subset_carrier)) _ _).1 he

include h in
/-- **Loops can be added in the squeezed model.** -/
theorem hasLoops (hK : IsDrawnAlong P G V E disc K₀) (hKr : K₀.IsInRegion D)
    (hL : HasLoops Z P) : HasLoops Z (h.model h.network) := by
  intro e
  obtain ⟨r, β, hexit, hloop⟩ := hL e
  have hnr : h.network.IsInRegion D :=
    Network.isInRegion_slabMotion hKr ψ h.pos h.lt h.height
  by_cases he : e = b₀
  swap
  · -- nothing moves in the other zones
    have hzone : (h.model h.network).zone e = P.zone e := h.zone_of_ne _ he
    have hag : Network.AgreeOn D.height h.network P.ref (P.zone e).openPart :=
      Network.AgreeOn.trans (K₀.agreeOn_slabMotion ψ h.pos h.lt h.height
        ((h.apart e he).mono_right (P.zone e).openPart_subset_carrier) fun c' q hq hx =>
          (h.apart e he).symm.mono_left (hK.plaque_subset_zone hq hx))
        (hK.agree.mono fun x hx => Or.inr (mem_iUnion.2 ⟨e, hx⟩))
    refine ⟨r, β, hexit.congr hzone hnr hag, ?_⟩
    rw [hzone]
    intro r' hr' N hN href hpl hslice α hα σ hσ
    refine hloop r' hr' N hN (href.trans hag) hpl (fun w hw hd hout => hslice w hw hd fun hm => ?_)
      α hα σ hσ
    obtain ⟨e', he'⟩ := mem_iUnion.1 hm
    refine hout (mem_iUnion.2 ⟨e', ?_⟩)
    rcases eq_or_ne e' b₀ with rfl | hne
    · rw [h.zone_self] at he'
      exact ⟨he'.1, mem_ball.2 ((mem_ball.1 he'.2).trans_le
        (mul_le_of_le_one_left (P.zone e').radius_pos.le h.squeeze.le_one))⟩
    · rwa [h.zone_of_ne _ hne] at he'
  subst he
  obtain ⟨r₁, hr₁, hexit'⟩ := h.hasStraightExit hK hKr hexit
  set z := P.zone e with hz
  have hc := h.squeeze.pos
  have hzone : (h.model h.network).zone e = h.squeeze.zone := h.zone_self _
  have hrad : ((h.model h.network).zone e).radius = c * z.radius := congrArg Net.Disc.radius hzone
  refine ⟨r₁, β, hexit', ?_⟩
  intro r' hr' N hN href hpl hslice α hα σ hσ
  rw [hrad] at hr'
  rw [hzone] at href hpl ⊢
  change ∃ K, _ ∧ IsLooped D N K h.squeeze.zone α σ r' (c * z.radius)
  change N.IsPlanarIn (z.openRing r' (c * z.radius)) at hpl
  set N' := (N.slabMotion ψ.symm h.pos h.lt).moved
  set Φ := slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1
  set r₂ := r' / c with hr₂
  have hcr : c * r₂ = r' := mul_div_cancel₀ r' hc.ne'
  have hr₂m : r₂ ∈ Ioo r z.radius :=
    ⟨by rw [hr₂, lt_div_iff₀ hc, mul_comm]; exact hr₁.trans_lt hr'.1,
      (div_lt_iff₀' hc).2 hr'.2⟩
  have hN'r : N'.IsInRegion D := Network.isInRegion_slabMotion hN ψ.symm h.pos h.lt h.height
  obtain ⟨href', hslice'⟩ := h.agreeOn_slidBack hK href hslice
  have hNfig := N.strandFigure_eq_slabMotion ψ h.pos h.lt (D := D) h.height
  have hringiff : ∀ x, ψ.toFun 1 x ∈ z.openRing r' (c * z.radius) ↔
      x ∈ z.openRing r₂ z.radius := fun x => by rw [← hcr]; exact h.apply_one_mem_openRing_iff r₂ x
  -- the preimage of a ring which widens the loop ring
  have hback : ∀ (U : Set X.carrier) (ρ : ℝ), IsOpen U →
      (∀ x ∈ z.chart.source, dist (z.coord x) z.centre < c * z.radius →
        (x ∈ U ↔ ρ < dist (z.coord x) z.centre)) → N.IsPlanarIn U →
      N'.IsPlanarIn (ψ.toFun 1 ⁻¹' U) := by
    intro U ρ hU hcond hUpl
    refine hUpl.slabMotion ψ.symm h.pos h.lt (T := U) (fun x => ?_) ?_
    · show ψ.toFun 1 (ψ.invFun 1 x) ∈ U ↔ x ∈ U
      rw [ψ.right_inv]
    refine hN'r.slice_of_figure (hU.preimage (ψ.contMDiff 1).continuous) fun w hw hx => ?_
    have hwN : movePoint Φ w ∈ N.strandFigure D.height := hNfig.1 ▸ mem_image_of_mem _ hw
    by_contra hne
    have hnotU : (Φ w.1).1 ∉ U := fun hm => by
      obtain ⟨i, s, hs, -, _, -, _, -, _, e'⟩ := hwN
      have e1 : Φ w.1 = N.strand i s := (Sigma.mk.inj_iff.1 e').1
      refine hne ?_
      have h1 := hUpl.slice i s hs (e1 ▸ hm)
      rwa [← e1] at h1
    set t := 1 * heightCutoff a b w.1.2
    have hsupp : w.1.1 ∈ ψ.support := by
      by_contra hn
      refine hnotU ?_
      show ψ.toFun t w.1.1 ∈ U
      rw [ψ.fixed _ _ hn]
      rwa [mem_preimage, ψ.fixed _ _ hn] at hx
    have hy : ψ.toFun t w.1.1 ∈ ψ.support := ψ.mapsTo_support t hsupp
    refine hne (hslice (movePoint Φ w) hwN (h.deep _ hy) fun hm => ?_)
    obtain ⟨e', he'⟩ := mem_iUnion.1 hm
    rcases eq_or_ne e' e with rfl | hne'
    swap
    · rw [h.zone_of_ne _ hne'] at he'
      exact disjoint_left.1 (h.apart e' hne') hy ((P.zone e').openPart_subset_carrier he')
    rw [h.zone_self] at he'
    have hwz := h.squeeze.mem_openPart_of_apply_mem t he'
    have hwc := z.openPart_subset_carrier hwz
    obtain ⟨hs1, -, hd1⟩ := h.apply_one hwc
    have hlow : c * dist (z.coord w.1.1) z.centre < c * z.radius :=
      mul_lt_mul_of_pos_left (mem_ball.1 hwz.2) hc
    have h1 := (hcond _ hs1 (hd1.trans_lt hlow)).1 hx
    rw [hd1] at h1
    refine hnotU ((hcond _ he'.1 (mem_ball.1 he'.2)).2 (h1.trans_le ?_))
    show _ ≤ dist (z.coord (ψ.toFun t w.1.1)) z.centre
    rw [h.squeeze.dist_apply t hwc]
    exact mul_le_mul_of_nonneg_right (h.squeeze.factor_mem t).1 dist_nonneg
  have hcondring : ∀ x ∈ z.chart.source, dist (z.coord x) z.centre < c * z.radius →
      (x ∈ z.openRing r' (c * z.radius) ↔ r' < dist (z.coord x) z.centre) := fun x hx hd =>
    ⟨fun hm => hm.2.1, fun hm => ⟨hx, hm, hd⟩⟩
  have hN'ring : N'.IsPlanarIn (z.openRing r₂ z.radius) := by
    have := hback _ r' (z.isOpen_openRing _ _) hcondring hpl
    rwa [show ψ.toFun 1 ⁻¹' z.openRing r' (c * z.radius) = z.openRing r₂ z.radius from
      Set.ext hringiff] at this
  obtain ⟨K', hv, hK'⟩ := hloop r₂ hr₂m N' hN'r href' hN'ring hslice' α hα σ hσ
  set K := (K'.slabMotion ψ h.pos h.lt).moved with hKdef
  have hKreg : K.IsInRegion D := Network.isInRegion_slabMotion hK'.region ψ h.pos h.lt h.height
  have hK'ring : K'.IsPlanarIn (z.openRing r₂ z.radius) :=
    hK'.planar _ (z.isOpen_openRing _ _) r₂ le_rfl
      (fun x hx hd => ⟨fun hm => hm.2.1, fun hm => ⟨hx, hm, hd⟩⟩) hN'ring
  obtain ⟨a₂, b₂, hra, hab, hbR, hagK⟩ := hK'.agree
  set S := z.coord.symm '' (closedBall z.centre b₂ \ ball z.centre a₂)
  set S' := z.coord.symm '' (closedBall z.centre (c * b₂) \ ball z.centre (c * a₂))
  have hr₂0 : 0 < r₂ := hexit.pos.trans hr₂m.1
  have hoff : z.radius < z.centre 0 :=
    radius_lt_centre_of_interior (P.zone_interior e (z.openPart_subset_carrier
      z.centrePt_mem_openPart))
  have hSring : S ⊆ z.openRing r₂ z.radius := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨t, ht⟩ := Net.exists_polar_eq z.centre p
    rw [← ht]
    refine ((Net.Disc.polar_mem_openRing hoff ⟨dist_nonneg, (mem_closedBall.1 hp.1).trans hbR.le⟩
      t).1).2 ⟨hra.trans_le (not_lt.1 fun hlt => hp.2 (mem_ball.2 hlt)),
        (mem_closedBall.1 hp.1).trans_lt hbR⟩
  have hSS' : ∀ x ∈ S, ψ.toFun 1 x ∈ S' := by
    rintro x ⟨p, hp, rfl⟩
    obtain ⟨t, ht⟩ := Net.exists_polar_eq z.centre p
    rw [← ht, h.apply_one_polar ⟨dist_nonneg, (mem_closedBall.1 hp.1).trans hbR.le⟩]
    refine mem_image_of_mem _ ⟨mem_closedBall.2 ?_, fun hm => hp.2 (mem_ball.2 ?_)⟩
    · rw [Net.dist_polar, abs_of_nonneg (mul_nonneg hc.le dist_nonneg)]
      exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hp.1) hc.le
    · have h1 := mem_ball.1 hm
      rw [Net.dist_polar, abs_of_nonneg (mul_nonneg hc.le dist_nonneg)] at h1
      exact lt_of_mul_lt_mul_left h1 hc.le
  have hKfig : K.strandFigure D.height = movePoint Φ '' K'.strandFigure D.height :=
    K'.strandFigure_slabMotion ψ h.pos h.lt h.height
  have hKcfig : K.couponFigure = (fun w => (Φ ∘ w.1, w.2)) '' K'.couponFigure :=
    (K'.slabMotion ψ h.pos h.lt).couponFigure_moved
  -- a point over the loop ring is in the slice
  have hzero : ∀ {M : Network X}, M.IsPlanarIn (z.openRing r₂ z.radius) →
      ∀ w ∈ M.strandFigure D.height, w.1.1 ∈ S → w.1.2 = 0 := fun hM w hw hx => by
    obtain ⟨i, s, hs, -, _, -, _, -, _, rfl⟩ := hw
    exact hM.slice i s hs (hSring hx)
  have hKplanar : ∀ (U : Set X.carrier) (ρ : ℝ), IsOpen U → ρ ≤ r' →
      (∀ x ∈ z.chart.source, dist (z.coord x) z.centre < c * z.radius →
        (x ∈ U ↔ ρ < dist (z.coord x) z.centre)) → N.IsPlanarIn U → K.IsPlanarIn U := by
    intro U ρ hU hρ hcond hUpl
    have hT : K'.IsPlanarIn (ψ.toFun 1 ⁻¹' U) := by
      refine hK'.planar _ (hU.preimage (ψ.contMDiff 1).continuous) (ρ / c)
        ((div_le_div_iff_of_pos_right hc).2 hρ) (fun x hx hd => ?_) (hback U ρ hU hcond hUpl)
      obtain ⟨h1, -, h3⟩ := h.apply_one (show x ∈ z.carrier from ⟨hx, mem_closedBall.2 hd.le⟩)
      rw [mem_preimage, hcond _ h1 (h3.trans_lt (mul_lt_mul_of_pos_left hd hc)), h3,
        div_lt_iff₀' hc]
    refine hT.slabMotion ψ h.pos h.lt (fun x => Iff.rfl)
      (hKreg.slice_of_figure hU fun w hw hx => ?_)
    rw [hKfig] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    show w'.1.2 = 0
    by_cases hwS : w'.1.1 ∈ S
    · exact hzero hK'ring w' hw' hwS
    · obtain ⟨i, s, hs, -, _, -, _, -, _, e'⟩ := (hNfig.1 ▸ mem_image_of_mem (movePoint Φ)
        ((Set.ext_iff.1 hagK.1 w').1 ⟨hw', hwS⟩).1 : movePoint Φ w' ∈ N.strandFigure D.height)
      have e1 : Φ w'.1 = N.strand i s := (Sigma.mk.inj_iff.1 e').1
      have h1 := hUpl.slice i s hs (e1 ▸ hx)
      rwa [← e1] at h1
  have hKring : K.IsPlanarIn (z.openRing r' (c * z.radius)) :=
    hKplanar _ r' (z.isOpen_openRing _ _) le_rfl hcondring hpl
  have htr : ∀ x ∈ z.openRing r₂ z.radius, ψ.toFun 1 x ∈ K.trace ↔ x ∈ K'.trace := fun x hx => by
    refine K'.mem_trace_slabMotion_iff ψ h.pos h.lt fun i s hs he => ?_
    rcases he with he | he
    · exact hKring.slice i s hs (mem_of_eq_of_mem he ((hringiff x).2 hx))
    · exact hK'ring.slice i s hs (mem_of_eq_of_mem he hx)
  -- a ribbon over the ring comes from the old ring
  have hfrom : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ {x}, (K.strand i s).1 = ψ.toFun 1 x →
      x ∈ z.openRing r₂ z.radius → (K'.strand i s).1 = x := fun i s hs x he hx => by
    have h0 : (K'.strand i s).2 = 0 :=
      hKring.slice i s hs (mem_of_eq_of_mem he ((hringiff x).2 hx))
    have he' : ψ.toFun (heightCutoff a b (K'.strand i s).2) (K'.strand i s).1 = ψ.toFun 1 x :=
      (congrArg Prod.fst (K'.slabMotion_strand ψ h.pos h.lt i s)).symm.trans he
    rw [h0, heightCutoff_of_abs_le h.pos.le h.lt (by simpa using h.pos.le)] at he'
    exact (ψ.diffeo 1).injective he'
  refine ⟨K, (Network.haveEqualVectors_slabMotion Z N ψ.symm h.pos h.lt h.height).trans
      (hv.trans (Network.haveEqualVectors_slabMotion Z K' ψ h.pos h.lt h.height)),
    hKreg, ⟨c * a₂, c * b₂, ?_, mul_lt_mul_of_pos_left hab hc, mul_lt_mul_of_pos_left hbR hc,
      ?_⟩, fun U hU ρ hρ hcond => hKplanar U ρ hU hρ hcond, ?_, ?_⟩
  · rw [← hcr]
    exact mul_lt_mul_of_pos_left hra hc
  · -- agreement outside the loop
    change Network.AgreeOn D.height K N S'ᶜ
    have hout : ∀ {M : Network X}, M.IsPlanarIn (z.openRing r₂ z.radius) →
        ∀ w ∈ M.strandFigure D.height, (Φ w.1).1 ∉ S' → w.1.1 ∉ S := fun hM w hw hn hx => by
      refine hn ?_
      show ψ.toFun (1 * heightCutoff a b w.1.2) w.1.1 ∈ S'
      rw [hzero hM w hw hx, heightCutoff_of_abs_le h.pos.le h.lt (by simpa using h.pos.le),
        _root_.one_mul]
      exact hSS' _ hx
    have houtc : ∀ {M : Network X}, ∀ w ∈ M.couponFigure, ∀ q, (Φ (w.1 q)).1 ∉ S' →
        (w.1 q).1 ∉ S := fun {M} w hw q hn hx => by
      obtain ⟨e', -, ρ, hρ, -⟩ := hw
      refine hn ?_
      rw [hρ q] at hx ⊢
      show ψ.toFun (1 * heightCutoff a b 0) _ ∈ S'
      rw [heightCutoff_of_abs_le h.pos.le h.lt (by simpa using h.pos.le), _root_.one_mul]
      exact hSS' _ hx
    refine ⟨Set.ext fun w => ⟨?_, ?_⟩, Set.ext fun w => ⟨?_, ?_⟩⟩
    · rintro ⟨hw, hx⟩
      rw [hKfig] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact ⟨hNfig.1 ▸ mem_image_of_mem _ ((Set.ext_iff.1 hagK.1 w').1
        ⟨hw', hout hK'ring w' hw' hx⟩).1, hx⟩
    · rintro ⟨hw, hx⟩
      obtain ⟨w', hw', rfl⟩ := hNfig.1 ▸ hw
      exact ⟨hKfig ▸ mem_image_of_mem _ ((Set.ext_iff.1 hagK.1 w').2
        ⟨hw', hout hN'ring w' hw' hx⟩).1, hx⟩
    · rintro ⟨hw, q, hq⟩
      rw [hKcfig] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact ⟨hNfig.2 ▸ mem_image_of_mem _ ((Set.ext_iff.1 hagK.2 w').1
        ⟨hw', q, houtc w' hw' q hq⟩).1, q, hq⟩
    · rintro ⟨hw, q, hq⟩
      obtain ⟨w', hw', rfl⟩ := hNfig.2 ▸ hw
      exact ⟨hKcfig ▸ mem_image_of_mem _ ((Set.ext_iff.1 hagK.2 w').2
        ⟨hw', q, houtc w' hw' q hq⟩).1, q, hq⟩
  · -- the crossing
    obtain ⟨d₂, hd₂, honce, harc, r₀, s₀, hs₀, hrs₀, hhead⟩ := hK'.crossing
    have hd₂I : d₂ ∈ Icc 0 z.radius := ⟨(hr₂0.trans hd₂.1).le, hd₂.2.le⟩
    set x := z.coord.symm (polar z.centre d₂ α) with hxdef
    obtain ⟨hxring, hxd⟩ := Net.Disc.polar_mem_openRing (a := r₂) (b := z.radius) hoff hd₂I α
    replace hxring := hxring.2 hd₂
    have hpt : h.squeeze.zone.coord.symm (polar h.squeeze.zone.centre (c * d₂) α) =
        ψ.toFun 1 x := (h.apply_one_polar hd₂I α).symm
    have hxc : x ∈ z.carrier := z.openRing_subset_carrier le_rfl hxring
    obtain ⟨hy1, hy2, hy3⟩ := h.apply_one hxc
    rw [hxd] at hy3
    refine ⟨c * d₂, ⟨hcr ▸ mul_lt_mul_of_pos_left hd₂.1 hc, mul_lt_mul_of_pos_left hd₂.2 hc⟩,
      fun ρ hρ => ?_, ?_, ?_⟩
    · have hρc : ρ / c ∈ Ioo r₂ z.radius :=
        ⟨(div_lt_div_iff_of_pos_right hc).2 hρ.1, (div_lt_iff₀' hc).2 hρ.2⟩
      have hI : ρ / c ∈ Icc 0 z.radius := ⟨hr₂0.le.trans hρc.1.le, hρc.2.le⟩
      change z.coord.symm (polar z.centre ρ α) ∈ K.trace ↔ _
      conv_lhs => rw [show ρ = c * (ρ / c) from (mul_div_cancel₀ ρ hc.ne').symm,
        ← h.apply_one_polar hI, htr _ (((Net.Disc.polar_mem_openRing hoff hI α).1).2 hρc),
        honce _ hρc]
      rw [div_eq_iff hc.ne', mul_comm]
    · rw [hpt]
      exact
        { mem := ⟨hy1, mem_ball.2 (hy3.trans_lt (mul_lt_mul_of_pos_left hd₂.2 hc))⟩
          ne_centre := fun he => by
            have he' : z.coord (ψ.toFun 1 x) = z.centre := he
            rw [he', dist_self] at hy3
            exact (mul_pos hc (hr₂0.trans hd₂.1)).ne hy3
          planar := ⟨_, z.isOpen_openRing r' (c * z.radius), (hringiff x).2 hxring, hKring⟩
          ends := fun i hi => harc.ends i
            (hfrom i.1 _ (by cases i.2 <;> simp [RibbonGraphB.level]) hi hxring)
          coupon := by
            rintro i ⟨q, hq, he⟩
            exact harc.coupon i ⟨q, hq, (ψ.diffeo 1).injective he⟩
          germ := by
            have hev := ((ψ.contMDiff_inv 1).continuous.tendsto (ψ.toFun 1 x)).eventually
              (show ∀ᶠ y in 𝓝 (ψ.invFun 1 (ψ.toFun 1 x)), y ∈ z.openRing r₂ z.radius ∧
                (y ∈ K'.trace ↔ dist (z.coord y) z.centre = dist (z.coord x) z.centre) by
                rw [ψ.left_inv]
                exact ((z.isOpen_openRing _ _).eventually_mem hxring).and harc.germ)
            filter_upwards [hev] with y hy
            obtain ⟨-, -, hd'⟩ := h.apply_one (z.openRing_subset_carrier le_rfl hy.1)
            rw [ψ.right_inv] at hd'
            have := htr _ hy.1
            rw [ψ.right_inv] at this
            change y ∈ K.trace ↔ dist (z.coord y) z.centre = dist (z.coord (ψ.toFun 1 x)) z.centre
            rw [this, hy.2, hd', hy3, hxd]
            exact (mul_right_inj' hc.ne').symm }
    · rw [hpt]
      have hx0 : (K'.strand r₀ s₀).1 = x := hrs₀
      have hev : ∀ᶠ u in 𝓝 s₀, (K'.strand r₀ u).1 ∈ z.openRing r₂ z.radius ∧
          u ∈ Icc (0 : ℝ) 1 :=
        (((K'.continuousOn_fst_strand r₀).continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)).eventually_mem
          ((z.isOpen_openRing _ _).mem_nhds (mem_of_eq_of_mem hx0 hxring))).and
          (Icc_mem_nhds hs₀.1 hs₀.2)
      have hstr : ∀ᶠ u in 𝓝 s₀, z.coord (K.strand r₀ u).1 =
          z.centre + c • (z.coord (K'.strand r₀ u).1 - z.centre) := by
        filter_upwards [hev] with u hu
        show z.coord ((K'.slabMotion ψ h.pos h.lt).moved.strand r₀ u).1 = _
        rw [K'.slabMotion_strand ψ h.pos h.lt r₀ u, hK'ring.slice r₀ u hu.2 hu.1,
          heightCutoff_of_abs_le h.pos.le h.lt (by simpa using h.pos.le)]
        exact (h.apply_one (z.openRing_subset_carrier le_rfl hu.1)).2.1
      have hK0 : (K.strand r₀ s₀).1 = ψ.toFun 1 x := by
        show ((K'.slabMotion ψ h.pos h.lt).moved.strand r₀ s₀).1 = _
        rw [K'.slabMotion_strand ψ h.pos h.lt r₀ s₀, hx0, hK'ring.slice r₀ s₀
          (Ioo_subset_Icc_self hs₀) (mem_of_eq_of_mem hx0 hxring),
          heightCutoff_of_abs_le h.pos.le h.lt (by simpa using h.pos.le)]
      refine ⟨r₀, s₀, hs₀, hK0, ?_⟩
      change 0 < σ * z.heading (fun u => (K.strand r₀ u).1) s₀
      have hhead' : z.heading (fun u => (K.strand r₀ u).1) s₀ =
          c ^ 2 * z.heading (fun u => (K'.strand r₀ u).1) s₀ := by
        have hd : deriv (z.coord ∘ fun u => (K.strand r₀ u).1) s₀ =
            c • deriv (z.coord ∘ fun u => (K'.strand r₀ u).1) s₀ := by
          have he' : (z.coord ∘ fun u => (K.strand r₀ u).1) =ᶠ[𝓝 s₀]
              fun u => z.centre + c • (z.coord (K'.strand r₀ u).1 - z.centre) := hstr
          rw [he'.deriv_eq, deriv_const_add, deriv_fun_const_smul_field, deriv_sub_const]
          rfl
        rw [Net.Disc.heading, Net.Disc.heading, hd, hstr.self_of_nhds, add_sub_cancel_left,
          show ∀ v : Net.Plane, Net.turn (Real.pi / 2) (c • v) = c • Net.turn (Real.pi / 2) v from
            fun v => by
              ext i
              fin_cases i <;> simp [Net.turn],
          inner_smul_left, inner_smul_right]
        simp only [RCLike.conj_to_real]
        ring
      rw [hhead', mul_left_comm]
      exact mul_pos (pow_pos hc 2) hhead
  · -- connected without the crossing
    change _root_.IsPreconnected (K.trace ∩ z.slitRegion α r' (c * z.radius))
    have hr'0 : 0 ≤ r' := hcr ▸ (mul_pos hc hr₂0).le
    have hcR : c * z.radius ≤ z.radius := mul_le_of_le_one_left z.radius_pos.le h.squeeze.le_one
    have hslit : ∀ y ∈ z.openRing r₂ z.radius,
        (ψ.toFun 1 y ∈ z.slitRegion α r' (c * z.radius) ↔ y ∈ z.slitRegion α r₂ z.radius) := by
      intro y hy
      rw [z.mem_slitRegion_iff hoff hcR hr'0 ((hringiff y).2 hy),
        z.mem_slitRegion_iff hoff le_rfl hr₂0.le hy]
      constructor
      · intro h' ρ hρ he'
        refine h' (c * ρ) ⟨hcr ▸ mul_lt_mul_of_pos_left hρ.1 hc,
          mul_lt_mul_of_pos_left hρ.2 hc⟩ ?_
        rw [he', h.apply_one_polar ⟨hr₂0.le.trans hρ.1.le, hρ.2.le⟩]
      · intro h' ρ hρ he'
        have hρc : ρ / c ∈ Ioo r₂ z.radius :=
          ⟨(div_lt_div_iff_of_pos_right hc).2 hρ.1, (div_lt_iff₀' hc).2 hρ.2⟩
        rw [show ρ = c * (ρ / c) from (mul_div_cancel₀ ρ hc.ne').symm,
          ← h.apply_one_polar ⟨hr₂0.le.trans hρc.1.le, hρc.2.le⟩] at he'
        exact h' _ hρc ((ψ.diffeo 1).injective he')
    have himg : K.trace ∩ z.slitRegion α r' (c * z.radius) =
        ψ.toFun 1 '' (K'.trace ∩ z.slitRegion α r₂ z.radius) := by
      ext y
      constructor
      · rintro ⟨hy, hys⟩
        have hyr : ψ.toFun 1 (ψ.invFun 1 y) ∈ z.openRing r' (c * z.radius) := by
          rw [ψ.right_inv]
          exact ⟨hys.1, hys.2.1⟩
        have hx := (hringiff _).1 hyr
        refine ⟨ψ.invFun 1 y, ⟨(htr _ hx).1 ?_, (hslit _ hx).1 ?_⟩, ψ.right_inv 1 y⟩ <;>
          rw [ψ.right_inv] <;> assumption
      · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
        have hxr : x ∈ z.openRing r₂ z.radius := ⟨hxs.1, hxs.2.1⟩
        exact ⟨(htr x hxr).2 hx, (hslit x hxr).2 hxs⟩
    rw [himg]
    exact hK'.connected.image _ (ψ.contMDiff 1).continuous.continuousOn

end Model.IsShrinking

end DefectTQFT.FRS

end
