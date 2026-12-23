import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Faces.Drawing
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.LabelledRegions
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.RegionFaces

/-!
# The regions of the drawing on the dual sphere as faces of the trace

A region of the drawing on the dual sphere, with the open sectors of the discs at its corners, is
pulled back by the map to a face of the trace. The faces cover the trace, meet only in the sphere in
the source and hold the strips of their corners. So some periodic type is uniform on no region when
the components off the sphere in the source are simply connected.

## Main definitions

* `Canon.SpherePair.Gluing.GoodLevels.Drawing.regionFace`

## Main results

* `Canon.SpherePair.Gluing.GoodLevels.Drawing.exists_periodic_type_not_uniform_region`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SpherePair.Gluing.GoodLevels.Drawing

open PropertyR (mirror)
open GordonLuecke (windingPoint exp_mul_windingPoint_zpow windingLabel windingLabel_eq)

variable {S : Gluing} {L : S.GoodLevels} (D : L.Drawing)

/-- The face of the trace over a region: what the map sends to the closure of the region extended
by the open sectors of the discs at its corners. -/
def regionFace (x : range D.dualDraw.sector) : Set S.source.carrier :=
  (coreCircle S.tube)ᶜ ∩ S.map ⁻¹' ((fun y => L.dualLevel.collar (y, 0)) ''
    closure (D.dualDraw.extendedSector x.2.choose))

theorem mirror_real_mul (b : Bool) (r : ℝ) (z : ℂ) : mirror b (r * z) = r * mirror b z := by
  cases b <;> simp

/-- The point over a nonzero point of a disc of the dual level. -/
theorem exists_map_eq_chart (i : ZMod L.dualLevel.points.card) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2)
    (θ : ℝ) :
    S.map (S.tube (Circle.exp (D.dualAngle i.val) * Circle.exp θ ^ S.framing,
      ((r / 2 : ℝ) : ℂ) * Circle.exp θ)) =
      L.dualLevel.collar (D.dualDraw.chart i (mirror (D.dualSide i) ((r : ℂ) * Circle.exp θ)), 0)
          := by
  have hball : ((r : ℂ) * Circle.exp θ) ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, mul_one]
    exact hr.2
  rw [D.collar_dualDraw i _ hball, S.map_tube_exp _ _ (half_pos hr.1), zpow_neg,
    mul_inv_cancel_right]
  congr 2
  push_cast
  ring

theorem map_notMem_coreCircle {p : S.source.carrier} (hp : p ∉ coreCircle S.tube) :
    S.map p ∉ coreCircle S.dualTube :=
  S.image_map.subset (mem_image_of_mem S.map hp)

/-- Between the rays of a disc of the dual level lies no zero. -/
theorem disjoint_innerWedge_dualZeros
    (e : GraphDart (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card)) :
    Disjoint (D.dualDraw.chart (D.dualDraw.base e) '' D.dualDraw.innerWedge e) L.dualZeros := by
  rw [disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ ⟨x, hx, hx0, hmap⟩
  rw [D.base_dualDraw] at hmap
  have hball := D.dualDraw.innerWedge_subset_ball e hw
  set z := mirror (D.dualSide e.1) w
  have hnorm : ‖z‖ = ‖w‖ := by
    simp only [z]; cases D.dualSide e.1 <;> simp
  have hwz : w = mirror (D.dualSide e.1) ((‖z‖ : ℂ) * Circle.exp (Complex.arg z)) := by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I, PropertyR.mirror_mirror]
  have hpos : 0 < ‖z‖ := by
    rw [hnorm, norm_pos_iff]
    exact fun h => D.dualDraw.innerWedge_ne_ray rfl hw (r := 0) le_rfl (by simp [h])
  have hr : ‖z‖ ∈ Ioo (0 : ℝ) 2 := ⟨hpos, hnorm ▸ mem_ball_zero_iff.1 hball⟩
  rw [hwz, ← D.exists_map_eq_chart e.1 hr] at hmap
  obtain rfl := S.injOn_map hx (S.tube_notMem_coreCircle _ _ (half_pos hpos)) hmap
  have hu := (L.level.tube_mem_iff _ _ (by
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (half_pos hpos).le]
    linarith [hr.2])).1 hx0
  obtain ⟨j, hj⟩ := D.knot_lift.exists_windingPoint_eq S.framing_ne_zero (D.dualAngle e.1.val) hu
  refine D.dualDraw.innerWedge_ne_ray (e := (e.1, (j : ZMod _))) (d := e) ?_ hw hpos.le ?_
  · rw [D.base_dualDraw, D.base_dualDraw]
  · rw [D.point_dualDraw]
    conv_lhs => rw [hwz, mirror_real_mul, ← hj]
    congr 3
    exact (D.knot_lift.windingPoint_eq_iff S.framing_ne_zero _).2 (by simp)

/-- The spoked graph lies over the centres and the zeros. -/
theorem collar_mem_of_mem_spoked {y : Sphere2} (hy : y ∈ D.dualDraw.spoked) :
    L.dualLevel.collar (y, 0) ∈ coreCircle S.dualTube ∨ y ∈ L.dualZeros := by
  rcases hy with h | h
  · obtain ⟨e, _, ⟨r, hr, rfl⟩, rfl⟩ := mem_iUnion.1 h
    simp only [D.base_dualDraw, D.point_dualDraw, ← mirror_real_mul]
    rcases hr.1.eq_or_lt with rfl | hr0
    · left
      rw [D.collar_dualDraw _ _ (by simp)]
      exact ⟨Circle.exp (D.dualAngle e.1.val), by simp⟩
    · right
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective
        (windingPoint D.knotAngle S.framing (D.dualAngle e.1.val) e.2.val)
      refine ⟨_, S.tube_notMem_coreCircle
        (Circle.exp (D.dualAngle e.1.val) * Circle.exp θ ^ S.framing) (Circle.exp θ)
        (half_pos hr0), (L.level.tube_mem_iff _ _ ?_).2 ?_, ?_⟩
      · rw [norm_mul, Circle.norm_coe, Complex.norm_real, mul_one,
          Real.norm_of_nonneg (half_pos hr0).le]
        linarith [hr.2]
      · rw [hθ, exp_mul_windingPoint_zpow _ S.framing_ne_zero]
        exact D.knot_lift.mem _
      · rw [← hθ]
        exact D.exists_map_eq_chart e.1 ⟨hr0, by linarith [hr.2]⟩ θ
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
    exact Or.inr ⟨_, D.arc_notMem (D.pair e) t ht,
      (L.level.side_eq_zero_iff _).2 (mem_range_self _), D.map_arc e t ht⟩

/-- A point of the strip of a corner, read in its disc, is in the open sector of that corner. -/
theorem mirror_mem_innerWedge
    (d : GraphDart (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card))
    {s : ℝ} (hs : s ∈ D.cornerGap (windingLabel _ _ d.2)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    mirror (D.dualSide d.1) ((r : ℂ) * Circle.exp (D.cornerAngle d s)) ∈
      D.dualDraw.innerWedge (D.dualMap.after.symm d) := by
  set a := D.knotAngle
  set c := D.dualAngle d.1.val
  set j : ℤ := (d.2.val : ℤ) with hj
  set l : ℤ := ((windingLabel _ _ d.2).val : ℤ) with hl
  have hn : (S.framing : ℝ) ≠ 0 := Int.cast_ne_zero.2 S.framing_ne_zero
  have hN : (0 : ℝ) < S.framing.natAbs := Nat.cast_pos.2 (Int.natAbs_pos.2 S.framing_ne_zero)
  obtain ⟨t, ht⟩ : ∃ t : ℤ, j = l + t * L.level.points.card := by
    have : ((j : ℤ) : ZMod L.level.points.card) = (l : ℤ) := by
      simp only [j, l, windingLabel_eq]
      simp
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this.symm
    exact ⟨t, by linarith [mul_comm (L.level.points.card : ℤ) t]⟩
  have hA : a j = a l + t * (2 * π) ∧ a (j + 1) = a (l + 1) + t * (2 * π) := by
    rw [ht, show l + t * (L.level.points.card : ℤ) + 1 = l + 1 + t * L.level.points.card by ring]
    exact ⟨D.knot_lift.add_mul_card _ _, D.knot_lift.add_mul_card _ _⟩
  have hang : D.cornerAngle d s = (a j + (s - a l) - c) / S.framing := by
    rw [cornerAngle]
    ring
  have hwp : ∀ k : ZMod (S.framing.natAbs * L.level.points.card), ∀ i : ℤ, (i : ZMod _) = k →
      windingPoint a S.framing c k.val = windingPoint a S.framing c i := fun k i hi =>
    (D.knot_lift.windingPoint_eq_iff S.framing_ne_zero c).2 (by simp [hi])
  -- mirrored, the positions run with the slope of the sign of the vertex
  set κ : ℝ := (if D.dualSign d.1 then 1 else -1) / S.framing.natAbs with hκ
  have hmir : ∀ x : ℝ, mirror (D.dualSide d.1) (Circle.exp (x / S.framing) : ℂ) =
      (Circle.exp (κ * x) : ℂ) := fun x => by
    have hsn : (S.framing : ℝ) = if decide (0 < S.framing) then (S.framing.natAbs : ℝ) else
        -S.framing.natAbs := by
      rcases S.framing_ne_zero.lt_or_gt with h | h
      · simp only [h.not_gt, decide_false, Bool.false_eq_true, if_false]
        rw [← Int.cast_natCast, ← Int.cast_neg]
        exact congrArg _ (by omega)
      · simp only [h, decide_true, if_true]
        rw [← Int.cast_natCast]
        exact congrArg _ (by omega)
    rw [hκ, dualSign, hsn]
    generalize decide (0 < S.framing) = b
    cases D.dualSide d.1 <;> cases b <;>
      simp [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, div_neg, neg_div,
        neg_mul, inv_mul_eq_div, -Circle.coe_exp]
  have hexp : ∀ x y : ℝ, Complex.exp ((x : ℂ) * Complex.I) * (Circle.exp y : ℂ) =
      (Circle.exp (x + y) : ℂ) := fun x y => by
    rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp x]
  -- the neighbours of the corner, and the turn from the dart before it
  obtain ⟨k, δ, hδ, hk, hrot, hturn⟩ : ∃ (k : ℤ) (δ : ℝ),
      δ ∈ Ioo 0 ((a (l + 1) - a l) / S.framing.natAbs) ∧
      D.dualMap.after.symm d = (d.1, (k : ZMod _)) ∧
      mirror (D.dualSide d.1) (windingPoint a S.framing c
          (((D.dualDraw.rotation (d.1, (k : ZMod _))).2).val : ℕ) : ℂ) =
        Complex.exp ((((a (l + 1) - a l) / S.framing.natAbs : ℝ) : ℂ) * Complex.I) *
          mirror (D.dualSide d.1) (windingPoint a S.framing c k : ℂ) ∧
      mirror (D.dualSide d.1) (Circle.exp (D.cornerAngle d s) : ℂ) =
        Complex.exp ((δ : ℂ) * Complex.I) *
          mirror (D.dualSide d.1) (windingPoint a S.framing c k : ℂ) := by
    have hrot' : ∀ e, D.dualDraw.rotation e =
        (e.1, if D.dualSign e.1 then e.2 + 1 else e.2 - 1) := D.rotation_dualDraw
    simp only [hrot']
    rcases Bool.eq_false_or_eq_true (D.dualSign d.1) with hb | hb
    · refine ⟨j, (s - a l) / S.framing.natAbs,
        ⟨div_pos (sub_pos.2 hs.1) hN, (div_lt_div_iff_of_pos_right hN).2 (by linarith [hs.2])⟩,
        ?_, ?_, ?_⟩
      · rw [Equiv.symm_apply_eq]
        simp [LabelledGraph.after, hb, j]
      · rw [hb, if_pos rfl, hwp _ (j + 1) (by push_cast; rfl), windingPoint, windingPoint, hmir,
          hmir, hexp, hA.1, hA.2, hκ, hb, if_pos rfl]
        congr 2
        field_simp
        ring
      · rw [hang, windingPoint, hmir, hmir, hexp, hA.1, hκ, hb, if_pos rfl]
        congr 2
        field_simp
        ring
    · refine ⟨j + 1, (a (l + 1) - s) / S.framing.natAbs,
        ⟨div_pos (sub_pos.2 hs.2) hN, (div_lt_div_iff_of_pos_right hN).2 (by linarith [hs.1])⟩,
        ?_, ?_, ?_⟩
      · rw [Equiv.symm_apply_eq]
        simp [LabelledGraph.after, hb, j]
      · rw [hb, if_neg Bool.false_ne_true, hwp _ j (by push_cast; ring), windingPoint, windingPoint,
          hmir, hmir, hexp, hA.1, hA.2, hκ, hb, if_neg Bool.false_ne_true]
        congr 2
        field_simp
        ring
      · rw [hang, windingPoint, hmir, hmir, hexp, hA.1, hA.2, hκ, hb, if_neg Bool.false_ne_true]
        congr 2
        field_simp
        ring
  have hgap : D.dualDraw.gap (d.1, (k : ZMod _)) = (a (l + 1) - a l) / S.framing.natAbs := by
    have h1 := D.dualDraw.point_rotation (d.1, (k : ZMod _))
    rw [D.point_dualDraw, D.point_dualDraw,
      show (D.dualDraw.rotation (d.1, (k : ZMod _))).1 = d.1 by rw [D.rotation_dualDraw]] at h1
    rw [hrot, ← hwp (k : ZMod _) k rfl] at h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_right_cancel₀ (fun h => by simp at h) h1)
    have hI := D.dualDraw.gap_mem (d.1, (k : ZMod _))
    have hlen : (a (l + 1) - a l) / S.framing.natAbs ∈ Ioc (0 : ℝ) (2 * π) := by
      refine ⟨div_pos (sub_pos.2 (D.knot_lift.strictMono (lt_add_one _))) hN, ?_⟩
      rw [div_le_iff₀ hN]
      nlinarith [D.knot_lift.succ_le_add_two_pi l, Real.pi_pos,
        (show (1 : ℝ) ≤ S.framing.natAbs from Nat.one_le_cast.2 (Int.natAbs_pos.2
            S.framing_ne_zero))]
    generalize (a (l + 1) - a l) / (S.framing.natAbs : ℝ) = len at hm hlen ⊢
    have hm' : D.dualDraw.gap (d.1, (k : ZMod _)) =
        len - m * (2 * π) := by
      have := congrArg Complex.im hm
      simp at this
      linarith
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 <| by
      have : |(m : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [hI.1, hI.2, hlen.1, hlen.2, Real.pi_pos]
      exact_mod_cast this
    simp [hm', hm0]
  rw [hk, mirror_real_mul, hturn]
  refine ⟨(r, δ), ⟨hr, hgap ▸ hδ⟩, ?_⟩
  simp only [D.point_dualDraw]
  rw [hwp _ k rfl]

theorem extendedSector_congr {d e : GraphDart (ZMod L.dualLevel.points.card)
    (S.framing.natAbs * L.level.points.card)} (h : D.dualDraw.sector d = D.dualDraw.sector e) :
    D.dualDraw.extendedSector d = D.dualDraw.extendedSector e := by
  simp only [PropertyR.SphereGraph.extendedSector, h]

open Classical in
/-- **Some periodic type is uniform on no region.** If the regions of characteristic one of the
drawing on the dual level have connected complement and at least two corners, then some periodic
type is uniform on no region. -/
theorem exists_periodic_type_not_uniform_region (hsc : L.level.HasSimplyConnectedSides)
    [Fintype (range D.dualDraw.sector)]
    (R : D.dualMap.Regions Finset.univ (range D.dualDraw.sector))
    (hR : R.region = D.dualDraw.cornerRegion D.dualMap)
    (hcompl : ∀ x, R.euler x = 1 → IsPreconnected (x : Set Sphere2)ᶜ)
    (htwo : ∀ x, R.euler x = 1 → ∃ d d', d ≠ d' ∧ R.region d = x ∧ R.region d' = x) :
    ∃ τ, Function.Periodic τ D.paired.shift ∧ ∀ x, ¬ R.Uniform τ x := by
  have hbase : Function.Surjective D.dualDraw.base := fun v => ⟨(v, 0), D.base_dualDraw _⟩
  have hcol : IsOpenEmbedding L.dualLevel.collar := L.dualLevel.collar_isOpenEmbedding
  have hrep : ∀ x : range D.dualDraw.sector,
      D.dualDraw.sector x.2.choose = (x : Set Sphere2) := fun x => x.2.choose_spec
  have hpoint : ∀ d, ∀ s ∈ D.cornerGap (windingLabel _ _ d.2), ∀ r ∈ Ioo (0 : ℝ) 1,
      ∃ y ∈ D.dualDraw.chart (D.dualDraw.base (D.dualMap.after.symm d)) ''
        D.dualDraw.innerWedge (D.dualMap.after.symm d),
        S.map (S.tube (Circle.exp s, (r : ℂ) * Circle.exp (D.cornerAngle d s))) =
          L.dualLevel.collar (y, 0) := by
    intro d s hs r hr
    have hr2 : 2 * r ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hd : D.dualDraw.base (D.dualMap.after.symm d) = d.1 := by
      rw [D.base_dualDraw]
      cases D.dualMap.sign d.1 <;> simp [LabelledGraph.after]
    rw [hd]
    refine ⟨_, mem_image_of_mem _ (D.mirror_mem_innerWedge d hs hr2), ?_⟩
    have := D.exists_map_eq_chart d.1 hr2 (D.cornerAngle d s)
    rw [mul_div_cancel_left₀ r two_ne_zero, mul_comm (Circle.exp (D.dualAngle _)),
      D.exp_cornerAngle] at this
    exact this
  have hfaceof : ∀ d, D.dualDraw.sector (D.dualMap.after.symm d) =
      D.dualDraw.sector (R.region d).2.choose := fun d => by
    rw [hrep, hR]
    rfl
  refine D.exists_periodic_type_not_uniform hsc R D.regionFace (fun x => ?_) (fun x => ?_)
    (fun p hp => ?_) (fun x x' hxx' => ?_) (fun d s hs r hr => ?_) (fun x hx => ?_) htwo
  · rintro p ⟨hp, y, -, hy⟩
    exact ⟨hp, (L.dualLevel.side_eq_zero_iff _).2 ⟨y, hy⟩⟩
  · have hc : IsClosed ((fun y => L.dualLevel.collar (y, 0)) ''
        closure (D.dualDraw.extendedSector x.2.choose)) :=
      (isClosed_closure.isCompact.image (hcol.continuous.comp (by fun_prop))).isClosed
    have : (D.regionFace x ∪ coreCircle S.tube)ᶜ = (coreCircle S.tube)ᶜ ∩
        S.map ⁻¹' ((fun y => L.dualLevel.collar (y, 0)) ''
          closure (D.dualDraw.extendedSector x.2.choose))ᶜ := by
      ext p
      simp only [regionFace, mem_compl_iff, mem_union, mem_inter_iff, mem_preimage]
      tauto
    rw [← isOpen_compl_iff, this]
    exact S.contMDiffOn_map.continuousOn.isOpen_inter_preimage S.isOpen_compl_coreCircle
      hc.isOpen_compl
  · obtain ⟨hp, h0⟩ := hp
    obtain ⟨y, hy⟩ := (L.dualLevel.side_eq_zero_iff _).1 h0
    obtain ⟨d, hd⟩ := D.dualDraw.exists_mem_closure_extendedSector hbase y
    refine mem_iUnion.2 ⟨⟨_, mem_range_self d⟩, hp, y, ?_, hy⟩
    rwa [D.extendedSector_congr (hrep ⟨_, mem_range_self d⟩)]
  · rintro p ⟨⟨hp, y, hy, hyp⟩, -, y', hy', hyp'⟩
    obtain rfl : y' = y := congrArg Prod.fst (hcol.injective (hyp'.trans hyp.symm))
    rcases D.collar_mem_of_mem_spoked (D.dualDraw.closure_extendedSector_inter_subset hbase
      (fun h => hxx' (Subtype.ext (by rw [← hrep x, ← hrep x', h]))) ⟨hy, hy'⟩) with h | h
    · exact absurd (hyp ▸ h) (map_notMem_coreCircle hp)
    · obtain ⟨q, hq, hq0, hqy⟩ := h
      rwa [← S.injOn_map hq hp (hqy.trans hyp)]
  · obtain ⟨y, hy, hyp⟩ := hpoint d s hs r hr
    exact ⟨S.tube_notMem_coreCircle _ _ hr.1, y, subset_closure
      (D.dualDraw.chart_innerWedge_subset_extendedSector (hfaceof d) hy), hyp.symm⟩
  · obtain ⟨A, hA, hAsub, hAw⟩ := D.dualDraw.exists_joining (d := x.2.choose)
      ((hrep x).symm ▸ hcompl x hx) D.isClosed_dualCircles fun e => D.disjoint_innerWedge_dualZeros
          e
    have hrange : (fun y => L.dualLevel.collar (y, 0)) '' A ⊆
        range ((coreCircle S.tube)ᶜ.domRestrict S.map) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [range_domRestrict, S.image_map]
      rintro ⟨z, hz⟩
      have hzp : z ∈ L.dualLevel.points :=
        (L.dualLevel.tube_mem_iff z 0 (by simp)).1
          ((L.dualLevel.side_eq_zero_iff _).2 ⟨y, hz.symm⟩)
      obtain ⟨i, hi⟩ := D.dual_lift.range_exp.symm.subset hzp
      have hiv : Circle.exp (D.dualAngle (i : ZMod L.dualLevel.points.card).val) = z := by
        rw [← hi]; exact D.dual_lift.exp_eq_iff.2 (by simp)
      have hy' : y = D.dualDraw.chart (i : ZMod L.dualLevel.points.card) 0 := by
        have := D.collar_dualDraw (i : ZMod L.dualLevel.points.card) 0 (by simp)
        rw [map_zero, zero_div, hiv] at this
        exact congrArg Prod.fst (hcol.injective (hz.symm.trans this.symm) :
          ((y, 0) : Sphere2 × ℝ) = (D.dualDraw.chart (i : ZMod L.dualLevel.points.card) 0, 0))
      have hsp : y ∈ D.dualDraw.spoked := Or.inl <| mem_iUnion.2
        ⟨((i : ZMod L.dualLevel.points.card), 0), 0,
          ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, by rw [D.base_dualDraw]; exact hy'.symm⟩
      rcases (hAsub hy).1 with h | h
      · exact connectedComponentIn_subset _ _ h (Or.inl (mem_iUnion.2 ⟨_, 0, by simp, hy'.symm⟩))
      · obtain ⟨e, -, he⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (D.dualDraw.disjoint_innerWedge_spoked e) he hsp
    refine ⟨(coreCircle S.tube)ᶜ ∩ S.map ⁻¹' ((fun y => L.dualLevel.collar (y, 0)) '' A), ?_, ?_,
      fun d hd => ?_⟩
    · have himg : IsPreconnected ((fun y => L.dualLevel.collar (y, 0)) '' A) :=
        hA.image _ (hcol.continuous.comp (by fun_prop)).continuousOn
      have hpre : IsPreconnected ((coreCircle S.tube)ᶜ.domRestrict S.map ⁻¹'
          ((fun y => L.dualLevel.collar (y, 0)) '' A)) := by
        rw [← S.isOpenEmbedding_map.isInducing.isPreconnected_image,
          image_preimage_eq_of_subset hrange]
        exact himg
      rw [← Subtype.image_preimage_coe]
      exact hpre.image _ continuous_subtype_val.continuousOn
    · rintro p ⟨hp, y, hy, hyp⟩
      exact ⟨⟨hp, y, subset_closure (hAsub hy).1, hyp⟩,
        fun h0 => (hAsub hy).2 ⟨p, hp, h0, hyp.symm⟩⟩
    · obtain ⟨s, hs⟩ : (D.cornerGap (windingLabel _ _ d.2)).Nonempty :=
        nonempty_Ioo.2 (D.knot_lift.strictMono (lt_add_one _))
      refine ⟨s, hs, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      obtain ⟨y, hy, hyp⟩ := hpoint d s hs (1 / 2) ⟨by norm_num, by norm_num⟩
      exact ⟨S.tube_notMem_coreCircle _ _ (by norm_num), y,
        hAw _ ((hfaceof d).trans (by rw [hd])) hy, hyp.symm⟩

end Canon.SpherePair.Gluing.GoodLevels.Drawing
