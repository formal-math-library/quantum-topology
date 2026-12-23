/-
The maps back to the box models read images of hairpins as hairpins.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackReadOnto
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLinkUnique

/-!
# The images of hairpins and of their planes are read in the hairpins and in their planes

A point of the plane of a hairpin near the hairpin is read in the body of its constituent, or over
the arm by the edge, in that plane again, at the same distance across.  The images of half an edge
and the readings of `Clasper.ModelBridge.endRead_edgeMap` give the laws of reading.

## Main results

* `Clasper.ModelBridge.readsIn_hairpin`: images of hairpins are read in hairpins.
* `Clasper.ModelBridge.eventually_readsIn_framingPlane`: near them, images of framing planes are
  read in framing planes.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent hairpin framingPlane hairpinProfile joint edgeTurn joinMap slab
  edgeRegion profile_eq_one profile_le_one neg_three_half_le_of_mem half_le_profile)

/-- The reading of a point of the plane of a hairpin at a constituent: beyond `103/50` it is on
the arm, before it is in the body and goes to the point at the same distance across of some
position with the same profile. -/
def IsReadPlane (k : Constituent) (p : V) : Prop :=
  (103 / 50 ≤ (kindMap k p).2.re → 0 ≤ p 0) ∧
    ((kindMap k p).2.re < 103 / 50 → kindMap k p ∈ backBody k ∧
      ∃ g ∈ Icc (-3 : ℝ) 6, kindBack k (kindMap k p) = planePoint g (p 1) ∧
        hairpinProfile g = hairpinProfile (p 0) ∧ 1 / 4 ≤ g ^ 2 + (p 1) ^ 2)

/-- The bodies commute with the turns of the slots. -/
theorem slotRot_mem_backBody (k : Constituent) (j : Fin k.numEnds) {z : ℝ × ℂ}
    (hz : z ∈ backBody k) (hd : slotRot (endSlotOf k j) z ∈ starDomain k) :
    slotRot (endSlotOf k j) z ∈ backBody k := by
  by_cases hk : k = .node
  · subst hk
    refine ⟨hd, fun i _ => ?_⟩
    have e : (slotRotInv i (slotRot (endSlotOf .node j) z)).2.re =
        (slotRotInv (i - endSlotOf .node j) z).2.re := by
      rw [← reach_axial_eq, starBack_slotRot, axial_nodeTurn, reach_axial_eq]
    rw [e]
    exact hz.2 _ (Or.inl rfl)
  · rwa [endSlotOf_eq_zero hk, slotRot_zero]

theorem kindBack_slotRot (k : Constituent) (j : Fin k.numEnds) (z : ℝ × ℂ) :
    kindBack k (slotRot (endSlotOf k j) z) = k.turn j (kindBack k z) := by
  cases k
  · exact nodeBack_slotRot _ z
  all_goals
    rw [endSlotOf_eq_zero (by decide), slotRot_zero, Canon.ClasperModels.turn_eq_self (by decide)]

/-- At a constituent the plane of a hairpin stays short of `851/400` along its slot. -/
theorem kindMap_plane_re_le (k : Constituent) {p : V} (hp : p ∈ framingPlane)
    (hk : p ∈ kindNhd k) : (kindMap k p).2.re ≤ 851 / 400 := by
  obtain ⟨⟨⟨-, h6⟩, ⟨-, hb⟩, -⟩, h2, -⟩ := hp
  have harm : IsArmMap (kindMap k) := by
    cases k
    exacts [isArmMap_nodeMap, isArmMap_endMap, isArmMap_endMap]
  rcases le_or_gt (5 / 2) (p 0) with h | h
  · rw [harm.2 _ h (by linarith) (by linarith)]
    show 419 / 200 + p 0 / 200 ≤ 851 / 400
    linarith
  cases k
  · exact ((nodeMap_re_bounds hk).2 (by linarith)).le.trans (by norm_num)
  all_goals
    show (endMap p).2.re ≤ _
    have e : (endMap p).2.re = endU (p 0) := by simp [endMap, endStages]
    rw [e]
    refine le_trans ?_ (by norm_num : (419 / 200 + (4 : ℝ) / 200) ≤ 851 / 400)
    rw [← endU_eq_line (by norm_num : (8 : ℝ) / 5 ≤ 4)]
    exact strictMono_endU.monotone (by linarith)

theorem planePoint_mem_slab {a b : ℝ} (h : -3 ≤ a) (h' : a ≤ 6) (hb : |b| ≤ 2) :
    planePoint a b ∈ slab := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [planePoint] <;>
    linarith [(abs_le.1 hb).1, (abs_le.1 hb).2]

theorem planePoint_mem_framingPlane {a b : ℝ} (h : -3 ≤ a) (h' : a ≤ 6) (hb : |b| ≤ 2)
    (hd : 1 / 4 ≤ a ^ 2 + b ^ 2) : planePoint a b ∈ framingPlane :=
  ⟨planePoint_mem_slab h h' hb, by simp [planePoint], by simpa [planePoint] using hd⟩

theorem abs_le_one_of_mem {r : V} (hr : r ∈ hairpin) : |r 1| ≤ 1 := by
  rw [← Real.sqrt_sq_eq_abs, hr.2.1, Real.sqrt_le_one]
  exact profile_le_one _

theorem hairpin_subset_framingPlane : hairpin ⊆ framingPlane := fun r hr => by
  have h32 := neg_three_half_le_of_mem hr
  rw [← planePoint_eq_of_mem hr]
  refine planePoint_mem_framingPlane (by linarith) hr.1
    (by linarith [abs_le_one_of_mem hr]) ?_
  rcases le_or_gt (-9 / 10) (r 0) with h | h
  · rw [hr.2.1]
    nlinarith [half_le_profile (show (-1 : ℝ) ≤ r 0 by linarith), sq_nonneg (r 0)]
  · nlinarith [sq_nonneg (r 1)]

/-- The framing plane lies in the region of each constituent, turned or not. -/
theorem mem_kindNhd_of_mem_framingPlane (k : Constituent) {r : V} (hr : r ∈ framingPlane) :
    r ∈ kindNhd k := by
  refine region_subset_kindNhd k ?_
  cases k
  · exact mem_iUnion.2 ⟨0, r, hr.1, by ext i; simp [Canon.Clasper.nodeTurn]⟩
  exacts [Canon.Clasper.framingPlane_subset_leafRegion hr, hr.1]

theorem turn_mem_region_of_mem_framingPlane (k : Constituent) (j : Fin k.numEnds) {r : V}
    (hr : r ∈ framingPlane) : k.turn j r ∈ k.region :=
  turn_image_subset_region j Canon.Clasper.framingPlane_subset_leafRegion (mem_image_of_mem _ hr)

theorem edgeRun_six : edgeRun 6 = 217 / 50 := by
  rw [edgeRun, edgeU_eq_outer (by norm_num), armRun_eq_line (by norm_num)]
  norm_num

/-- The reparametrisation keeps the profile and stays in the box. -/
theorem edgeRun_props {a : ℝ} (h : -2 ≤ a) (h' : a ≤ 6) :
    -2 ≤ edgeRun a ∧ edgeRun a ≤ 6 ∧ hairpinProfile (edgeRun a) = hairpinProfile a ∧
      (edgeRun a = a ∨ 2 < edgeRun a) := by
  have h6 := strictMono_edgeRun.monotone h'
  rw [edgeRun_six] at h6
  rcases le_or_gt a 2 with h2 | h2
  · rw [edgeRun_eq_self h2]
    exact ⟨h, h', rfl, Or.inl rfl⟩
  · have h3 := strictMono_edgeRun h2
    rw [edgeRun_eq_self le_rfl] at h3
    exact ⟨by linarith, by linarith, by rw [profile_eq_one (by linarith),
      profile_eq_one (by linarith)], Or.inr h3⟩

/-- Where a point of the edge's plane is read by the edge. -/
theorem readsIn_edge (k : Constituent) (j : Fin k.numEnds) (d : Bool → Constituent × Bool)
    (β : Bool) {S : Set V} {r : V} (h0 : -2 ≤ r 0) (h0' : r 0 ≤ 6) (h1 : |r 1| ≤ 8 / 5)
    (h2 : r 2 = 0) (hS : planePoint (edgeRun (r 0)) (twistSign (d false).2 * r 1) ∈ S) :
    backModel.ReadsIn k j d β S (slotRot (endSlotOf k j) (endFlip β (backModel.twist d)
      (edgeMap (backModel.twist d) (edgeTurn β r)))) := by
  refine Or.inr ⟨_, endFlip_mem_stdOverlap _ _ (edgeMap_mem _ ?_), rfl, _, hS, ?_⟩
  · show |edgeTurn β r 0| < 61 / 10
    cases β <;> simp [edgeTurn, abs_lt] <;> constructor <;> linarith
  · exact (endRead_edgeMap β _ _ _ _ h0 (by linarith) h1 h2).symm

/-- Where a point of the constituent's plane is read, at the body or by the edge. -/
theorem readsIn_kind (k : Constituent) (j : Fin k.numEnds) (d : Bool → Constituent × Bool)
    (β : Bool) (hd : (d β).1 = k) {S : Set V} {r : V} (hr : r ∈ framingPlane)
    (hk : IsReadPlane k r) (h1 : |r 1| ≤ 8 / 5)
    (hS : ∀ g ∈ Icc (-3 : ℝ) 6, hairpinProfile g = hairpinProfile (r 0) →
      1 / 4 ≤ g ^ 2 + (r 1) ^ 2 → planePoint g (r 1) ∈ S)
    (hT : ∀ g ∈ Icc (-1 / 2 : ℝ) 6, 1 / 4 ≤ g ^ 2 → 0 ≤ r 0 → ∀ b, |b| = |r 1| →
      planePoint g b ∈ S) :
    backModel.ReadsIn k j d β S (kindMap k (k.turn j r)) := by
  have hdom := mapsTo_kindMap k (region_subset_kindNhd k
    (turn_mem_region_of_mem_framingPlane k j hr))
  have hk0 := mem_kindNhd_of_mem_framingPlane k hr
  rw [kindMap_turn] at hdom ⊢
  set z := kindMap k r with hz
  rcases lt_or_ge z.2.re (103 / 50) with hu | hu
  · obtain ⟨hb, g, hg, he, hp, hq⟩ := hk.2 hu
    refine Or.inl ⟨slotRot_mem_backBody k j hb hdom, _, hS g hg hp hq, ?_⟩
    show _ = kindBack k _
    rw [kindBack_slotRot, he]
  · have ha := hk.1 hu
    have hu' : z.2.re ≤ 851 / 400 := kindMap_plane_re_le k hr hk0
    obtain ⟨-, h2, -⟩ := hr
    have hp : r = planePoint (r 0) (r 1) := by ext i; fin_cases i <;> simp [planePoint, h2]
    have hform : z = armForm k z.2.re (squeeze (r 1)) := by
      have key : ∀ {k : Constituent} {u y : ℝ}, kindMap k r = armForm k u y →
          kindMap k r = armForm k (kindMap k r).2.re y := fun h => by
        conv_rhs => rw [h]
        simpa [armForm] using h
      refine key (u := (kindMap k r).2.re) ?_
      cases k
      · have e := nodeMap_plane_armForm ha (b := r 1) (by linarith [(abs_le.1 h1).2])
        rw [← hp] at e
        exact key e
      · have e := endMap_plane_armForm (k := .leaf) (by decide) (a := r 0) (b := r 1)
          (by linarith)
        rw [← hp] at e
        exact key e
      · have e := endMap_plane_armForm (k := .diskLeaf) (by decide) (a := r 0) (b := r 1)
          (by linarith)
        rw [← hp] at e
        exact key e
    have hsq := (abs_squeeze_lt (r 1))
    refine Or.inr ⟨z, ⟨?_, ?_, ?_, ?_⟩, rfl, ?_⟩
    · simpa [slotRot] using abs_fst_lt_of_mem_starDomain hdom
    · linarith
    · linarith
    · rw [hform]
      simp [armForm, abs_mul, breadth]
      linarith
    have hread : ∀ {k'}, k' = k → k' = (if β then (d true).1 else (d false).1) →
        endRead β (d false).1 (d true).1 (d false).2 (d true).2 (armForm k' z.2.re
          (squeeze (r 1))) = edgeTurn β !₂[10 - armRun z.2.re, (if β then
          twistSign (d false).2 * twistSign ((d false).2 == (d true).2) else
          twistSign (d false).2) * r 1, 0] := fun _ e => by
      rw [e, endRead_armForm β _ _ _ _ hu', settle_squeeze h1]
    show endRead β _ _ _ _ z ∈ _
    rw [hform, hread rfl (by cases β <;> simp [hd])]
    have hlo : 4 < armRun z.2.re := four_lt_armRun_iff.2 (by linarith)
    have hhi : armRun z.2.re ≤ 8 := by
      have e : armRun (851 / 400) = 4 + 4 * (851 / 400 - 17 / 10) := armRun_eq_line (by norm_num)
      linarith [strictMono_armRun.monotone hu']
    exact mem_image_of_mem _ (hT _ ⟨by linarith, by linarith⟩ (by nlinarith) ha
      (((if β then twistSign (d false).2 * twistSign ((d false).2 == (d true).2)
        else twistSign (d false).2) : ℝ) * r 1)
      (by cases β <;> cases (d false).2 <;> cases (d true).2 <;> simp [twistSign]))

variable {S : ForthModel} (hS : S.chart = kindMap) (hE : S.edge = edgeMap)
  (hK : ∀ k, ∀ r ∈ hairpin, ∀ᶠ p in 𝓝[framingPlane] r, IsReadPlane k p)

include hS hE hK in
/-- **The images of hairpins are read as hairpins.** -/
theorem readsIn_hairpin (k : Constituent) (j : Fin k.numEnds) (d : Bool → Constituent × Bool)
    (β : Bool) (hd : (d β).1 = k) {p : ℝ × ℂ}
    (hp : p ∈ S.endImage k j β (backModel.twist d) hairpin) :
    backModel.ReadsIn k j d β hairpin p := by
  simp only [ForthModel.endImage, hS, hE] at hp
  rcases hp with ⟨-, ⟨r, hr, rfl⟩, rfl⟩ | ⟨-, ⟨-, ⟨-, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · refine readsIn_kind k j d β hd (hairpin_subset_framingPlane hr)
      ((hK k r hr).self_of_nhdsWithin (hairpin_subset_framingPlane hr))
      (by linarith [abs_le_one_of_mem hr])
      (fun g hg hprof _ => ⟨hg.2, ?_, by simp [planePoint]⟩) fun g hg _ ha b hb => ?_
    · show (planePoint g (r 1) 1) ^ 2 = hairpinProfile (planePoint g (r 1) 0)
      simp [planePoint, hprof, hr.2.1]
    · exact planePoint_mem_hairpin hg.1 hg.2 (hb.trans (abs_eq_one_of_mem hr (by linarith)))
  · have h32 := neg_three_half_le_of_mem hr
    refine readsIn_edge k j d β (by linarith) hr.1 (by linarith [abs_le_one_of_mem hr]) hr.2.2 ?_
    obtain ⟨-, e6, eprof, -⟩ := edgeRun_props (a := r 0) (by linarith) hr.1
    refine ⟨by simpa [planePoint] using e6, ?_, by simp [planePoint]⟩
    show (planePoint _ _ 1) ^ 2 = hairpinProfile (planePoint _ _ 0)
    have : twistSign (d false).2 ^ 2 = 1 := by cases (d false).2 <;> simp [twistSign]
    simp [planePoint, mul_pow, this, eprof, hr.2.1]

include hS hE in
/-- A point of the image of a hairpin comes only from hairpins, among the points of the planes. -/
theorem mem_hairpin_of_image_eq (k : Constituent) (j : Fin k.numEnds) (b tw : Bool) {p : ℝ × ℂ}
    (hp : p ∈ S.endImage k j b tw hairpin) :
    (∀ r ∈ framingPlane, kindMap k (k.turn j r) = p → r ∈ hairpin) ∧
      ∀ r ∈ framingPlane,
        slotRot (endSlotOf k j) (endFlip b tw (edgeMap tw (edgeTurn b r))) = p → r ∈ hairpin := by
  simp only [ForthModel.endImage, hS, hE] at hp
  obtain ⟨s, hs⟩ := kindMap_joined k j b tw
  have hflip : Injective (endFlip b tw) := fun x y h => by
    cases b
    exacts [h, (Function.LeftInverse.injective (g := stdFlip tw) (stdFlip_stdFlip tw)) h]
  have hturn := Canon.Clasper.edgeTurn_injective b
  -- a point of the joint seen on both sides is on the hairpin on both
  have swap : ∀ r ∈ framingPlane, ∀ e ∈ framingPlane, kindMap k (k.turn j r) =
      slotRot (endSlotOf k j) (endFlip b tw (edgeMap tw (edgeTurn b e))) →
      r ∈ joint ∧ e ∈ joint ∧ e = joinMap s r ∧ r = joinMap s e := by
    intro r hr e he h
    obtain ⟨r', hr', hrr⟩ := mem_joint_of_kindMap_eq k j b tw
      (turn_mem_region_of_mem_framingPlane k j hr)
      (edgeTurn_image_subset_edgeRegion b (fun _ h => h.1) (mem_image_of_mem _ he)) h
    obtain rfl : r' = r := Canon.Clasper.nodeTurn_injective _ hrr
    rw [hs r' hr'] at h
    have hm := Clasper.joinMap_mem_joint s hr'
    have e' : edgeTurn b (joinMap s r') = edgeTurn b e :=
      injective_edgeMap tw (hflip (slotRot_injective _ h))
    obtain rfl : joinMap s r' = e := hturn e'
    exact ⟨hr', hm, rfl, (Canon.Clasper.joinMap_joinMap s r').symm⟩
  rcases hp with ⟨-, ⟨r₀, hr₀, rfl⟩, rfl⟩ | ⟨-, ⟨-, ⟨-, ⟨e₀, he₀, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · refine ⟨fun r hr h => ?_, fun e he h => ?_⟩
    · obtain rfl := Canon.Clasper.nodeTurn_injective _ (injOn_kindMap k
        (region_subset_kindNhd k (turn_mem_region_of_mem_framingPlane k j hr))
        (region_subset_kindNhd k (turn_mem_region_of_mem_framingPlane k j
          (hairpin_subset_framingPlane hr₀))) h)
      exact hr₀
    · obtain ⟨hj, -, rfl, -⟩ := swap r₀ (hairpin_subset_framingPlane hr₀) e he h.symm
      exact (joinMap_mem_hairpin s hr₀ hj.1.1).1
  · refine ⟨fun r hr h => ?_, fun e he h => ?_⟩
    · obtain ⟨-, hj, -, rfl⟩ := swap r hr e₀ (hairpin_subset_framingPlane he₀) h
      exact (joinMap_mem_hairpin s he₀ hj.1.1).1
    · obtain rfl := hturn (injective_edgeMap tw (hflip (slotRot_injective _ h)))
      exact he₀

include hS hE hK in
/-- **Near the images of hairpins those of framing planes are read as framing planes.** -/
theorem eventually_readsIn_framingPlane (k : Constituent) (j : Fin k.numEnds)
    (d : Bool → Constituent × Bool) (β : Bool) (hd : (d β).1 = k) {p : ℝ × ℂ}
    (hp : p ∈ S.endImage k j β (backModel.twist d) hairpin) :
    ∀ᶠ p' in 𝓝 p, p' ∈ S.endImage k j β (backModel.twist d) framingPlane →
      backModel.ReadsIn k j d β framingPlane p' := by
  set tw := backModel.twist d
  obtain ⟨hkind, hedge⟩ := mem_hairpin_of_image_eq hS hE k j β tw hp
  -- near a hairpin its plane is read, and keeps its distance from the axis
  obtain ⟨O, hO, hsub, hread⟩ : ∃ O, IsOpen O ∧ hairpin ⊆ O ∧ ∀ r ∈ O, r ∈ framingPlane →
      IsReadPlane k r ∧ |r 1| ≤ 8 / 5 ∧ -2 ≤ r 0 := by
    have h : ∀ r : hairpin, ∃ U, IsOpen U ∧ (r : V) ∈ U ∧
        U ∩ framingPlane ⊆ {p | IsReadPlane k p ∧ |p 1| ≤ 8 / 5 ∧ -2 ≤ p 0} := fun r => by
      refine mem_nhdsWithin.1 (inter_mem (hK k r r.2) (inter_mem ?_ ?_))
      · refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
          ((contDiff_coord 1).continuous.abs.continuousAt.preimage_mem_nhds (gt_mem_nhds
            (show |(r : V) 1| < 8 / 5 by linarith [abs_le_one_of_mem r.2]))) fun p hp => ?_)
        exact le_of_lt (show |p 1| < 8 / 5 from hp)
      · refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
          ((contDiff_coord 0).continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds
            (show -2 < (r : V) 0 by linarith [neg_three_half_le_of_mem r.2]))) fun p hp => ?_)
        exact le_of_lt (show -2 < p 0 from hp)
    choose U hU hr hUs using h
    exact ⟨⋃ r, U r, isOpen_iUnion hU, fun r hr' => mem_iUnion.2 ⟨⟨r, hr'⟩, hr _⟩,
      fun p hp hf => by
        obtain ⟨r, hr'⟩ := mem_iUnion.1 hp
        exact hUs r ⟨hr', hf⟩⟩
  have hcompact : IsCompact (framingPlane \ O) := Canon.Clasper.isCompact_framingPlane.diff hO
  have hc1 : Continuous fun r => kindMap k (k.turn j r) :=
    (contDiff_kindMap k).continuous.comp (continuous_nodeTurn _)
  have hc2 : Continuous fun r => slotRot (endSlotOf k j) (endFlip β tw (edgeMap tw
      (edgeTurn β r))) := by
    obtain ⟨L, hL, -⟩ := Canon.Clasper.exists_edgeTurn_linear β
    have hf : Continuous (endFlip β tw) := by
      cases β
      exacts [continuous_id, continuous_stdFlip tw]
    exact (contDiff_slotRot _).continuous.comp (hf.comp
      ((contDiff_edgeMap tw).continuous.comp (hL ▸ L.continuous)))
  have hclosed := ((hcompact.image hc1).union (hcompact.image hc2)).isClosed
  filter_upwards [hclosed.isOpen_compl.mem_nhds (by
    rintro (⟨r, ⟨hr, hr'⟩, he⟩ | ⟨r, ⟨hr, hr'⟩, he⟩)
    exacts [hr' (hsub (hkind r hr he)), hr' (hsub (hedge r hr he))])] with p' hp' hmem
  simp only [ForthModel.endImage, hS, hE] at hmem
  rcases hmem with ⟨-, ⟨r, hr, rfl⟩, rfl⟩ | ⟨-, ⟨-, ⟨-, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · obtain ⟨h, h1, -⟩ := hread r (by_contra fun h => hp' (Or.inl ⟨r, ⟨hr, h⟩, rfl⟩)) hr
    refine readsIn_kind k j d β hd hr h h1 (fun g hg _ hdist =>
      planePoint_mem_framingPlane hg.1 hg.2 (by linarith) hdist) fun g hg hdist _ b hb =>
        planePoint_mem_framingPlane (by linarith [hg.1]) hg.2 (by linarith)
          (by nlinarith [sq_nonneg b])
  · obtain ⟨-, h1, h0⟩ := hread r (by_contra fun h => hp' (Or.inr ⟨r, ⟨hr, h⟩, rfl⟩)) hr
    refine readsIn_edge k j d β h0 hr.1.1.2 h1 hr.2.1 ?_
    obtain ⟨a1, a2, -, a3⟩ := edgeRun_props h0 hr.1.1.2
    have hb : (twistSign (d false).2 * r 1) ^ 2 = r 1 ^ 2 := by
      cases (d false).2 <;> simp [twistSign]
    have hb' : |twistSign (d false).2 * r 1| = |r 1| := by
      cases (d false).2 <;> simp [twistSign]
    refine planePoint_mem_framingPlane (by linarith) a2 (by linarith) ?_
    rw [hb]
    rcases a3 with e | e
    · rw [e]; exact hr.2.2
    · nlinarith [sq_nonneg (r 1)]

end Clasper.ModelBridge
