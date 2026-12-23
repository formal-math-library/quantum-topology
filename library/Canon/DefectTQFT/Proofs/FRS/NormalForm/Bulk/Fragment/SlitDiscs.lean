/-
The pushed fragments in the discs of the insertions.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SlitLaws

/-!
# The pushed fragments in their discs

A network spliced with the pushed fragments leaves the disc of each insertion along two radii,
that of radius `29 / 10` once, and between the two circles it is planar, connected and misses a
radius.

## Main results

* `DefectTQFT.FRS.Network.IsSlitSplice.exits`: the two radii.
* `DefectTQFT.FRS.Network.IsSlitSplice.cutsCleanly`: the single exit.
-/

open CategoryTheory MonoidalCategory Set Metric Real
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The directions of the two radii. -/
def exitAngle : Fin 2 → ℝ :=
  ![π / 2, arctan 2]

theorem exitAngle_injective : Function.Injective fun j => Net.dir (exitAngle j) := by
  have h0 : (0 : ℝ) < cos (arctan 2) := cos_arctan_pos 2
  intro i j h
  have h' := congrArg (fun z : Net.Plane => z 0) h
  fin_cases i <;> fin_cases j <;> simp [exitAngle] at h' ⊢ <;> linarith

theorem dir_arctan_two : cos (arctan 2) = 1 / √5 ∧ sin (arctan 2) = 2 / √5 := by
  rw [cos_arctan, sin_arctan]
  norm_num

/-- The two radii, in polar coordinates. -/
theorem exitRays_iff_polar {q : ℝ × ℝ} :
    q ∈ exitRays ↔ ∃ j ρ, insertionPoint q = Net.polar discCentre ρ (exitAngle j) ∧ 0 ≤ ρ := by
  obtain ⟨hc, hs⟩ := dir_arctan_two
  have h5 : (0 : ℝ) < √5 := sqrt_pos.2 (by norm_num)
  have key : ∀ ρ t, insertionPoint q = Net.polar discCentre ρ t ↔
      q.1 - lineShift q.2 = ρ * cos t ∧ q.2 = ρ * sin t := fun ρ t => by
    rw [Net.polar, ← sub_eq_iff_eq_add', discPoint_sub]
    refine ⟨fun e => ⟨by simpa using congrArg (fun z : Net.Plane => z 0) e,
      by simpa using congrArg (fun z : Net.Plane => z 1) e⟩, fun ⟨e1, e2⟩ => ?_⟩
    ext i
    fin_cases i <;> simpa
  simp only [key]
  constructor
  · rintro ⟨hv, hu | hu⟩
    · exact ⟨0, q.2, by simp [exitAngle, hu], hv⟩
    · refine ⟨1, √5 / 2 * q.2, ⟨?_, ?_⟩, by positivity⟩
      · rw [hu, show exitAngle 1 = arctan 2 from rfl, hc]
        field_simp
      · rw [show exitAngle 1 = arctan 2 from rfl, hs]
        field_simp
  · rintro ⟨j, ρ, ⟨e1, e2⟩, hρ⟩
    fin_cases j
    · simp [exitAngle] at e1 e2
      exact ⟨e2 ▸ hρ, Or.inl e1⟩
    · simp [exitAngle, hc, hs] at e1 e2
      refine ⟨e2 ▸ by positivity, Or.inr ?_⟩
      rw [e1, e2]
      ring

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

omit [RightRigidCategory C] in
theorem BulkFrame.exists_of_mem_insertionDisc {b : X.Bulk} (G : BulkFrame X b) {x : X.carrier}
    (hx : x ∈ G.insertionDisc.carrier) :
    ∃ q, discSq q ≤ 576 / 25 ∧ q ∈ frameRect ∧ q ∈ coreRect ∧ G q = x ∧
      dist (G.insertionDisc.coord x) G.insertionDisc.centre = √(discSq q) ∧
      G.insertionDisc.coord x = insertionPoint q := by
  obtain ⟨hc, -, hcar, -, hco⟩ := G.insertionDisc_spec
  rw [hcar] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  have hq' : discSq q ≤ 25 := by linarith [show discSq q ≤ 576 / 25 from hq]
  have e : G.insertionDisc.coord (G q) = insertionPoint q :=
    hco q (by linarith [show discSq q ≤ 576 / 25 from hq])
  exact ⟨q, hq, mem_frameRect_of_discSq hq', mem_coreRect_of_discSq hq', rfl,
    by rw [e, hc, dist_discPoint], e⟩

variable {h₀ : IsColumnData D F m κ} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {N H : Network X}

omit [RightRigidCategory C] in
/-- A point of two frames is over one place of one. -/
theorem frame_unique (h₀ : IsColumnData D F m κ) {b b' : X.Bulk} {q q' : ℝ × ℝ}
    (hq : q ∈ frameRect) (hq' : q' ∈ frameRect) (e : F b q = F b' q') : b = b' ∧ q = q' := by
  obtain rfl : b = b' := by
    by_contra hne
    exact (h₀.disjoint b b' hne).ne_of_mem (mem_image_of_mem _ ((F b).rect_subset hq))
      (mem_image_of_mem _ ((F b').rect_subset hq')) e
  exact ⟨rfl, (F b).injOn ((F b).rect_subset hq) ((F b).rect_subset hq') e⟩

namespace Network.IsSlitSplice

variable (hS : IsSlitSplice h₀ depth proj N H)

include hS

/-- A coupon at a point of a frame is a rectangle of its fragment. -/
theorem coupon_at {d : Fin H.graph.coupons} {b : X.Bulk} {q : ℝ × ℝ} (hq : q ∈ frameRect)
    (h : F b q ∈ H.plaque d '' unitSquare) :
    ∃ x : ExitCoupon, q ∈ x.rectSet ∧ H.plaque d '' unitSquare = F b '' x.rectSet ∧
      H.kind d = BulkFrame.fragmentKind b x := by
  rcases hS.coupon_cases d with ⟨b', x, hd⟩ | ⟨d₀, hd, hne⟩
  · rw [hd.plaque, slitModel_plaque_image] at h ⊢
    obtain ⟨p, hp, e⟩ := h
    obtain ⟨rfl, rfl⟩ := frame_unique h₀
      (coreRect_subset (x.rectSet_subset_coreRect hp)) hq e
    exact ⟨x, hp, rfl, kind_new hd⟩
  · exact absurd (mem_image_of_mem _ hq) ((hS.disjoint_old hd hne b).notMem_of_mem_left h)

/-- **The network leaves each disc along two radii**, the ribbons running outwards. -/
theorem exits (b : X.Bulk) : ∃ (R : ℝ) (t : Fin 2 → ℝ),
    0 < R ∧ R < (F b).insertionDisc.radius ∧ Function.Injective (fun j => Net.dir (t j)) ∧
    (∀ x ∈ (F b).insertionDisc.carrier,
      R ≤ dist ((F b).insertionDisc.coord x) (F b).insertionDisc.centre →
      (x ∈ H.trace ↔ ∃ j ρ, (F b).insertionDisc.coord x =
        Net.polar (F b).insertionDisc.centre ρ (t j) ∧ 0 ≤ ρ)) ∧
    (∀ d, ∀ q ∈ unitSquare, H.plaque d q ∈ (F b).insertionDisc.carrier →
      dist ((F b).insertionDisc.coord (H.plaque d q)) (F b).insertionDisc.centre < R) ∧
    ∀ ρ ∈ Icc R (F b).insertionDisc.radius, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (H.strand i s).1 ∈ (F b).insertionDisc.carrier →
      dist ((F b).insertionDisc.coord (H.strand i s).1) (F b).insertionDisc.centre ≤ ρ →
      ∀ s' ∈ Icc (0 : ℝ) 1, s' ≤ s → (H.strand i s').1 ∈ (F b).insertionDisc.carrier ∧
        dist ((F b).insertionDisc.coord (H.strand i s').1) (F b).insertionDisc.centre ≤ ρ := by
  obtain ⟨hc, hR, hcar, -, hco⟩ := (F b).insertionDisc_spec
  refine ⟨9 / 2, exitAngle, by norm_num, by rw [hR]; norm_num, exitAngle_injective,
    fun x hx hge => ?_, fun d p hp hx => ?_, fun ρ hρ i s hs hx hle s' hs' hss => ?_⟩
  · obtain ⟨q, hq, hqf, -, rfl, hdist, hcoord⟩ := (F b).exists_of_mem_insertionDisc hx
    rw [hdist] at hge
    have h81 : 81 / 4 ≤ discSq q := by
      have := (le_sqrt (by norm_num) (discSq_nonneg q)).1 hge
      linarith
    rw [hS.mem_trace_iff hqf, framePicture_iff_onRays h81 hq, hcoord, hc, exitRays_iff_polar]
  · obtain ⟨q, hq, hqf, -, e, hdist, -⟩ := (F b).exists_of_mem_insertionDisc hx
    obtain ⟨x, hxq, -, -⟩ := hS.coupon_at hqf (d := d) (b := b) (e ▸ mem_image_of_mem _ hp)
    rw [hdist, sqrt_lt' (by norm_num)]
    have := x.discSq_rectSet hxq
    cases x <;> simp only [mem_Ioo] at this <;> norm_num <;> linarith
  obtain ⟨q, hq, hqf, hqr, e, hdist, -⟩ := (F b).exists_of_mem_insertionDisc hx
  have hρ0 : 0 ≤ ρ := le_trans (by norm_num) hρ.1
  rw [hdist, sqrt_le_left hρ0] at hle
  have hρ81 : 81 / 4 ≤ ρ ^ 2 := by nlinarith [hρ.1]
  -- it is enough to stay on one ribbon of the fragment and go back along it
  suffices h : ∃ (ρ₁ : ExitRibbon) (u u' : ℝ), u ∈ Icc (0 : ℝ) 1 ∧ u' ∈ Icc (0 : ℝ) 1 ∧ u' ≤ u ∧
      (H.strand i s).1 = ((slitModel h₀).strand (slitRibbon h₀ b ρ₁) u).1 ∧
      (H.strand i s').1 = ((slitModel h₀).strand (slitRibbon h₀ b ρ₁) u').1 by
    obtain ⟨ρ₁, u, u', hu, hu', huu, e1, e2⟩ := h
    rw [slitModel_point] at e1 e2
    obtain ⟨-, rfl⟩ := frame_unique h₀ hqf (ρ₁.drawnSpan_subset (ρ₁.drawnLevel_mem hu))
      (e.trans e1)
    have hne : ρ₁ ≠ .into := by
      rintro rfl
      linarith [ExitRibbon.discSq_into (ExitRibbon.into.drawnLevel u)]
    have hle' := ExitRibbon.discSq_graphPoint_le hne (ρ₁.drawnLevel_mem hu)
      (ρ₁.drawnLevel_mem hu') (ρ₁.monotone_drawnLevel huu) hρ81 hle
    have h576 : ρ ^ 2 ≤ 576 / 25 := by nlinarith [hρ.2.trans_eq hR]
    have hmem := ((F b).mem_insertionDisc ((F b).rect_subset
      (ρ₁.drawnSpan_subset (ρ₁.drawnLevel_mem hu')))).1.2 (hle'.trans h576)
    rw [e2]
    refine ⟨hmem, ?_⟩
    rw [hco _ (by linarith), hc, dist_discPoint, sqrt_le_left hρ0]
    exact hle'
  have hin : (H.strand i s).1 ∈ fragmentRegion F := e ▸ mem_iUnion.2 ⟨b, q, hqr, rfl⟩
  have hframe : ∀ {b' ρ₁ u}, u ∈ Icc (0 : ℝ) 1 →
      H.strand i s = (slitModel h₀).strand (slitRibbon h₀ b' ρ₁) u → b' = b ∧
        ρ₁.graphPoint (ρ₁.drawnLevel u) = q := by
    intro b' ρ₁ u hu he
    refine frame_unique h₀ (ρ₁.drawnSpan_subset (ρ₁.drawnLevel_mem hu)) hqf ?_
    rw [e, ← slitModel_point h₀, ← he]
  rcases hS.ribbon_cases i with ⟨b', ρ₁, -, -, es, -⟩ | ⟨r', a, c, σ, -, -, hsp⟩
  · obtain ⟨rfl, -⟩ := hframe hs (congrFun es s)
    exact ⟨ρ₁, s, s', hs, hs', hss, by rw [es], by rw [es]⟩
  · obtain ⟨b', ρ₁, u, hu, hsame, -, hside⟩ := hsp.exists_slit hs hin
    obtain ⟨rfl, hgr⟩ := hframe hu hsame.1
    rcases hside with ⟨hsa, rfl⟩ | ⟨-, rfl⟩
    swap
    · have h576 := ExitRibbon.discSq_into (ExitRibbon.into.drawnLevel u)
      rw [hgr] at h576
      exact absurd hq (not_le.2 h576)
    obtain ⟨ρ₀, π₀, -, hmono, -, hπ0, hπa, -, hsameπ⟩ := hsp.entry (hs.1.trans_lt hsa)
    have ha : a ∈ Icc 0 a := right_mem_Icc.2 hsp.nonneg
    have hI : ∀ t ∈ Icc 0 a, π₀ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨hπ0 ▸ hmono.monotoneOn (left_mem_Icc.2 hsp.nonneg) ht ht.1,
        (hmono.monotoneOn ht ha ht.2).trans hπa.1.2⟩
    have hsI : s ∈ Icc 0 a := ⟨hs.1, hsa.le⟩
    have hsI' : s' ∈ Icc 0 a := ⟨hs'.1, hss.trans hsa.le⟩
    obtain ⟨rfl, hπ⟩ := (slitModel h₀).strand_injective ρ₀ (slitRibbon h₀ b' .out) (π₀ s)
      (hI s hsI) u hu ((hsameπ s hsI).1.symm.trans hsame.1)
    exact ⟨.out, π₀ s, π₀ s', hI s hsI, hI s' hsI', hmono.monotoneOn hsI' hsI hss,
      congrArg Prod.fst (hsameπ s hsI).1, congrArg Prod.fst (hsameπ s' hsI').1⟩

/-- The points in the disc, in the coordinates of its frame. -/
theorem trace_inter_annulus (b : X.Bulk)
    (hb : 0 < (29 / 10 : ℝ) ∧ (29 / 10 : ℝ) ≤ (F b).insertionDisc.radius) :
    H.trace ∩ ((F b).insertionDisc.carrier \
        ((F b).insertionDisc.shrink (29 / 10) hb.1 hb.2).openPart) =
      F b '' (framePicture ∩ {q | discSq q ∈ Icc (841 / 100 : ℝ) (576 / 25)}) := by
  have hmem := fun {q : ℝ × ℝ} (hq : q ∈ frameRect) =>
    (F b).mem_shrink_insertionDisc hb.1 hb.2 ((F b).rect_subset hq)
  ext x
  constructor
  · rintro ⟨hx, hcar, hopen⟩
    obtain ⟨q, hq, hqf, -, rfl, -⟩ := (F b).exists_of_mem_insertionDisc hcar
    refine ⟨q, ⟨(hS.mem_trace_iff hqf).1 hx, not_lt.1 fun h => hopen ?_, hq⟩, rfl⟩
    exact (hmem hqf).2.1.2 (h.trans_eq (by norm_num))
  · rintro ⟨q, ⟨hq, h1, h2⟩, rfl⟩
    have hqf := mem_frameRect_of_discSq (show discSq q ≤ 25 by linarith)
    refine ⟨(hS.mem_trace_iff hqf).2 hq, ((F b).mem_insertionDisc ((F b).rect_subset hqf)).1.2 h2,
      fun h => ?_⟩
    have := ((hmem hqf).2.1.1 h).trans_eq (show (29 / 10 : ℝ) ^ 2 = 841 / 100 by norm_num)
    linarith

/-- **One point on the inner circle, crossed cleanly.** -/
theorem cutsCleanly (b : X.Bulk)
    (hb : 0 < (29 / 10 : ℝ) ∧ (29 / 10 : ℝ) ≤ (F b).insertionDisc.radius) :
    (H.trace ∩ ((F b).insertionDisc.shrink (29 / 10) hb.1 hb.2).rim).Subsingleton ∧
      Net.CutsCleanly ∅ H.trace ((F b).insertionDisc.shrink (29 / 10) hb.1 hb.2) := by
  obtain ⟨hc, hR, hcar, -, hco⟩ := (F b).insertionDisc_spec
  set W' := (F b).insertionDisc.shrink (29 / 10) hb.1 hb.2
  have hpt : ∀ x ∈ H.trace ∩ W'.rim, x = F b exitPoint := by
    rintro x ⟨hx, hrim⟩
    obtain ⟨q, -, hqf, -, rfl, -⟩ := (F b).exists_of_mem_insertionDisc
      ((F b).insertionDisc.carrier_shrink_subset _ _ (Net.Disc.rim_subset_carrier _ hrim))
    rw [framePicture_sphere ((hS.mem_trace_iff hqf).1 hx)
      ((((F b).mem_shrink_insertionDisc hb.1 hb.2 ((F b).rect_subset hqf)).2.2.1 hrim).trans
        (by norm_num))]
  have hsub : (H.trace ∩ W'.rim).Subsingleton := fun x hx y hy =>
    (hpt x hx).trans (hpt y hy).symm
  refine ⟨hsub, hsub.finite, fun p _ => notMem_empty p, fun p hp => ?_⟩
  obtain rfl := hpt p hp
  obtain ⟨-, hsq⟩ := exitPoint_mem
  have hshift : lineShift exitPoint.2 = 2 :=
    lineShift_of_ge (by norm_num [exitPoint])
  have hE : insertionPoint exitPoint = !₂[(6 : ℝ), exitPoint.2] := by
    rw [insertionPoint, hshift, show exitPoint.1 = 2 from rfl]
    norm_num
  have h5 : insertionPoint exitPoint 0 = 6 := by simp [hE]
  have hu5 : exitPoint.1 - lineShift exitPoint.2 = 0 := by
    rw [hshift, show exitPoint.1 = 2 from rfl]
    norm_num
  have hball : closedBall (insertionPoint exitPoint) (1 / 25) ⊆
      closedBall (F b).insertionDisc.centre (F b).insertionDisc.radius := by
    refine closedBall_subset_closedBall' ?_
    rw [hc, hR, dist_discPoint, hsq]
    have : √(841 / 100 : ℝ) ≤ 3 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  let E : Net.Disc X.carrier :=
    { chart := (F b).insertionDisc.chart
      chart_mem := (F b).insertionDisc.chart_mem
      centre := insertionPoint exitPoint
      centre_mem := by rw [h5]; norm_num
      radius := 1 / 25
      radius_pos := by norm_num
      subset_target := (inter_subset_inter_left _ hball).trans (F b).insertionDisc.subset_target
      centred := Or.inr (by rw [h5]; norm_num) }
  have hpi : ∀ t, t = π / 2 ∨ t = -(π / 2) → cos t = 0 ∧ (sin t = 1 ∨ sin t = -1) := by
    rintro t (rfl | rfl) <;> simp
  refine ⟨E, fun j _ => ![π / 2, -(π / 2)] j, rfl, ?_, ⟨two_pos, fun j => continuous_const,
    fun j => contDiffOn_const, fun ρ _ i j h => ?_, ?_⟩, ?_, ?_⟩
  · exact (F b).coord_symm_insertionDisc (hsq.le.trans (by norm_num))
  · have h' := congrArg (fun z : Net.Plane => z 1) h
    fin_cases i <;> fin_cases j <;> simp at h' ⊢ <;> linarith
  · ext z
    constructor
    · rintro ⟨x, ⟨hx, hxE⟩, rfl⟩
      have hxW : x ∈ (F b).insertionDisc.carrier := ⟨hxE.1, hball hxE.2⟩
      obtain ⟨q, -, hqf, -, rfl, -, hcoord⟩ := (F b).exists_of_mem_insertionDisc hxW
      have hd : dist (insertionPoint q) (insertionPoint exitPoint) ≤ 1 / 25 := hcoord ▸ hxE.2
      have hu := (PiLp.dist_apply_le (insertionPoint q) (insertionPoint exitPoint) 0).trans hd
      have hv := (PiLp.dist_apply_le (insertionPoint q) (insertionPoint exitPoint) 1).trans hd
      rw [Real.dist_eq, h5] at hu
      rw [Real.dist_eq] at hv
      simp only [insertionPoint, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hu hv
      have he := (framePicture_near_exit (q := q) (le_of_eq_of_le (congrArg abs (by ring)) hu)
        hv).1 ((hS.mem_trace_iff hqf).1 hx)
      rw [show E.coord (F b q) = insertionPoint q from hcoord]
      refine Or.inr (mem_iUnion.2 ?_)
      rcases le_total exitPoint.2 q.2 with h | h
      · refine ⟨0, q.2 - exitPoint.2, ⟨sub_nonneg.2 h, ?_⟩, ?_⟩
        · exact (le_abs_self _).trans hv
        · ext i
          fin_cases i <;> simp [E, Net.polar, insertionPoint, he, hu5]
      · refine ⟨1, exitPoint.2 - q.2, ⟨sub_nonneg.2 h, ?_⟩, ?_⟩
        · exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le hv)
        · ext i
          fin_cases i <;> simp [E, Net.polar, insertionPoint, he, hu5]
    · intro hz
      have hz' : z 0 = 6 ∧ dist z (insertionPoint exitPoint) ≤ 1 / 25 := by
        rcases hz with rfl | hz
        · exact ⟨h5, by simp [E]⟩
        · obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hz
          refine ⟨?_, ?_⟩
          · fin_cases j <;> simp [E, Net.polar, h5]
          · rw [Net.dist_polar, abs_of_nonneg hρ.1]
            exact hρ.2
      obtain ⟨hz0, hzd⟩ := hz'
      have hzW := hball hzd
      rw [hc, hR, mem_closedBall, ← discPoint_discPointInv z, dist_discPoint,
        sqrt_le_left (by norm_num)] at hzW
      set q := discPointInv z with hq
      have hzq : insertionPoint q = z := discPoint_discPointInv z
      have hq576 : discSq q ≤ 576 / 25 := hzW.trans_eq (by norm_num)
      have hcq : (F b).insertionDisc.coord (F b q) = z := by
        rw [hco q (by linarith), hzq]
      have hqf := mem_frameRect_of_discSq (show discSq q ≤ 25 by linarith)
      have hv := (PiLp.dist_apply_le z (insertionPoint exitPoint) 1).trans hzd
      rw [Real.dist_eq] at hv
      have hu0 : q.1 - lineShift q.2 = 0 := by
        have := congrArg (fun w : Net.Plane => w 0) hzq
        simp [insertionPoint] at this
        linarith
      have hv1 : q.2 = z 1 := by
        have := congrArg (fun w : Net.Plane => w 1) hzq
        simpa [insertionPoint] using this
      refine ⟨F b q, ⟨(hS.mem_trace_iff hqf).2 ((framePicture_near_exit (by rw [hu0]; norm_num)
        ?_).2 hu0), (((F b).mem_insertionDisc ((F b).rect_subset hqf)).1.2 hq576).1, ?_⟩, hcq⟩
      · show |q.2 - exitPoint.2| ≤ 1 / 25
        simpa [hv1, hE] using hv
      · show (F b).insertionDisc.coord (F b q) ∈ closedBall (insertionPoint exitPoint) (1 / 25)
        rw [hcq]
        exact hzd
  all_goals
    rw [show W'.coord (F b exitPoint) - W'.centre = !₂[(0 : ℝ), 29 / 10] by
      show (F b).insertionDisc.coord (F b exitPoint) - (F b).insertionDisc.centre = _
      rw [hco exitPoint (by linarith), hc, discPoint_sub, hshift]
      show !₂[(2 : ℝ) - 2, 29 / 10] = _
      norm_num]
    simp [PiLp.inner_apply, Fin.sum_univ_two]

end Network.IsSlitSplice

end DefectTQFT.FRS

end
