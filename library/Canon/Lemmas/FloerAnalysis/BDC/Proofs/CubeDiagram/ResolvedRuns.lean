/-
Strips along the old arcs and the upper lines of a resolved code.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedArcs

/-!
# Strips along the arcs of a resolved code

In the small charts an arc outside the first arc of a strip keeps its strip, made narrow enough to
miss the crosscut.  At a deleted crossing of an upper circle two strips on one side are joined
across the half of the small disc, which has no lower circle left, so each line of the upper
circle from a kept crossing to the next has a strip.

## Main results

* `FloerAnalysis.BDC.IsResolution.exists_run`: the strip along an old arc.
* `FloerAnalysis.BDC.IsResolution.exists_run_far`: the strip along a line of an upper circle.
* `FloerAnalysis.BDC.IsResolution.cornerRegion_eq_of_run`: the corners at its ends share a region.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode codeMap endColour)

/-- Two maps of the square run one after the other. -/
def squareConcat {Y : Type*} (f f' : ℝ → ℝ → Y) (t s : ℝ) : Y :=
  if t ≤ 1 / 2 then f (2 * t) s else f' (2 * t - 1) s

section Concat

variable {Y : Type*} [TopologicalSpace Y] {f f' : ℝ → ℝ → Y}

/-- Maps of the square that agree on the common side join continuously. -/
theorem continuousOn_squareConcat (hf : ContinuousOn (uncurry f) (Icc 0 1 ×ˢ Icc 0 1))
    (hf' : ContinuousOn (uncurry f') (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, f 1 s = f' 0 s) :
    ContinuousOn (uncurry (squareConcat f f')) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hsplit : (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) =
      Icc 0 (1 / 2) ×ˢ Icc 0 1 ∪ Icc (1 / 2) 1 ×ˢ Icc 0 1 := by
    rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hsplit]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)
  · refine (hf.comp (f := fun q : ℝ × ℝ => (2 * q.1, q.2)) (by fun_prop) fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩).congr fun q hq => ?_
    exact if_pos hq.1.2
  · refine (hf'.comp (f := fun q : ℝ × ℝ => (2 * q.1 - 1, q.2)) (by fun_prop) fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩).congr fun q hq => ?_
    rcases hq.1.1.eq_or_lt with e | e
    · simp [uncurry, squareConcat, ← e, h q.2 hq.2]
    · exact if_neg (not_le.2 e)

omit [TopologicalSpace Y] in
theorem squareConcat_left {t : ℝ} (ht : t ≤ 1 / 2) (s : ℝ) :
    squareConcat f f' t s = f (2 * t) s :=
  if_pos ht

omit [TopologicalSpace Y] in
theorem squareConcat_right {t : ℝ} (ht : 1 / 2 < t) (s : ℝ) :
    squareConcat f f' t s = f' (2 * t - 1) s :=
  if_neg (not_le.2 ht)

omit [TopologicalSpace Y] in
/-- The inner points of a joined line. -/
theorem squareConcat_mem {B : Set Y} {s : ℝ} (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t s ∈ B)
    (hf' : ∀ t ∈ Ioo (0 : ℝ) 1, f' t s ∈ B) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    squareConcat f f' t s ∈ B := by
  rcases le_or_gt t (1 / 2) with h | h
  · rw [squareConcat_left h]
    exact hf _ ⟨by linarith [ht.1], by linarith⟩
  · rw [squareConcat_right h]
    exact hf' _ ⟨by linarith, by linarith [ht.2]⟩

end Concat

/-- On one side of an upper end the two quarters and the segments between them avoid the upper
axis. -/
theorem re_ne_zero_of_sectors {j : ZMod 4} (hj : j = 1 ∨ j = 3) {z z' : ℂ}
    (hz : z ∈ sector (j - 1)) (hz' : z' ∈ sector (j + 2)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) * z + (t : ℝ) * z').re ≠ 0 := by
  have h0 : (0 : ZMod 4).val = 0 := rfl
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have e := ((Manifold3.mem_sector_iff _ z).1 hz).2.1
  have e' := ((Manifold3.mem_sector_iff _ z').1 hz').2.1
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  rcases hj with rfl | rfl
  · rw [show (1 : ZMod 4) - 1 = 0 from rfl] at e
    rw [show (1 : ZMod 4) + 2 = 3 from rfl] at e'
    norm_num [h0, h3] at e e'
    rcases ht.1.eq_or_lt with rfl | h
    · simpa using e.ne'
    · nlinarith [ht.2]
  · rw [show (3 : ZMod 4) - 1 = 2 from rfl] at e
    rw [show (3 : ZMod 4) + 2 = 1 from rfl] at e'
    norm_num [h1, h2] at e e'
    rcases ht.1.eq_or_lt with rfl | h
    · simpa using e.ne
    · nlinarith [ht.2]

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c χ : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {γ : ℝ → Y} {t₀ t₁ : ℝ}

namespace IsSmallCharts

variable {K : Set (Fin m)} {A' v : Set Y} (hχ : IsSmallCharts a b K A' v c χ)
  (hR : IsReadOff S a b w edge circ P pt c)
include hχ hR

theorem target_eq (p : Fin m) : (χ p).target = ball 0 1 := by
  obtain ⟨r, hr, hr1, e⟩ := hχ.shrink p
  rw [e, shrinkChart_target (hR.chart p).1 hr hr1]

theorem symm_zero (p : Fin m) : (((χ p).symm 0 : S) : Y) = pt p := by
  obtain ⟨r, hr, hr1, e⟩ := hχ.shrink p
  rw [e, shrinkChart_symm_apply, mul_zero]
  exact (hR.chart p).2.1

theorem isPreconnected_cornerSet (d : Fin m × ZMod 4) :
    IsPreconnected (cornerSet (χ d.1) d.2) :=
  (Manifold3.convex_sector d.2).isPreconnected.image _
    (continuous_subtype_val.comp_continuousOn ((χ d.1).continuousOn_symm.mono
      (hχ.target_eq hR d.1 ▸ Manifold3.sector_subset_ball d.2)))

omit hR in
/-- A small corner is part of the corner. -/
theorem cornerSet_subset (d : Fin m × ZMod 4) :
    cornerSet (χ d.1) d.2 ⊆ cornerSet (c d.1) d.2 := by
  obtain ⟨r, hr, hr1, e⟩ := hχ.shrink d.1
  rintro _ ⟨z, hz, rfl⟩
  rw [e]
  refine ⟨(r : ℂ) * z, Manifold3.smul_mem_sector hz hr hr1, ?_⟩
  simp [shrinkChart_symm_apply]

/-- The small disc is a neighbourhood of the crossing on the surface, and there the small chart
gives the coordinates of the chart. -/
theorem exists_nhds (p : Fin m) : ∃ r > 0, ∃ V ∈ 𝓝[S] pt p, ∀ y ∈ V, ∀ z ∈ ball (0 : ℂ) 1,
    y = (((c p).symm z : S) : Y) → ‖z‖ < r ∧ y = (((χ p).symm ((r : ℂ)⁻¹ * z) : S) : Y) := by
  obtain ⟨r, hr, hr1, e⟩ := hχ.shrink p
  refine ⟨r, hr, Subtype.val '' (χ p).source, ?_, fun y hy z hz hyz => ?_⟩
  · rw [← hχ.symm_zero hR p, nhdsWithin_eq_map_subtype_coe ((χ p).symm 0).2, Subtype.coe_eta]
    exact image_mem_map ((χ p).open_source.mem_nhds ((χ p).map_target
      (by rw [hχ.target_eq hR]; exact mem_ball_self one_pos)))
  obtain ⟨u, hu, rfl⟩ := hy
  have hw : χ p u ∈ ball (0 : ℂ) 1 := hχ.target_eq hR p ▸ (χ p).map_source hu
  have hu' : u = (c p).symm ((r : ℂ) * χ p u) := by
    conv_lhs => rw [← (χ p).left_inv hu, e, shrinkChart_symm_apply, ← e]
  have hrw : (r : ℂ) * χ p u ∈ (c p).target := by
    rw [(hR.chart p).1, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    calc r * ‖χ p u‖ ≤ 1 * ‖χ p u‖ := by gcongr
      _ < 1 := by simpa using hw
  have hzr : z = (r : ℂ) * χ p u :=
    (c p).symm.injOn (show z ∈ (c p).target by rw [(hR.chart p).1]; exact hz) hrw
      ((Subtype.ext hyz).symm.trans hu')
  refine ⟨?_, ?_⟩
  · rw [hzr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hw)
  · rw [hzr, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne'), (χ p).left_inv hu]

/-- A path in a corner that tends to its crossing is at last in the small corner. -/
theorem exists_mem_cornerSet {q : ℝ → Y} (hq : ContinuousOn q (Icc 0 1)) {d : Fin m × ZMod 4}
    (h0 : q 0 = pt d.1) (hd : ∀ s ∈ Ioc (0 : ℝ) 1, q s ∈ cornerSet (c d.1) d.2) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) δ, q s ∈ cornerSet (χ d.1) d.2 := by
  obtain ⟨r, hr, V, hV, hVc⟩ := hχ.exists_nhds hR d.1
  have hS : MapsTo q (Icc 0 1) S := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h
    · rw [h0, ← hχ.symm_zero hR]
      exact ((χ d.1).symm 0).2
    · exact (hR.cornerSet_subset d (hd s ⟨h, hs.2⟩)).1
  have hlim : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, q s ∈ V :=
    ((hq 0 (left_mem_Icc.2 zero_le_one)).tendsto_nhdsWithin hS) (h0.symm ▸ hV)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hlim
  refine ⟨min (δ / 2) 1, ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩, fun s hs => ?_⟩
  have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have hsV : q s ∈ V := hsub ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
    linarith [hs.2.trans (min_le_left _ _)], Ioc_subset_Icc_self hs1⟩
  obtain ⟨z, hz, e⟩ := hd s hs1
  obtain ⟨hzr, e'⟩ := hVc _ hsV z (Manifold3.sector_subset_ball _ hz) e.symm
  refine ⟨(r : ℂ)⁻¹ * z, ?_, e'.symm⟩
  rw [Manifold3.mem_sector_iff] at hz ⊢
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.im_ofReal_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← mul_assoc, ← mul_assoc,
    mul_comm _ r⁻¹, mul_comm _ r⁻¹, mul_assoc, mul_assoc]
  exact ⟨(inv_mul_lt_one₀ hr).2 hzr, mul_pos (inv_pos.2 hr) hz.2.1,
    mul_pos (inv_pos.2 hr) hz.2.2⟩

/-- A path that leaves along an end leaves along it in the small chart. -/
theorem exists_mem_ray {q : ℝ → Y} (hq : ContinuousOn q (Icc 0 1)) {d : Fin m × ZMod 4}
    (h0 : q 0 = pt d.1)
    (hd : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      q t = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : Y)) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      q t = (((χ d.1).symm (r * Complex.I ^ d.2.val) : S) : Y) := by
  obtain ⟨ρ, hρ, V, hV, hVc⟩ := hχ.exists_nhds hR d.1
  obtain ⟨ε, hε, hray⟩ := hd
  obtain ⟨U, hU, hpU, hsub⟩ := mem_nhdsWithin.1 hV
  have h0U : q 0 ∈ U := h0.symm ▸ hpU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hq 0 (left_mem_Icc.2 zero_le_one)).preimage_mem_nhdsWithin (hU.mem_nhds h0U))
  refine ⟨min (min ε δ) 1, lt_min (lt_min hε hδ) one_pos, fun t ht => ?_⟩
  have htε : t < ε := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htδ : t < δ := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨r, hr, e⟩ := hray t ⟨ht.1, htε⟩
  have htV : q t ∈ V := hsub ⟨hball ⟨by rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1],
    ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩, by rw [e]; exact ((c d.1).symm _).2⟩
  have hnorm : ‖(r : ℂ) * Complex.I ^ d.2.val‖ = r := by simp [abs_of_pos hr.1]
  obtain ⟨hzr, e'⟩ := hVc _ htV _ (mem_ball_zero_iff.2 (hnorm.trans_lt hr.2)) e
  refine ⟨ρ⁻¹ * r, ⟨mul_pos (inv_pos.2 hρ) hr.1, (inv_mul_lt_one₀ hρ).2 (hnorm ▸ hzr)⟩, ?_⟩
  rw [e', ← mul_assoc, Complex.ofReal_mul, Complex.ofReal_inv]

end IsSmallCharts

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)
  (hχ : IsSmallCharts a b (outsideArc hc o k) (resolvedLower hc o a arc k γ t₀ t₁)
    (γ '' Icc 0 1) c χ)

include R hχ

/-- A small corner is off the new circles. -/
theorem cornerSet_subset_off (d : Fin m × ZMod 4) :
    cornerSet (χ d.1) d.2 ⊆ S \ newCircles hc o a b arc k γ t₀ t₁ := by
  intro y hy
  have hC := R.cells.readOff.cornerSet_subset d (hχ.cornerSet_subset d hy)
  refine ⟨hC.1, fun h => ?_⟩
  rcases resolvedLower_union_subset h with h | h
  · exact hC.2 h
  · obtain ⟨z, hz, rfl⟩ := hy
    exact hχ.notMem _ z (Manifold3.sector_subset_ball _ hz) h

/-- A small corner lies in its new region. -/
theorem cornerSet_subset_newRegion (d : Fin m × ZMod 4) :
    cornerSet (χ d.1) d.2 ⊆ cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ d :=
  (hχ.isPreconnected_cornerSet R.cells.readOff d).subset_connectedComponentIn
    ⟨_, cornerDir_mem_sector d.2, rfl⟩ (R.cornerSet_subset_off hχ d)

/-- The two corners of a strip share their new region. -/
theorem cornerRegion_eq_of_run {d u : Fin m × ZMod 4} {h : ℝ → ℝ → Y}
    (hh : IsRun hc o a b arc k γ t₀ t₁ pt χ d u h) :
    cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ d =
      cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ (u.1, u.2 - 1) := by
  have hs : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := right_mem_Ioc.2 zero_lt_one
  have hsub : (fun t => h t 1) '' Icc 0 1 ⊆ S \ newCircles hc o a b arc k γ t₀ t₁ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hh.off 1 hs t ht
  have hconn : IsPreconnected ((fun t => h t 1) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (hh.continuousOn.comp (f := fun t : ℝ => (t, (1 : ℝ))) (by fun_prop)
      fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩)
  have e0 := R.cornerSet_subset_newRegion hχ d (hh.left 1 hs)
  have e1 := R.cornerSet_subset_newRegion hχ (u.1, u.2 - 1) (hh.right 1 hs)
  have e := hconn.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ hsub
    ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  rw [cornerRegion, region, connectedComponentIn_eq e0, connectedComponentIn_eq e,
    ← connectedComponentIn_eq e1]
  rfl

/-- **The strip along an old arc** outside the first arc. -/
theorem exists_run [T2Space Y] {d : Fin m × ZMod 4} (hd : ¬ IsFirstArc hc o k d) :
    ∃ h, IsRun hc o a b arc k γ t₀ t₁ pt χ d (edge d) h := by
  have C := R.cells
  have hR := C.readOff
  obtain ⟨h, hh, hbot, hside⟩ := C.strip d
  have hv : IsClosed (γ '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn R.continuousOn).isClosed
  obtain ⟨r, hr, hav⟩ := exists_scale_notMem hh hv fun t ht => by
    rw [hbot t ht]; exact R.arc_notMem_crosscut hd ht
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s => h t s) (Icc 0 1) := fun t ht =>
    hh.comp (f := fun s : ℝ => (t, s)) (by fun_prop) fun s hs => ⟨ht, hs⟩
  have h00 : h 0 0 = pt d.1 := by rw [hbot 0 (left_mem_Icc.2 zero_le_one), C.arc_zero]
  have h10 : h 1 0 = pt (edge d).1 := by rw [hbot 1 (right_mem_Icc.2 zero_le_one), C.arc_one]
  obtain ⟨δ, hδ, hδl⟩ := hχ.exists_mem_cornerSet hR (hline 0 (left_mem_Icc.2 zero_le_one)) h00
    fun s hs => (hside s hs).1
  obtain ⟨δ', hδ', hδr⟩ := hχ.exists_mem_cornerSet hR (d := faceNext edge d)
    (hline 1 (right_mem_Icc.2 zero_le_one)) h10 fun s hs => (hside s hs).2.1
  set σ := min r (min δ δ') with hσ
  have hσ0 : 0 < σ := lt_min hr.1 (lt_min hδ.1 hδ'.1)
  have hσ1 : σ ≤ 1 := (min_le_left _ _).trans hr.2
  have hmul : ∀ s ∈ Ioc (0 : ℝ) 1, σ * s ∈ Ioc (0 : ℝ) σ := fun s hs =>
    ⟨mul_pos hσ0 hs.1, mul_le_of_le_one_right hσ0.le hs.2⟩
  have hle : ∀ {x : ℝ}, σ ≤ x → ∀ s ∈ Ioc (0 : ℝ) 1, σ * s ∈ Ioc (0 : ℝ) x := fun hx s hs =>
    ⟨(hmul s hs).1, (hmul s hs).2.trans hx⟩
  obtain ⟨ε, hε, hst⟩ := hχ.exists_mem_ray hR (C.continuous_arc d) (C.arc_zero d) (C.start d)
  obtain ⟨ε', hε', hfi⟩ := hχ.exists_mem_ray hR (C.continuous_arc (edge d)) (C.arc_zero _)
    (C.start (edge d))
  refine ⟨fun t s => h t (σ * s), ⟨?_, ?_, ?_, fun t ht => ?_,
    ⟨min ε 1, lt_min hε one_pos, fun t ht => ?_⟩,
    ⟨min ε' 1, lt_min hε' one_pos, fun t ht => ?_⟩, fun s hs => ?_, fun s hs => ?_,
    fun s hs t ht => ?_⟩⟩
  · exact hh.comp (f := fun q : ℝ × ℝ => (q.1, σ * q.2)) (by fun_prop) fun q hq =>
      ⟨hq.1, mul_nonneg hσ0.le hq.2.1, mul_le_one₀ hσ1 hq.2.1 hq.2.2⟩
  · simpa using h00
  · simpa using h10
  · simp only [mul_zero]
    rw [hbot t (Ioo_subset_Icc_self ht)]
    exact R.arc_mem_resolved hd ht
  · simp only [mul_zero]
    rw [hbot t ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩]
    exact hst t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  · have h1 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, min_le_right ε' 1], ht.2.le⟩
    simp only [mul_zero]
    obtain ⟨ρ, hρ, e⟩ := hfi (1 - t) ⟨by linarith [ht.2], by linarith [ht.1, min_le_left ε' 1]⟩
    rw [hbot t h1]
    refine ⟨ρ, hρ, ?_⟩
    rw [← e, C.arc_edge d (1 - t) ⟨by linarith [h1.2], by linarith [h1.1]⟩, sub_sub_cancel]
  · exact hδl _ (hle ((min_le_right _ _).trans (min_le_left _ _)) s hs)
  · exact hδr _ (hle ((min_le_right _ _).trans (min_le_right _ _)) s hs)
  · have hs' := hle (le_refl σ) s hs
    obtain ⟨hS, hC⟩ := (hside _ ⟨hs'.1, hs'.2.trans hσ1⟩).2.2 t ht
    refine ⟨hS, fun hm => (resolvedLower_union_subset hm).elim hC ?_⟩
    exact hav t ht _ ⟨hs'.1.le, hs'.2.trans (min_le_left _ _)⟩

/-- Two strips on one side of an upper circle are joined across a deleted crossing. -/
theorem exists_run_trans {d u v : Fin m × ZMod 4} (hu : endColour u = true)
    (hdel : u.1 ∉ outsideArc hc o k) {f f' : ℝ → ℝ → Y}
    (hf : IsRun hc o a b arc k γ t₀ t₁ pt χ d u f)
    (hf' : IsRun hc o a b arc k γ t₀ t₁ pt χ (turn u) v f') :
    ∃ h, IsRun hc o a b arc k γ t₀ t₁ pt χ d v h := by
  have hR := R.cells.readOff
  set p := u.1
  have hsrc : ∀ {y : Y}, (∃ z ∈ ball (0 : ℂ) 1, y = (((χ p).symm z : S) : Y)) →
      ∃ hy : y ∈ S, (⟨y, hy⟩ : S) ∈ (χ p).source := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨((χ p).symm z).2, (χ p).map_target (hχ.target_eq hR p ▸ hz)⟩
  have h0ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hend : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      (∃ z ∈ ball (0 : ℂ) 1, f 1 s = (((χ p).symm z : S) : Y)) ∧
      ∃ z ∈ ball (0 : ℂ) 1, f' 0 s = (((χ p).symm z : S) : Y) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | h
    · exact ⟨⟨0, h0ball, hf.one.trans (hχ.symm_zero hR p).symm⟩,
        ⟨0, h0ball, hf'.zero.trans (hχ.symm_zero hR p).symm⟩⟩
    · obtain ⟨z, hz, e⟩ := hf.right s ⟨h, hs.2⟩
      obtain ⟨z', hz', e'⟩ := hf'.left s ⟨h, hs.2⟩
      exact ⟨⟨z, Manifold3.sector_subset_ball _ hz, e.symm⟩,
        ⟨z', Manifold3.sector_subset_ball _ hz', e'.symm⟩⟩
  -- the coordinates of the two ends
  let π : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have hπ : Continuous π := continuous_subtype_val.comp continuous_projIcc
  have hπm : ∀ s, π s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2
  have hπe : ∀ s ∈ Icc (0 : ℝ) 1, π s = s := fun s hs => by simp [π, projIcc_of_mem zero_le_one hs]
  let z₁ : ℝ → ℂ := fun s => χ p ⟨f 1 (π s), (hsrc (hend _ (hπm s)).1).1⟩
  let z₂ : ℝ → ℂ := fun s => χ p ⟨f' 0 (π s), (hsrc (hend _ (hπm s)).2).1⟩
  have hc₁ : Continuous z₁ := (χ p).continuousOn.comp_continuous
    (Continuous.subtype_mk (hf.continuousOn.comp_continuous (f := fun s => ((1 : ℝ), π s))
      (by fun_prop) fun s => ⟨right_mem_Icc.2 zero_le_one, hπm s⟩) _)
    fun s => (hsrc (hend _ (hπm s)).1).2
  have hc₂ : Continuous z₂ := (χ p).continuousOn.comp_continuous
    (Continuous.subtype_mk (hf'.continuousOn.comp_continuous (f := fun s => ((0 : ℝ), π s))
      (by fun_prop) fun s => ⟨left_mem_Icc.2 zero_le_one, hπm s⟩) _)
    fun s => (hsrc (hend _ (hπm s)).2).2
  have hval : ∀ {y : Y} (hy : y ∈ S) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      y = (((χ p).symm z : S) : Y) → χ p ⟨y, hy⟩ = z := by
    intro y hy z hz e
    rw [show (⟨y, hy⟩ : S) = (χ p).symm z from Subtype.ext e]
    exact (χ p).right_inv (hχ.target_eq hR p ▸ hz)
  have hz₁0 : z₁ 0 = 0 := hval _ h0ball (by
    rw [hπe 0 (left_mem_Icc.2 zero_le_one), hf.one, hχ.symm_zero hR])
  have hz₂0 : z₂ 0 = 0 := hval _ h0ball (by
    rw [hπe 0 (left_mem_Icc.2 zero_le_one), hf'.zero, hχ.symm_zero hR]
    rfl)
  have hsec : ∀ s ∈ Ioc (0 : ℝ) 1, z₁ s ∈ sector (u.2 - 1) ∧ z₂ s ∈ sector (u.2 + 2) := by
    intro s hs
    obtain ⟨z, hz, e⟩ := hf.right s hs
    obtain ⟨z', hz', e'⟩ := hf'.left s hs
    have e1 : π s = s := hπe s (Ioc_subset_Icc_self hs)
    constructor
    · rw [show z₁ s = z from hval _ (Manifold3.sector_subset_ball _ hz) (by rw [e1]; exact e.symm)]
      exact hz
    · rw [show z₂ s = z' from hval _ (Manifold3.sector_subset_ball _ hz')
        (by rw [e1]; exact e'.symm)]
      exact hz'
  have hzb : ∀ s, z₁ s ∈ ball (0 : ℂ) 1 ∧ z₂ s ∈ ball (0 : ℂ) 1 := fun s =>
    ⟨hχ.target_eq hR p ▸ (χ p).map_source (hsrc (hend _ (hπm s)).1).2,
      hχ.target_eq hR p ▸ (χ p).map_source (hsrc (hend _ (hπm s)).2).2⟩
  let Z : ℝ → ℝ → ℂ := fun t s => ((1 - t : ℝ) : ℂ) * z₁ s + (t : ℂ) * z₂ s
  have hZ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, Z t s ∈ ball (0 : ℂ) 1 := fun t ht s => by
    have := convex_ball (0 : ℂ) 1 (hzb s).1 (hzb s).2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simpa only [Complex.real_smul] using this
  let β : ℝ → ℝ → Y := fun t s => (((χ p).symm (Z t s) : S) : Y)
  have hβ : ContinuousOn (uncurry β) (Icc 0 1 ×ˢ Icc 0 1) := by
    refine continuous_subtype_val.comp_continuousOn ((χ p).continuousOn_symm.comp ?_ ?_)
    · show ContinuousOn (fun q : ℝ × ℝ => Z q.1 q.2) _
      simp only [Z]
      fun_prop
    · exact fun q hq => hχ.target_eq hR p ▸ hZ q.1 hq.1 q.2
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, f 1 s = β 0 s ∧ β 1 s = f' 0 s := by
    intro s hs
    obtain ⟨⟨z, hz, e⟩, z', hz', e'⟩ := hend s hs
    constructor
    · show _ = (((χ p).symm (Z 0 s) : S) : Y)
      rw [show Z 0 s = z from ?_, e]
      simp only [Z, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
      exact hval _ hz (by rw [hπe s hs]; exact e)
    · show (((χ p).symm (Z 1 s) : S) : Y) = _
      rw [show Z 1 s = z' from ?_, e']
      simp only [Z, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
      exact hval _ hz' (by rw [hπe s hs]; exact e')
  have hp : pt p ∈ newInner hc o a b arc k γ t₀ t₁ pt :=
    ⟨Or.inr ((hR.crossings.2 _).1 ⟨p, rfl⟩).2,
      fun ⟨q, hq, e⟩ => hdel (hR.crossings.1 e ▸ hq)⟩
  have hβ0 : ∀ t, β t 0 = pt p := fun t => by
    simp only [β, Z, hz₁0, hz₂0, mul_zero, add_zero, hχ.symm_zero hR]
  have hβoff : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      β t s ∈ S \ newCircles hc o a b arc k γ t₀ t₁ := by
    intro s hs t ht
    refine ⟨((χ p).symm _).2, fun h => ?_⟩
    rcases h with h | h
    · exact hχ.deleted p hdel _ (hZ t ht s) h
    · obtain ⟨r, hr, hr1, e⟩ := hχ.shrink p
      have hne : (Z t s).re ≠ 0 := by
        refine re_ne_zero_of_sectors ?_ (hsec s hs).1 (hsec s hs).2 ht
        simpa [endColour] using hu
      have hb : (r : ℂ) * Z t s ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        calc r * ‖Z t s‖ ≤ 1 * ‖Z t s‖ := by gcongr
          _ < 1 := by simpa using hZ t ht s
      simp only [β, e, shrinkChart_symm_apply] at h
      have := ((hR.chart p).2.2 _ hb).2.1 h
      rw [Complex.re_ofReal_mul] at this
      exact hne ((mul_eq_zero.1 this).resolve_left hr.ne')
  set H := squareConcat (squareConcat f β) f' with hH
  have hcat : ∀ s ∈ Icc (0 : ℝ) 1, squareConcat f β 1 s = f' 0 s := fun s hs => by
    rw [squareConcat_right (by norm_num)]
    norm_num
    exact (hl s hs).2
  have hfirst : ∀ t : ℝ, t ≤ 1 / 4 → ∀ s, H t s = f (4 * t) s := fun t ht s => by
    rw [hH, squareConcat_left (by linarith), squareConcat_left (by linarith)]
    ring_nf
  obtain ⟨ε, hε, hst⟩ := hf.start
  obtain ⟨ε', hε', hfi⟩ := hf'.finish
  refine ⟨H, ⟨?_, ?_, ?_, fun t ht => ?_, ⟨min (ε / 4) (1 / 4), by positivity, fun t ht => ?_⟩,
    ⟨min (ε' / 2) (1 / 4), by positivity, fun t ht => ?_⟩, fun s hs => ?_, fun s hs => ?_,
    fun s hs t ht => ?_⟩⟩
  · exact continuousOn_squareConcat
      (continuousOn_squareConcat hf.continuousOn hβ fun s hs => (hl s hs).1) hf'.continuousOn hcat
  · rw [hfirst 0 (by norm_num), mul_zero]
    exact hf.zero
  · rw [hH, squareConcat_right (by norm_num)]
    norm_num
    exact hf'.one
  · refine squareConcat_mem (fun u hu' => ?_) hf'.bottom ht
    rcases hu'.2.eq_or_lt with rfl | h
    · rw [hcat 0 (left_mem_Icc.2 zero_le_one), hf'.zero]
      exact hp
    refine squareConcat_mem (fun u' hu'' => ?_) (fun u' _ => by rw [hβ0]; exact hp) ⟨hu'.1, h⟩
    rcases hu''.2.eq_or_lt with rfl | h'
    · rw [hf.one]
      exact hp
    · exact hf.bottom u' ⟨hu''.1, h'⟩
  · rw [hfirst t (ht.2.le.trans (min_le_right _ _))]
    exact hst _ ⟨by linarith [ht.1], by linarith [ht.2, min_le_left (ε / 4) (1 / 4)]⟩
  · rw [hH, squareConcat_right (by linarith [ht.1, min_le_right (ε' / 2) (1 / 4)])]
    exact hfi _ ⟨by linarith [ht.1, min_le_left (ε' / 2) (1 / 4)], by linarith [ht.2]⟩
  · rw [hfirst 0 (by norm_num), mul_zero]
    exact hf.left s hs
  · rw [hH, squareConcat_right (by norm_num)]
    norm_num
    exact hf'.right s hs
  · rcases le_or_gt t (1 / 2) with h | h
    · rw [hH, squareConcat_left h]
      rcases le_or_gt (2 * t) (1 / 2) with h' | h'
      · rw [squareConcat_left h']
        exact hf.off s hs _ ⟨by linarith [ht.1], by linarith⟩
      · rw [squareConcat_right h']
        exact hβoff s hs _ ⟨by linarith, by linarith⟩
    · rw [hH, squareConcat_right h]
      exact hf'.off s hs _ ⟨by linarith, by linarith [ht.2]⟩

/-- **The strip along a line of an upper circle** to its far end. -/
theorem exists_run_far [T2Space Y] (hmeets : MeetsCircles circ (outsideArc hc o k))
    {u : Fin m × ZMod 4} (hu : endColour u = true) :
    ∃ h, IsRun hc o a b arc k γ t₀ t₁ pt χ u (far hc (outsideArc hc o k) u) h := by
  have hno : ∀ v : Fin m × ZMod 4, endColour v = true → ¬ IsFirstArc hc o k v := fun v hv hf => by
    rw [R.colour_of_isFirstArc hf] at hv
    exact absurd hv (by decide)
  refine line_induction (hc := hc) (motive := fun u => endColour u = true →
    ∃ h, IsRun hc o a b arc k γ t₀ t₁ pt χ u (far hc (outsideArc hc o k) u) h) hmeets
      (fun u hq hu => ?_)
    (fun u hq ih hu => ?_) u hu
  · rw [far_eq hq]
    exact R.exists_run hχ (hno u hu)
  · obtain ⟨f, hf⟩ := R.exists_run hχ (hno u hu)
    obtain ⟨f', hf'⟩ := ih ((endColour_east hc u).trans hu)
    rw [far_east hmeets hq, east_eq] at hf'
    exact R.exists_run_trans hχ ((hc.colour_edge u).trans hu) hq hf hf'

/-- The corner of a dart and that of the start of its line share their new region. -/
theorem cornerRegion_start [T2Space Y] (hmeets : MeetsCircles circ (outsideArc hc o k))
    {u : Fin m × ZMod 4} (hu : endColour u = true) :
    cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ (start hc (outsideArc hc o k) u) =
      cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ u := by
  obtain ⟨f, hf⟩ := R.exists_run_far hχ hmeets hu
  obtain ⟨f', hf'⟩ := R.exists_run_far hχ hmeets ((endColour_start u).trans hu)
  rw [R.cornerRegion_eq_of_run hχ hf', R.cornerRegion_eq_of_run hχ hf, far_start hmeets]

end IsResolution

end FloerAnalysis.BDC
