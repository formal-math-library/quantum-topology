/-
The closure of a disc region of two crossing curve families is a closed disc with corners.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsEdge

/-!
# The boundary of a region of a nice pair

A disc region that meets no crossing in two corners has, near every point of its boundary, one
half disc on one side: at a point of an edge a half of an edge chart, at a crossing a quarter of
a frame.  Its boundary consists of the closed edges of its orbit of corners.

## Main results

* `FloerAnalysis.Cells.CurvePair.frontier_cornerRegion`: the boundary.
* `FloerAnalysis.Cells.CurvePair.exists_halfDisc_of_mem_frontier`: the half discs.
* `FloerAnalysis.Cells.CurvePair.closure_cornerRegion_ne_univ`: the region is not dense.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped ComplexConjugate

namespace FloerAnalysis.Cells

/-- The closed upper half of the closed unit disc. -/
abbrev closedHalfDisc : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}

/-- A map of the upper half plane onto the first quadrant that is linear on either half. -/
def fold (z : ℂ) : ℂ := ⟨max z.re 0 + z.im, max (-z.re) 0 + z.im⟩

/-- The map onto the quadrant is continuous. -/
theorem continuous_fold : Continuous fold := by
  have h : fold = fun z : ℂ => ((max z.re 0 + z.im : ℝ) : ℂ) +
      ((max (-z.re) 0 + z.im : ℝ) : ℂ) * Complex.I :=
    funext fun z => Complex.ext (by simp [fold]) (by simp [fold])
  rw [h]
  fun_prop

/-- The map onto the quadrant is injective on the upper half plane. -/
theorem injective_fold : Function.Injective fold := by
  intro z w h
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
  simp only [fold] at h1 h2
  have hm : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  have hre : z.re = w.re := by linarith [hm z.re, hm w.re]
  exact Complex.ext hre (by rw [hre] at h1; linarith)

/-- The upper half plane goes into the closed quadrant and its inside into the inside. -/
theorem fold_spec {z : ℂ} (hz : 0 ≤ z.im) :
    ‖fold z‖ ≤ 3 * ‖z‖ ∧ (0 < z.im → 0 < (fold z).re ∧ 0 < (fold z).im) ∧
      (z.im = 0 → (fold z).re = 0 ∨ (fold z).im = 0) := by
  have ha := le_max_right z.re 0
  have hb := le_max_right (-z.re) 0
  refine ⟨?_, fun h => ⟨add_pos_of_nonneg_of_pos ha h, add_pos_of_nonneg_of_pos hb h⟩, fun h => ?_⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [fold]
    rw [abs_of_nonneg (add_nonneg ha hz), abs_of_nonneg (add_nonneg hb hz)]
    have h1 := Complex.abs_re_le_norm z
    have h2 := Complex.abs_im_le_norm z
    rw [abs_of_nonneg hz] at h2
    rw [abs_le] at h1
    rcases le_total 0 z.re with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; linarith
    · rw [max_eq_right hx, max_eq_left (by linarith)]; linarith
  · rcases le_total 0 z.re with hx | hx
    · exact Or.inr (by simp [fold, h, hx])
    · exact Or.inl (by simp [fold, h, hx])

/-- Every small point of the quadrant comes from the half disc. -/
theorem exists_fold_eq {w : ℂ} (ha : 0 ≤ w.re) (hb : 0 ≤ w.im) (hw : ‖w‖ ≤ 1 / 2) :
    ∃ z ∈ closedHalfDisc, fold z = w := by
  have h1 := Complex.abs_re_le_norm w
  have h2 := Complex.abs_im_le_norm w
  rw [abs_of_nonneg ha] at h1
  rw [abs_of_nonneg hb] at h2
  refine ⟨⟨w.re - w.im, min w.re w.im⟩, ⟨mem_closedBall_zero_iff.2 ?_, le_min ha hb⟩, ?_⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only
    rw [abs_of_nonneg (le_min ha hb)]
    rcases le_total w.re w.im with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]; linarith
    · rw [abs_of_nonneg (by linarith), min_eq_right h]; linarith
  · rcases le_total w.re w.im with h | h
    · apply Complex.ext <;> simp [fold, h]
    · apply Complex.ext <;> simp [fold, h]

/-- A half disc at a point of the boundary of a set, from a chart and a half disc in the chart. -/
theorem exists_halfDisc_of_chart {X : Type*} [TopologicalSpace X] {R : Set X} {y : X}
    {χ : OpenPartialHomeomorph X ℂ} (htgt : χ.target = ball 0 1) (h0 : χ.symm 0 = y) {q : ℂ → ℂ}
    (hqc : Continuous q) (hqi : InjOn q closedHalfDisc) (hq0 : q 0 = 0)
    (hqb : ∀ z ∈ closedHalfDisc, q z ∈ ball (0 : ℂ) 1)
    (hin : ∀ z ∈ closedHalfDisc, 0 < z.im → χ.symm (q z) ∈ R)
    (hax : ∀ z ∈ closedHalfDisc, z.im = 0 → χ.symm (q z) ∉ R)
    (hnear : ∀ᶠ w in 𝓝 0, χ.symm w ∈ R → w ∈ q '' closedHalfDisc) :
    ∃ η : ℂ → X, ContinuousOn η closedHalfDisc ∧ InjOn η closedHalfDisc ∧ η 0 = y ∧
      (∀ z ∈ closedHalfDisc, 0 < z.im → η z ∈ R) ∧
      (∀ z ∈ closedHalfDisc, z.im = 0 → η z ∈ frontier R) ∧
      ∀ᶠ x in 𝓝 y, x ∈ R → x ∈ η '' closedHalfDisc := by
  have hmaps : MapsTo q closedHalfDisc χ.target := fun z hz => htgt.symm ▸ hqb z hz
  have hcont : ContinuousOn (χ.symm ∘ q) closedHalfDisc :=
    χ.continuousOn_symm.comp hqc.continuousOn hmaps
  refine ⟨χ.symm ∘ q, hcont, χ.symm.injOn.comp hqi hmaps, by simp [hq0, h0], hin,
    fun z hz him => ⟨?_, fun h => hax z hz him (interior_subset h)⟩, ?_⟩
  · set g : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * z + (s : ℂ) * (Complex.I / 2)
    have hg : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s ∈ closedHalfDisc ∧ 0 < (g s).im := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      have h1 : 0 < (g s).im := by simp [g, him]; linarith [hs.1]
      refine ⟨⟨mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_), h1.le⟩, h1⟩
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hs.1, abs_of_pos (by linarith [hs.2])]
      have h2 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
      have h3 : ‖Complex.I / 2‖ = 1 / 2 := by simp
      rw [h3]
      nlinarith [hs.1, hs.2]
    have hlim : Tendsto g (𝓝[>] 0) (𝓝[closedHalfDisc] z) := tendsto_nhdsWithin_iff.2
      ⟨tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous g).tendsto' 0 z (by simp [g])),
        hg.mono fun s h => h.1⟩
    exact mem_closure_of_tendsto ((hcont z hz).tendsto.comp hlim)
      (hg.mono fun s h => hin _ h.1 h.2)
  · have h0t : (0 : ℂ) ∈ χ.target := by simp [htgt]
    have hy : y ∈ χ.source := h0 ▸ χ.map_target h0t
    have hχy : χ y = 0 := by rw [← h0, χ.right_inv h0t]
    have hlim : Tendsto χ (𝓝 y) (𝓝 0) := hχy ▸ χ.continuousAt hy
    filter_upwards [hlim.eventually hnear, χ.open_source.mem_nhds hy] with x hx hxs hxR
    obtain ⟨z, hz, hzx⟩ := hx (by rwa [χ.left_inv hxs])
    exact ⟨z, hz, by simp [hzx, χ.left_inv hxs]⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

namespace CurvePair

variable (P : CurvePair S d)

/-- The corners of one orbit have one region. -/
theorem cornerRegion_eq_of_mem_face {e a : P.Dart} (ha : a ∈ P.face e) :
    P.cornerRegion a = P.cornerRegion e := by
  obtain ⟨k, -, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq' ha
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, cornerRegion_next, ih
      (Equiv.Perm.SameCycle.pow_right (Equiv.Perm.SameCycle.refl _ _))]

variable [CompactSpace S] {e : P.Dart}
  (hR : Nonempty (P.cornerRegion e ≃ₜ ball (0 : ℂ) 1))

include hR in
/-- A side in a disc region is covered by an edge of its orbit. -/
theorem exists_mem_face_covers {c : Bool} {i : Fin d} {θ : ℝ} {v : Bool}
    (hnc : P.path c i θ ∉ P.crossings) (hs : P.side c i θ v = P.cornerRegion e) :
    ∃ a ∈ P.face e, P.Covers a c i θ v := by
  obtain ⟨a, ha, hea⟩ : e ∈ P.label c i θ v :=
    (P.label_eq_face_of_isDisc (x := P.cornerPoint e) hR rfl hnc hs).symm ▸
      Equiv.Perm.SameCycle.refl _ _
  exact ⟨a, hea.symm, ha⟩

include hR in
/-- A disc region without repeated crossings is on one side of each of its edges. -/
theorem side_not_ne {c : Bool} {i : Fin d} {θ : ℝ} {v : Bool}
    (hinj : (P.face e).InjOn Prod.fst) (hnc : P.path c i θ ∉ P.crossings)
    (hs : P.side c i θ v = P.cornerRegion e) : P.side c i θ (!v) ≠ P.cornerRegion e := by
  intro hs'
  obtain ⟨a, ha, hcov⟩ := P.exists_mem_face_covers hR hnc hs
  obtain ⟨b, hb, hcb⟩ := P.exists_mem_face_covers hR hnc hs'
  obtain rfl := hcb.unique hcov.flip
  have h1 : (a.1, a.2 - 1) ∈ P.face e := by
    have : P.dartMap.next (P.flipDart a) = (a.1, a.2 - 1) := by
      rw [dartMap_next, flipDart_flipDart]
    exact this ▸ Equiv.Perm.sameCycle_apply_right.2 hb
  exact absurd (congrArg Prod.snd (hinj h1 ha rfl))
    (by simp; decide)

omit [CompactSpace S] in
/-- A half of an edge chart lies in the region on that side. -/
theorem exists_halves {c : Bool} {i : Fin d} {θ : ℝ} (h : P.path c i θ ∉ P.crossings) :
    ∃ χ : OpenPartialHomeomorph S ℂ, χ.target = ball 0 1 ∧ χ.symm 0 = P.path c i θ ∧
      (∀ z ∈ ball (0 : ℂ) 1, z.im = 0 → χ.symm z ∉ P.off) ∧
      ∀ (v : Bool), ∀ z ∈ ball (0 : ℂ) 1, 0 < sgn v * z.im →
        χ.symm z ∈ P.off ∧ P.regionOf (χ.symm z) = P.side c i θ v := by
  obtain ⟨χ, ρ, hρ, hχ, htgt, h0, hax, hmem⟩ :=
    P.exists_edge_chart (mt P.path_mem_crossings_iff.2 h)
  have hoff : ∀ z ∈ ball (0 : ℂ) 1, χ.symm z ∈ P.off ↔ z.im ≠ 0 := fun z hz => by
    obtain ⟨h1, h2⟩ := hmem z hz
    rw [P.mem_off_iff, Bool.forall_bool]
    cases c <;> simp_all
  refine ⟨χ, htgt, h0, fun z hz him h' => (hoff z hz).1 h' him, fun v z hz hzv => ?_⟩
  have hsub : χ.symm '' {w | w ∈ ball (0 : ℂ) 1 ∧ 0 < sgn v * w.im} ⊆ P.off := by
    rintro _ ⟨w, ⟨hw, hwv⟩, rfl⟩
    exact (hoff w hw).2 fun h' => by simp [h'] at hwv
  refine ⟨hsub ⟨z, ⟨hz, hzv⟩, rfl⟩, (P.side_eq ((convex_halfDisc v).isPreconnected.image _
    (χ.continuousOn_symm.mono (htgt ▸ sep_subset _ _))) hsub ⟨z, ⟨hz, hzv⟩, rfl⟩ ?_).symm⟩
  filter_upwards [P.eventually_side_of_axis hχ htgt (u := 1) norm_one hρ.ne'
    (fun t ht => by rw [mul_one]; exact hax t ht) (s := 0) (by simp) v] with ε ⟨w, hw, hwq, hwpos⟩
  rw [map_one, one_mul, mul_right_comm] at hwpos
  rw [mul_zero, add_zero] at hwq
  exact ⟨w, ⟨hw, pos_of_mul_pos_left hwpos (inv_pos.2 hρ).le⟩, hwq⟩

omit [CompactSpace S] in
/-- A point off the curves is no boundary point of a region. -/
theorem not_mem_off_of_mem_frontier {x q : S} (hq : q ∈ frontier (P.regionOf x)) : q ∉ P.off :=
  fun hoff => by
    rw [(P.isOpen_regionOf x).frontier_eq] at hq
    rcases P.mem_union_of_mem_closure_regionOf hq.1 hq.2 with h | h
    exacts [(P.mem_off_iff.1 hoff) false h, (P.mem_off_iff.1 hoff) true h]

include hR in
/-- The boundary of a disc region at a point of a curve off the crossings. -/
theorem exists_side_of_mem_frontier {c : Bool} {i : Fin d} {θ : ℝ}
    (hnc : P.path c i θ ∉ P.crossings) (hy : P.path c i θ ∈ frontier (P.cornerRegion e)) :
    ∃ v, P.side c i θ v = P.cornerRegion e ∧
      ∃ a ∈ P.face e, P.Covers a c i θ v := by
  obtain ⟨χ, htgt, h0, hreal, hhalf⟩ := P.exists_halves hnc
  have hN : χ.symm '' ball 0 1 ∈ 𝓝 (P.path c i θ) :=
    (χ.isOpen_image_symm_of_subset_target isOpen_ball htgt.ge).mem_nhds
      ⟨0, mem_ball_self one_pos, h0⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hzR⟩ := mem_closure_iff_nhds.1 hy.1 _ hN
  obtain ⟨v, hv⟩ := exists_sgn_mul_pos fun him =>
    hreal z hz him (connectedComponentIn_subset _ _ hzR)
  have hs : P.side c i θ v = P.cornerRegion e := by
    rw [← (hhalf v z hz hv).2]
    exact (connectedComponentIn_eq hzR).symm
  exact ⟨v, hs, P.exists_mem_face_covers hR hnc hs⟩

omit [CompactSpace S] in
/-- At a crossing of its boundary a region has a corner. -/
theorem exists_corner_of_mem_frontier {p : P.Crossing} {x : S}
    (hy : (p : S) ∈ closure (P.regionOf x)) : ∃ j, P.cornerRegion (p, j) = P.regionOf x := by
  set F := P.frame p
  have hN : F.chart.symm '' ball 0 1 ∈ 𝓝 (p : S) :=
    (F.chart.isOpen_image_symm_of_subset_target isOpen_ball F.target_eq.ge).mem_nhds
      ⟨0, mem_ball_self one_pos, F.symm_zero⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hzR⟩ := mem_closure_iff_nhds.1 hy _ hN
  obtain ⟨_, hoff⟩ := connectedComponentIn_nonempty_iff.2
    (connectedComponentIn_subset _ _ hzR)
  have hoff' := connectedComponentIn_subset _ _ hzR
  rw [P.mem_off_iff, Bool.forall_bool] at hoff'
  obtain ⟨h1, h2⟩ := F.mem_union_iff z hz
  obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz)
    (fun h => hoff'.2 (h2.2 h)) (fun h => hoff'.1 (h1.2 h))
  exact ⟨j, (connectedComponentIn_eq (P.quarter_subset_cornerRegion (p, j) ⟨z, hj, rfl⟩)).trans
    (connectedComponentIn_eq hzR).symm⟩

include hR in
/-- **The boundary of a disc region** consists of the edges of its orbit. -/
theorem frontier_cornerRegion :
    frontier (P.cornerRegion e) = ⋃ a ∈ P.face e, P.edgePath a '' Icc 0 1 := by
  refine Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun a ha => ?_)
  · by_cases hc : y ∈ P.crossings
    · obtain ⟨j, hj⟩ := P.exists_corner_of_mem_frontier (p := ⟨y, hc⟩) hy.1
      refine mem_iUnion₂.2 ⟨(⟨y, hc⟩, j), P.sameCycle_of_isDisc hR rfl hj, 0,
        left_mem_Icc.2 zero_le_one, ?_⟩
      simp
    · obtain ⟨c, hyc⟩ : ∃ c, y ∈ P.union c := by
        have h := P.not_mem_off_of_mem_frontier hy
        rw [P.mem_off_iff, not_forall] at h
        exact h.imp fun _ => not_not.1
      obtain ⟨i, θ, rfl⟩ := P.exists_path_eq hyc
      obtain ⟨v, -, a, ha, rfl, rfl, rfl, u, hu, hexp⟩ := P.exists_side_of_mem_frontier hR hc hy
      refine mem_iUnion₂.2 ⟨a, ha, u / P.len a, ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg hu.1.le (P.len_spec a).1.le
      · exact (div_le_one (P.len_spec a).1).2 hu.2.le
      · rw [edgePath, mul_div_cancel₀ _ (P.len_spec a).1.ne']
        exact P.path_congr hexp
  · have hin : P.edgePath a '' Ioo 0 1 ⊆ frontier (P.cornerRegion e) := by
      rintro _ ⟨t, ht, rfl⟩
      have hl := (P.len_spec a).1
      have hside := P.side_edge a (u := P.len a * t)
        ⟨mul_pos hl ht.1, mul_lt_of_lt_one_right hl ht.2⟩ (P.forward a)
      rw [if_pos rfl, P.cornerRegion_eq_of_mem_face ha] at hside
      have hmem := mem_connectedComponentIn (P.cornerPoint_mem_off e)
      change P.cornerPoint e ∈ P.cornerRegion e at hmem
      rw [← hside] at hmem
      refine ⟨mem_closure_of_tendsto (P.tendsto_sidePoint _ _ _ _) hmem.2, fun h => ?_⟩
      exact (P.mem_off_iff.1 (connectedComponentIn_subset _ _ (interior_subset h))) _
        (P.edgePath_mem_union a t)
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact (image_closure_subset_closure_image (P.continuous_edgePath a)).trans
      (closure_minimal hin isClosed_frontier)

include hR in
/-- **The half discs at the boundary** of a disc region without repeated crossings. -/
theorem exists_halfDisc_of_mem_frontier (hinj : (P.face e).InjOn Prod.fst) {y : S}
    (hy : y ∈ frontier (P.cornerRegion e)) :
    ∃ η : ℂ → S, ContinuousOn η closedHalfDisc ∧ InjOn η closedHalfDisc ∧ η 0 = y ∧
      (∀ z ∈ closedHalfDisc, 0 < z.im → η z ∈ P.cornerRegion e) ∧
      (∀ z ∈ closedHalfDisc, z.im = 0 → η z ∈ frontier (P.cornerRegion e)) ∧
      ∀ᶠ x in 𝓝 y, x ∈ P.cornerRegion e → x ∈ η '' closedHalfDisc := by
  by_cases hc : y ∈ P.crossings
  · obtain ⟨j, hj⟩ := P.exists_corner_of_mem_frontier (p := ⟨y, hc⟩) hy.1
    set p : P.Crossing := ⟨y, hc⟩
    set F := P.frame p
    have hdir : ‖dir j‖ = 1 := by simp [dir]
    have hd0 : dir j ≠ 0 := fun h => by simp [h] at hdir
    set q : ℂ → ℂ := fun z => dir j * (fold z / 4) with hq
    have hqc : Continuous q := by
      have := continuous_fold
      fun_prop
    have hb : ∀ z ∈ closedHalfDisc, q z ∈ ball (0 : ℂ) 1 := fun z hz => by
      have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
      rw [mem_ball_zero_iff, hq, norm_mul, hdir, one_mul, norm_div,
        show ‖(4 : ℂ)‖ = 4 by simp]
      linarith [(fold_spec hz.2).1]
    have hco : ∀ z, conj (dir j) * q z = fold z / 4 := fun z => by
      rw [hq, ← mul_assoc, conj_dir_mul_dir, one_mul]
    refine exists_halfDisc_of_chart F.target_eq F.symm_zero hqc
      (fun z _ w _ h => injective_fold ((div_left_inj' (by norm_num)).1
        (mul_left_cancel₀ hd0 h))) (by simp [hq, fold, Complex.ext_iff]) hb
      (fun z hz him => ?_) (fun z hz him hmem => ?_) ?_
    · rw [show P.cornerRegion e = P.cornerRegion (p, j) from hj.symm]
      refine P.quarter_subset_cornerRegion (p, j) ⟨_, mem_sector_iff_dir.2 ⟨hb z hz, ?_⟩, rfl⟩
      rw [hco]
      simpa using (fold_spec hz.2).2.1 him
    · have hoff := connectedComponentIn_subset _ _ hmem
      rw [P.mem_off_iff, Bool.forall_bool] at hoff
      obtain ⟨h1, h2⟩ := F.mem_union_iff _ (hb z hz)
      have hqz : q z = dir j * (fold z / 4) := rfl
      rcases (fold_spec hz.2).2.2 him with h | h <;>
        rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        simp [hqz, dir, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
          show (3 : ZMod 4).val = 3 from rfl, pow_succ, h] at h1 h2 hoff <;>
        tauto
    · filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 8 by norm_num)] with w hw hwR
      rw [mem_ball_zero_iff] at hw
      have hw1 : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
      have hoff := connectedComponentIn_subset _ _ hwR
      rw [P.mem_off_iff, Bool.forall_bool] at hoff
      obtain ⟨h1, h2⟩ := F.mem_union_iff w hw1
      obtain ⟨k, hk⟩ := Manifold3.exists_mem_sector (by linarith)
        (fun h => hoff.2 (h2.2 h)) (fun h => hoff.1 (h1.2 h))
      have hkR : P.cornerRegion (p, k) = P.cornerRegion e :=
        (connectedComponentIn_eq (P.quarter_subset_cornerRegion (p, k) ⟨w, hk, rfl⟩)).trans
          (connectedComponentIn_eq hwR).symm
      obtain rfl : k = j := congrArg Prod.snd
        (hinj (P.sameCycle_of_isDisc hR rfl hkR) (P.sameCycle_of_isDisc hR rfl hj) rfl)
      obtain ⟨-, hre, him⟩ := mem_sector_iff_dir.1 hk
      obtain ⟨z, hz, hzw⟩ := exists_fold_eq (w := 4 * (conj (dir k) * w)) (by simpa using hre.le)
        (by simpa using him.le) (by
          rw [norm_mul, norm_mul, Complex.norm_conj, hdir, one_mul, show ‖(4 : ℂ)‖ = 4 by simp]
          linarith)
      refine ⟨z, hz, ?_⟩
      rw [hq]
      simp only
      rw [hzw, mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0), ← mul_assoc,
        mul_comm (dir k), conj_dir_mul_dir, one_mul]
  · obtain ⟨c, hyc⟩ : ∃ c, y ∈ P.union c := by
      have h := P.not_mem_off_of_mem_frontier hy
      rw [P.mem_off_iff, not_forall] at h
      exact h.imp fun _ => not_not.1
    obtain ⟨i, θ, rfl⟩ := P.exists_path_eq hyc
    obtain ⟨v, hv, -⟩ := P.exists_side_of_mem_frontier hR hc hy
    obtain ⟨χ, htgt, h0, hreal, hhalf⟩ := P.exists_halves hc
    set q : ℂ → ℂ := fun z => ((sgn v / 2 : ℝ) : ℂ) * z with hq
    have hb : ∀ z ∈ closedHalfDisc, q z ∈ ball (0 : ℂ) 1 := fun z hz => by
      have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
      rw [mem_ball_zero_iff, hq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      cases v <;> simp <;> linarith
    have hne : ((sgn v / 2 : ℝ) : ℂ) ≠ 0 := by simp [sgn_ne_zero]
    refine exists_halfDisc_of_chart htgt h0 (by fun_prop)
      (fun z _ w _ h => mul_left_cancel₀ hne h) (by simp) hb
      (fun z hz him => ?_) (fun z hz him hmem => ?_) ?_
    · obtain ⟨hoff, hreg⟩ := hhalf v (q z) (hb z hz)
        (by cases v <;> simp [hq] <;> linarith)
      rw [← hv, ← hreg]
      exact mem_connectedComponentIn hoff
    · exact hreal (q z) (hb z hz) (by simp [hq, him]) (connectedComponentIn_subset _ _ hmem)
    · filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw hwR
      rw [mem_ball_zero_iff] at hw
      have hw1 : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
      obtain ⟨v', hv'⟩ := exists_sgn_mul_pos fun him =>
        hreal w hw1 him (connectedComponentIn_subset _ _ hwR)
      obtain rfl : v' = v := by
        by_contra hne'
        refine P.side_not_ne hR hinj hc hv ?_
        rw [← Bool.eq_not.2 hne', ← (hhalf v' w hw1 hv').2]
        exact (connectedComponentIn_eq hwR).symm
      refine ⟨((2 * sgn v' : ℝ) : ℂ) * w, ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        cases v' <;> simp <;> linarith
      · show 0 ≤ (((2 * sgn v' : ℝ) : ℂ) * w).im
        rw [Complex.im_ofReal_mul, mul_assoc]
        linarith
      · cases v' <;> simp
        ring

include hR in
/-- A disc region without repeated crossings is not dense. -/
theorem closure_cornerRegion_ne_univ (hinj : (P.face e).InjOn Prod.fst) :
    closure (P.cornerRegion e) ≠ univ := by
  have hnc : P.edgePath e (1 / 2) ∉ P.crossings :=
    P.edgePath_not_mem_crossings e ⟨by norm_num, by norm_num⟩
  have hs := P.side_edge e (u := P.len e * (1 / 2))
    ⟨by linarith [(P.len_spec e).1], by linarith [(P.len_spec e).1]⟩ (P.forward e)
  rw [if_pos rfl] at hs
  obtain ⟨χ, htgt, -, -, hhalf⟩ := P.exists_halves hnc
  set w := !P.forward e
  have hne := P.side_not_ne hR hinj hnc hs
  set H := χ.symm '' {z | z ∈ ball (0 : ℂ) 1 ∧ 0 < sgn w * z.im}
  have hHo : IsOpen H :=
    χ.isOpen_image_symm_of_subset_target (isOpen_halfDisc w) (htgt ▸ sep_subset _ _)
  have hpt : ((sgn w / 2 : ℝ) : ℂ) * Complex.I ∈ {z | z ∈ ball (0 : ℂ) 1 ∧ 0 < sgn w * z.im} := by
    cases w <;> simp <;> norm_num
  intro huniv
  obtain ⟨_, hxR, z, hz, rfl⟩ := dense_iff_closure_eq.2 huniv |>.inter_open_nonempty H hHo
    ⟨_, _, hpt, rfl⟩ |>.mono (inter_comm H _).subset
  exact hne ((hhalf w z hz.1 hz.2).2.symm.trans (connectedComponentIn_eq hxR).symm)

end CurvePair

end FloerAnalysis.Cells
