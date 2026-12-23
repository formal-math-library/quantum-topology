/-
A tube about the divisor of a point in a symmetric product, and the coordinate across it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic

/-!
# A tube about the divisor of a point

For a small radius `ρ` the unordered tuples with one point within `ρ` of `p`, in the chart at
`p`, and the other points farther away form an open set, on which the coordinate of the near
point is a continuous function that cuts out the divisor of `p` and in which the near point can
be moved freely over the disc.  The winding of this coordinate is the winding about the divisor.

## Main definitions

* `FloerAnalysis.DivisorAvoid.tube`: the tube.
* `FloerAnalysis.DivisorAvoid.coordinate`: the coordinate of the near point.
* `FloerAnalysis.DivisorAvoid.replace`: the near point moved to a given coordinate.

## Main results

* `FloerAnalysis.DivisorAvoid.eventually_mem_tube`: a tuple with exactly one point at `p` lies in
  all small tubes.
* `FloerAnalysis.DivisorAvoid.hasWinding_coordinate`: the coordinate winds as often as the disk.
-/

noncomputable section

namespace FloerAnalysis.DivisorAvoid

open Set Metric Function HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.DivisorLift
open Filter hiding mk map
open SymmetricProductSpace
open scoped Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (p : S) (ρ : ℝ)

/-- The coordinate about `p` in the chart at `p`. -/
def offset (y : S) : ℂ := chartAt ℂ p y - chartAt ℂ p p

/-- The points within `ρ` of `p` in the chart at `p`. -/
def near : Set S := {y | y ∈ (chartAt ℂ p).source ∧ ‖offset p y‖ < ρ}

/-- The points outside the closed disc of radius `ρ` about `p`. -/
def far : Set S := ((chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) ρ)ᶜ

/-- The point with the coordinate `w` about `p`. -/
def point (w : ℂ) : S := (chartAt ℂ p).symm (chartAt ℂ p p + w)

open Classical in
/-- A vector on the line of a point: `pointPair` near `p`, scaled to first coordinate one away
from `p`. -/
def vec (y : S) : ℂ × ℂ :=
  if y ∈ near p ρ then pointPair p y else (1, (pointPair p y).2 / (pointPair p y).1)

/-- The tube: one point within `ρ` of `p`, the others farther away. -/
def tube : Set (SymmetricProductSpace S d) :=
  mk '' {P | ∃ i, P i ∈ near p ρ ∧ ∀ k, k ≠ i → P k ∈ far p ρ}

/-- The coordinate of the near point of an unordered tuple of the tube. -/
def coordinate (s : SymmetricProductSpace S d) : ℂ :=
  ((points s).map fun y => (vec p ρ y).1).prod

open Classical in
/-- The unordered tuple with the points near `p` moved to the coordinate `w`. -/
def replace (s : SymmetricProductSpace S d) (w : ℂ) : SymmetricProductSpace S d :=
  map (fun y => if y ∈ near p ρ then point p w else y) s

variable {p ρ}

/-- Small discs lie in the target of the chart. -/
theorem closedBall_subset_target (hρ : ρ ≤ radius p) :
    closedBall (chartAt ℂ p p) ρ ⊆ (chartAt ℂ p).target :=
  (closedBall_subset_closedBall hρ).trans (exists_radius p).choose_spec.2

/-- A small coordinate is in the target of the chart. -/
theorem add_mem_target {w : ℂ} (hw : ‖w‖ ≤ radius p) :
    chartAt ℂ p p + w ∈ (chartAt ℂ p).target :=
  closedBall_subset_target le_rfl (by simpa [mem_closedBall, dist_eq_norm] using hw)

/-- The point with a small coordinate is in the chart and has that coordinate. -/
theorem point_spec {w : ℂ} (hw : ‖w‖ ≤ radius p) :
    point p w ∈ (chartAt ℂ p).source ∧ offset p (point p w) = w :=
  ⟨(chartAt ℂ p).map_target (add_mem_target hw),
    by rw [offset, point, (chartAt ℂ p).right_inv (add_mem_target hw), add_sub_cancel_left]⟩

/-- A point of the chart is the point with its coordinate. -/
theorem point_offset {y : S} (hy : y ∈ (chartAt ℂ p).source) : point p (offset p y) = y := by
  rw [point, offset, add_sub_cancel, (chartAt ℂ p).left_inv hy]

/-- The coordinate vanishes only at the point. -/
theorem offset_eq_zero_iff {y : S} (hy : y ∈ (chartAt ℂ p).source) : offset p y = 0 ↔ y = p :=
  ⟨fun h => (chartAt ℂ p).injOn hy (mem_chart_source ℂ p) (sub_eq_zero.1 h),
    fun h => by rw [h, offset, sub_self]⟩

/-- Far means: farther than `ρ` if in the chart at all. -/
theorem mem_far_iff (hρ : ρ ≤ radius p) {y : S} :
    y ∈ far p ρ ↔ (y ∈ (chartAt ℂ p).source → ρ < ‖offset p y‖) := by
  refine ⟨fun h hy => not_le.1 fun hle => h ⟨chartAt ℂ p y, ?_, (chartAt ℂ p).left_inv hy⟩, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    exact hle
  · rintro h ⟨z, hz, rfl⟩
    have hzt := closedBall_subset_target hρ hz
    have := h ((chartAt ℂ p).map_target hzt)
    rw [offset, (chartAt ℂ p).right_inv hzt] at this
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith

/-- The point itself is near. -/
theorem self_mem_near (hρ : 0 < ρ) : p ∈ near p ρ :=
  ⟨mem_chart_source ℂ p, by simpa [offset] using hρ⟩

/-- Far points are not near. -/
theorem notMem_near_of_mem_far (hρ : ρ ≤ radius p) {y : S} (h : y ∈ far p ρ) :
    y ∉ near p ρ := fun hn => ((mem_far_iff hρ).1 h hn.1).not_gt hn.2

/-- Far points are not the point. -/
theorem ne_of_mem_far (hρ0 : 0 < ρ) (hρ : ρ ≤ radius p) {y : S} (h : y ∈ far p ρ) : y ≠ p :=
  fun he => notMem_near_of_mem_far hρ h (he ▸ self_mem_near hρ0)

/-- The near points form an open set. -/
theorem isOpen_near : IsOpen (near p ρ) := by
  have : near p ρ =
      (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' ball (chartAt ℂ p p) ρ := by
    ext y
    simp [near, offset, dist_eq_norm]
  rw [this]
  exact (chartAt ℂ p).isOpen_inter_preimage isOpen_ball

/-- The far points form an open set. -/
theorem isOpen_far [T2Space S] (hρ : ρ ≤ radius p) : IsOpen (far p ρ) :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ p).continuousOn_symm.mono (closedBall_subset_target hρ))).isClosed.isOpen_compl

/-- Every vector on a line is a non-zero multiple of the one of `vec`. -/
theorem exists_pointPair_eq_smul (hρ : 0 < ρ) (y : S) :
    ∃ a : ℂ, a ≠ 0 ∧ pointPair p y = a • vec p ρ y := by
  by_cases h : y ∈ near p ρ
  · exact ⟨1, one_ne_zero, by rw [vec, if_pos h, one_smul]⟩
  · have hne : (pointPair p y).1 ≠ 0 := fun h0 =>
      h ((pointPair_fst_eq_zero_iff p).1 h0 ▸ self_mem_near hρ)
    refine ⟨_, hne, ?_⟩
    rw [vec, if_neg h, Prod.smul_mk, smul_eq_mul, mul_one, smul_eq_mul, mul_div_cancel₀ _ hne]

/-- The vector is continuous on the near and on the far points. -/
theorem continuousOn_vec [T2Space S] (hρ0 : 0 < ρ) (hρ : ρ ≤ radius p) :
    ContinuousOn (vec p ρ) (near p ρ ∪ far p ρ) := by
  rintro y (hy | hy) <;> refine ContinuousAt.continuousWithinAt ?_
  · refine (((continuousOn_pointPair p).continuousAt
      ((chartAt ℂ p).open_source.mem_nhds hy.1))).congr ?_
    filter_upwards [isOpen_near.mem_nhds hy] with z hz
    rw [vec, if_pos hz]
  · by_cases hys : y ∈ (chartAt ℂ p).source
    · have hc := (continuousOn_pointPair p).continuousAt ((chartAt ℂ p).open_source.mem_nhds hys)
      have hne : (pointPair p y).1 ≠ 0 := fun h0 =>
        ne_of_mem_far hρ0 hρ hy ((pointPair_fst_eq_zero_iff p).1 h0)
      refine ((continuousAt_const (y := (1 : ℂ))).prodMk (hc.snd.div hc.fst hne)).congr ?_
      filter_upwards [(isOpen_far hρ).mem_nhds hy] with z hz
      rw [vec, if_neg (notMem_near_of_mem_far hρ hz), Pi.div_apply]
    · refine (continuousAt_const (y := ((1 : ℂ), (0 : ℂ)))).congr ?_
      filter_upwards [(isOpen_far hρ).mem_nhds hy,
        (isClosed_core p).isOpen_compl.mem_nhds fun h => hys (core_subset p h)] with z hz hzc
      rw [vec, if_neg (notMem_near_of_mem_far hρ hz), pointPair]
      split_ifs with hzs
      · rw [max_eq_right (by linarith [radius_lt_of_notMem_core p hzs hzc])]
        simp
      · simp

/-- Membership in the tube does not depend on the order. -/
theorem mk_mem_tube {P : Fin d → S} :
    mk P ∈ tube p ρ ↔ ∃ i, P i ∈ near p ρ ∧ ∀ k, k ≠ i → P k ∈ far p ρ := by
  refine ⟨?_, fun h => ⟨P, h, rfl⟩⟩
  rintro ⟨Q, ⟨i, hi, hk⟩, hQ⟩
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff Q P).1 hQ
  exact ⟨σ.symm i, by simpa using hi, fun k hki => hk _ fun h => hki (by simp [← h])⟩

/-- The entries of a tuple of the tube are near or far. -/
theorem mem_near_union_far {P : Fin d → S} (h : mk P ∈ tube p ρ) (k : Fin d) :
    P k ∈ near p ρ ∪ far p ρ := by
  obtain ⟨i, hi, hk⟩ := mk_mem_tube.1 h
  rcases eq_or_ne k i with rfl | hne
  · exact Or.inl hi
  · exact Or.inr (hk k hne)

/-- The tube is open. -/
theorem isOpen_tube [T2Space S] (hρ : ρ ≤ radius p) :
    IsOpen (tube p ρ : Set (SymmetricProductSpace S d)) := by
  refine isOpenMap_mk _ ?_
  have : {P : Fin d → S | ∃ i, P i ∈ near p ρ ∧ ∀ k, k ≠ i → P k ∈ far p ρ} =
      ⋃ i, (fun P : Fin d → S => P i) ⁻¹' near p ρ ∩
        ⋂ (k : Fin d) (_ : k ≠ i), (fun P : Fin d → S => P k) ⁻¹' far p ρ := by
    ext P
    simp
  rw [this]
  exact isOpen_iUnion fun i => (isOpen_near.preimage (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      (isOpen_far hρ).preimage (continuous_apply k))

/-- A tuple with exactly one entry at the point lies in all small tubes. -/
theorem eventually_mem_tube {P : Fin d → S} (h : ∃! k, P k = p) :
    ∀ᶠ ρ in 𝓝[>] 0, mk P ∈ tube p ρ := by
  obtain ⟨i, hi, huniq⟩ := h
  have hk : ∀ k, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), k ≠ i → P k ∈ far p ρ := fun k => by
    by_cases hki : k = i
    · exact .of_forall fun _ h => absurd hki h
    have hrad : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ radius p :=
      (eventually_le_nhds (radius_pos p)).filter_mono nhdsWithin_le_nhds
    by_cases hs : P k ∈ (chartAt ℂ p).source
    · have hpos : 0 < ‖offset p (P k)‖ := norm_pos_iff.2 fun h0 =>
        hki (huniq k ((offset_eq_zero_iff hs).1 h0))
      filter_upwards [hrad, (eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds]
        with r hr hlt _
      exact (mem_far_iff hr).2 fun _ => hlt
    · filter_upwards [hrad] with r hr _
      exact (mem_far_iff hr).2 fun h => absurd h hs
  filter_upwards [eventually_all.2 hk, self_mem_nhdsWithin] with r hr hr0
  exact mk_mem_tube.2 ⟨i, hi ▸ self_mem_near hr0, hr⟩

/-- The coordinate of a class is the product of the first coordinates of its entries. -/
theorem coordinate_mk (P : Fin d → S) :
    coordinate p ρ (mk P) = ∏ k, (vec p ρ (P k)).1 := by
  rw [coordinate, points_mk, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

/-- On the tube the coordinate is that of the near entry. -/
theorem coordinate_mk_eq (hρ : ρ ≤ radius p) {P : Fin d → S} {i : Fin d}
    (hi : P i ∈ near p ρ) (hk : ∀ k, k ≠ i → P k ∈ far p ρ) :
    coordinate p ρ (mk P) = offset p (P i) := by
  rw [coordinate_mk, Finset.prod_eq_single i
    (fun k _ hki => by rw [vec, if_neg (notMem_near_of_mem_far hρ (hk k hki))])
    (fun h => absurd (Finset.mem_univ i) h), vec, if_pos hi, pointPair, if_pos hi.1]
  rfl

/-- The coordinate is continuous on the tube. -/
theorem continuousOn_coordinate [T2Space S] (hρ0 : 0 < ρ) (hρ : ρ ≤ radius p) :
    ContinuousOn (coordinate p ρ : SymmetricProductSpace S d → ℂ) (tube p ρ) := by
  refine (continuousOn_iff_comp_mk (isOpen_tube hρ)).2 (ContinuousOn.congr ?_
    fun P _ => coordinate_mk P)
  exact continuousOn_finsetProd _ fun k _ => continuous_fst.comp_continuousOn
    ((continuousOn_vec hρ0 hρ).comp (continuous_apply k).continuousOn
      fun P hP => mem_near_union_far hP k)

/-- The coordinate stays within the radius. -/
theorem norm_coordinate_lt (hρ : ρ ≤ radius p) {s : SymmetricProductSpace S d}
    (hs : s ∈ tube p ρ) : ‖coordinate p ρ s‖ < ρ := by
  obtain ⟨P, ⟨i, hi, hk⟩, rfl⟩ := hs
  rw [coordinate_mk_eq hρ hi hk]
  exact hi.2

/-- Moving the near point to its own coordinate changes nothing. -/
theorem replace_coordinate (hρ : ρ ≤ radius p) {s : SymmetricProductSpace S d}
    (hs : s ∈ tube p ρ) : replace p ρ s (coordinate p ρ s) = s := by
  obtain ⟨P, ⟨i, hi, hk⟩, rfl⟩ := hs
  refine (map_congr (g := fun y => y) fun y hy => ?_).trans (map_id' _)
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hy
  rcases eq_or_ne k i with rfl | hne
  · rw [if_pos hi, coordinate_mk_eq hρ hi hk, point_offset hi.1]
  · rw [if_neg (notMem_near_of_mem_far hρ (hk k hne))]

/-- The moved tuple meets the divisor exactly at coordinate zero. -/
theorem mem_points_replace_iff (hρ0 : 0 < ρ) (hρ : ρ ≤ radius p)
    {s : SymmetricProductSpace S d} (hs : s ∈ tube p ρ) {w : ℂ} (hw : ‖w‖ < ρ) :
    p ∈ points (replace p ρ s w) ↔ w = 0 := by
  obtain ⟨P, ⟨i, hi, hk⟩, rfl⟩ := hs
  have hpt := point_spec (p := p) (hw.le.trans hρ)
  rw [replace, map_mk, mem_points_mk]
  refine ⟨fun ⟨k, hkp⟩ => ?_, fun h => ⟨i, ?_⟩⟩
  · rcases eq_or_ne k i with rfl | hne
    · rw [Function.comp_apply, if_pos hi] at hkp
      rw [← hpt.2, hkp, offset, sub_self]
    · rw [Function.comp_apply, if_neg (notMem_near_of_mem_far hρ (hk k hne))] at hkp
      exact absurd hkp (ne_of_mem_far hρ0 hρ (hk k hne))
  · rw [Function.comp_apply, if_pos hi]
    exact (offset_eq_zero_iff hpt.1).1 (hpt.2.trans h)

/-- Moving the near point is continuous. -/
theorem continuousOn_replace [T2Space S] (hρ : ρ ≤ radius p) :
    ContinuousOn (fun q : SymmetricProductSpace S d × ℂ => replace p ρ q.1 q.2)
      (tube p ρ ×ˢ ball 0 ρ) := by
  refine ((isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap.continuousOn_isOpen_iff
    ((isOpen_tube hρ).prod isOpen_ball)).2 ?_
  classical
  refine ContinuousOn.congr (f := fun q : (Fin d → S) × ℂ =>
    mk fun k => if q.1 k ∈ near p ρ then point p q.2 else q.1 k) ?_ fun q _ => ?_
  · refine mk.continuous.comp_continuousOn (continuousOn_pi.2 fun k => ?_)
    rintro ⟨P, w⟩ ⟨hP, hw⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hk : Continuous fun q : (Fin d → S) × ℂ => q.1 k :=
      (continuous_apply k).comp continuous_fst
    rcases mem_near_union_far hP k with h | h
    · refine (ContinuousAt.comp (g := point p) ?_ continuous_snd.continuousAt).congr ?_
      · exact ((chartAt ℂ p).continuousAt_symm (add_mem_target
          ((mem_ball_zero_iff.1 hw).le.trans hρ))).comp
            (continuous_const.add continuous_id).continuousAt
      · filter_upwards [hk.continuousAt.preimage_mem_nhds (isOpen_near.mem_nhds h)] with q hq
        exact (if_pos hq).symm
    · refine hk.continuousAt.congr ?_
      filter_upwards [hk.continuousAt.preimage_mem_nhds ((isOpen_far hρ).mem_nhds h)] with q hq
      exact (if_neg (notMem_near_of_mem_far hρ hq)).symm
  · exact map_mk _ _

variable [RiemannSurface S] [Nonempty S]

omit [Nonempty S] in
/-- Along a disk in the tube the coordinate winds as often as the disk about the divisor. -/
theorem hasWinding_coordinate (hρ0 : 0 < ρ) (hρ : ρ ≤ radius p)
    {f : ℂ → SymmetricProductSpace S d} (hf : ContinuousOn f (closedBall 0 1))
    (hmem : MapsTo f (closedBall 0 1) (tube p ρ)) {n : ℤ} (h : HasDiscWinding mk p f n) :
    HasWinding (fun z => coordinate p ρ (f z)) n := by
  obtain ⟨G, hG, hGl, hGw⟩ := h
  set V : SymmetricProductSpace S d → Fin (d + 1) → ℂ :=
    fun s => tupleVec fun k => vec p ρ (surjInv mk_surjective s k) with hV
  have hVmk : ∀ P : Fin d → S, V (mk P) = tupleVec fun k => vec p ρ (P k) := fun P => by
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff P (surjInv mk_surjective (mk P))).1
      (surjInv_eq mk_surjective _).symm
    simp only [hV, hσ]
    exact tupleVec_comp_perm (fun k => vec p ρ (P k)) σ
  have hVc : ContinuousOn V (tube p ρ) := by
    refine (continuousOn_iff_comp_mk (isOpen_tube hρ)).2 (ContinuousOn.congr ?_ fun P _ => hVmk P)
    exact continuous_tupleVec.comp_continuousOn (continuousOn_pi.2 fun k =>
      (continuousOn_vec hρ0 hρ).comp (continuous_apply k).continuousOn
        fun P hP => mem_near_union_far hP k)
  have hline : ∀ P : Fin d → S, ∃ a : ℂ, a ≠ 0 ∧ V (mk P) = a • coordVec p P := fun P => by
    choose a ha hvec using fun k => exists_pointPair_eq_smul (p := p) hρ0 (P k)
    refine ⟨(∏ k, a k)⁻¹, inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => ha k), ?_⟩
    rw [hVmk, coordVec, show (fun k => pointPair p (P k)) = fun k => a k • vec p ρ (P k) from
      funext hvec, tupleVec_smul, smul_smul,
      inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun k _ => ha k), one_smul]
  have hzero : ∀ s : SymmetricProductSpace S d, V s 0 = coordinate p ρ s := fun s => by
    obtain ⟨P, rfl⟩ := mk_surjective s
    rw [hVmk, tupleVec_zero, coordinate_mk]
  have hsec : ∀ z : ℂ, ∀ P : Fin d → S, mk P = f z → ∃ a : ℂ, a ≠ 0 ∧ V (f z) = a • coordVec p P :=
    fun z P hP => hP ▸ hline P
  have hne : ∀ z : ℂ, ‖z‖ = 1 → coordinate p ρ (f z) ≠ 0 := fun z hz h0 => by
    have h1 := (apply_zero_eq_zero_iff p mk_surjective (hsec z)).1 ((hzero _).trans h0)
    exact hGw.ne_zero hz ((apply_zero_eq_zero_iff p mk_surjective
      (hGl z (mem_closedBall_zero_iff.2 hz.le))).2 h1)
  obtain ⟨m, hm⟩ := exists_hasWinding (g := fun z => coordinate p ρ (f z))
    (((continuousOn_coordinate hρ0 hρ).comp hf hmem).mono sphere_subset_closedBall) hne
  have hV' : HasDiscWinding mk p f m :=
    ⟨fun z => V (f z), hVc.comp hf hmem, fun z _ => hsec z,
      hm.congr fun z _ => (hzero _).symm⟩
  obtain rfl : n = m := HasDiscWinding.unique mk_surjective ⟨G, hG, hGl, hGw⟩ hV'
  exact hm

end FloerAnalysis.DivisorAvoid
