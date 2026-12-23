/-
A region of a stage that is not a disc, cut along a curve.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.BandBox
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Pushed
import Canon.Bridge.Proofs.Sutured.Nice.PairSystem
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CapRegion

/-!
# A region cut along a curve

A region with closure in the surface that is not a disc has a curve in it such that each part off
the curve leaves the region.  Off the curves and this one each part of the region comes close to a
crossing, so to points of either family alone, for one of them off the completed edges.

## Main results

* `Sutured.Nice.Stage.exists_cutCurve`.
* `Sutured.Nice.Stage.exists_mem_closure_of_cut`, `Sutured.Nice.Stage.exists_free_of_cut`.
* `Sutured.Nice.Stage.exists_familyBox`.
-/

noncomputable section

open Set Filter Topology Function Metric Canon.Floer.Heegaard
open FloerAnalysis.Cells
open scoped Manifold ContDiff Real

namespace Sutured.Nice

section Pair

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (P : CurvePair S d) {K : Set S}

/-- Near a point of one family alone, off a closed set, the parts off both families and the set
are cut by that one curve. -/
theorem eventually_mem_off_diff (hK : IsClosed K) {c : Bool} {i : Fin d} {θ : ℝ}
    (hp : P.path c i θ ∉ P.union (!c)) (hpK : P.path c i θ ∉ K) :
    ∀ᶠ z in 𝓝 (P.path c i θ),
      (z ∈ P.union c ↔ z ∈ range (P.curve c i)) ∧ (z ∈ P.off \ K ↔ z ∉ P.union c) := by
  obtain ⟨N, hN, harc⟩ := P.exists_nhd_arc c i θ one_pos
  filter_upwards [hN, (P.isClosed_union (!c)).isOpen_compl.mem_nhds hp,
    hK.isOpen_compl.mem_nhds hpK] with z hzN hzc hzK
  refine ⟨⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, h⟩⟩, fun h => P.mem_off_iff.1 h.1 c,
    fun h => ⟨P.mem_off_iff.2 fun b => ?_, hzK⟩⟩
  · obtain ⟨u, -, rfl⟩ := harc z ⟨hzN, h⟩
    exact mem_range_self _
  · rcases eq_or_ne b c with rfl | hb
    exacts [h, Bool.eq_not.2 hb ▸ hzc]

/-- A part off the families and a closed set off them that comes close to a family comes close to
a crossing, if every curve is crossed. -/
theorem exists_crossing_mem_closure (hK : IsClosed K) (hKoff : K ⊆ P.off)
    (hcross : ∀ c i, ∃ φ, P.path c i φ ∈ P.crossings) {a : S} {c : Bool} {y : S}
    (hy : y ∈ P.union c) (hcl : y ∈ closure (connectedComponentIn (P.off \ K) a)) :
    ∃ x ∈ P.crossings, x ∈ closure (connectedComponentIn (P.off \ K) a) := by
  by_contra! hno
  obtain ⟨i, θ, rfl⟩ := P.exists_path_eq hy
  obtain ⟨φ, hφ⟩ := hcross c i
  refine hno _ hφ (range_subset_closure P (O := P.off \ K) ?_ (fun ψ hψ => ?_) hcl
    (mem_range_self (Circle.exp φ)))
  · exact disjoint_left.2 fun z hz hz' => P.mem_off_iff.1 hz.1 c (mem_iUnion.2 ⟨i, hz'⟩)
  · filter_upwards [eventually_mem_off_diff P hK
      (fun h => hno _ (P.path_mem_crossings_iff.2 h) hψ)
      fun h => P.mem_off_iff.1 (hKoff h) c (P.path_mem_union c i ψ)] with z hz hzr
    exact hz.2.2 fun h => hzr (hz.1.1 h)

/-- A part that comes close to a crossing comes close to points of each family alone as near to
the crossing as one likes. -/
theorem exists_axis_mem_closure (hK : IsClosed K) (hKoff : K ⊆ P.off) {x : S}
    (hx : x ∈ P.crossings) {a : S} (hcl : x ∈ closure (connectedComponentIn (P.off \ K) a))
    (c : Bool) {N : Set S} (hN : N ∈ 𝓝 x) :
    ∃ p ∈ N, p ∈ P.union c ∧ p ∉ P.union (!c) ∧
      p ∈ closure (connectedComponentIn (P.off \ K) a) := by
  set C := connectedComponentIn (P.off \ K) a
  set f := P.frame ⟨x, hx⟩
  have h00 : (0 : ℂ) ∈ f.chart.target := f.target_eq ▸ mem_ball_self one_pos
  have hxK : x ∉ K := fun h => P.mem_off_iff.1 (hKoff h) false hx.1
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (f.chart.open_target.mem_nhds h00)
    ((f.chart.continuousAt_symm h00).preimage_mem_nhds (show N ∩ Kᶜ ∈ 𝓝 (f.chart.symm 0) by
      rw [f.symm_zero]; exact inter_mem hN (hK.isOpen_compl.mem_nhds hxK))))
  have hunit : ∀ z ∈ ball (0 : ℂ) r, z ∈ ball (0 : ℂ) 1 := fun z hz => f.target_eq ▸ (hsub hz).1
  obtain ⟨_, ⟨w, hw, rfl⟩, hwC⟩ := mem_closure_iff.1 hcl _
    (f.chart.isOpen_image_symm_of_subset_target isOpen_ball fun z hz => (hsub hz).1)
    ⟨0, mem_ball_self hr, f.symm_zero⟩
  have hwO := connectedComponentIn_subset _ _ hwC
  obtain ⟨σ, hσ⟩ := exists_sgn_mul_pos (x := w.re) fun h =>
    P.mem_off_iff.1 hwO.1 true ((f.mem_union_iff w (hunit w hw)).2.2 h)
  obtain ⟨τ, hτ⟩ := exists_sgn_mul_pos (x := w.im) fun h =>
    P.mem_off_iff.1 hwO.1 false ((f.mem_union_iff w (hunit w hw)).1.2 h)
  -- the quadrant of the point near the crossing
  set Qd := ball (0 : ℂ) r ∩ ({z | 0 < sgn σ * z.re} ∩ {z | 0 < sgn τ * z.im})
  have hQC : f.chart.symm '' Qd ⊆ C := by
    show _ ⊆ connectedComponentIn (P.off \ K) a
    rw [connectedComponentIn_eq hwC]
    refine IsPreconnected.subset_connectedComponentIn
      (((convex_ball _ r).inter ((convex_halfSpace_gt (f := fun z : ℂ => sgn σ * z.re)
        ⟨fun z z' => by simp [mul_add], fun k z => by simp; ring⟩ 0).inter
        (convex_halfSpace_gt (f := fun z : ℂ => sgn τ * z.im)
        ⟨fun z z' => by simp [mul_add], fun k z => by simp; ring⟩ 0))).isPreconnected.image _
        (f.chart.continuousOn_symm.mono fun z hz => (hsub hz.1).1))
      ⟨w, ⟨hw, hσ, hτ⟩, rfl⟩ ?_
    rintro _ ⟨z, ⟨hz, hre, him⟩, rfl⟩
    refine ⟨P.mem_off_iff.2 (Bool.forall_bool.2 ⟨fun h => ?_, fun h => ?_⟩), (hsub hz).2.2⟩
    · rw [(f.mem_union_iff z (hunit z hz)).1] at h
      simp [h] at him
    · rw [(f.mem_union_iff z (hunit z hz)).2] at h
      simp [h] at hre
  -- the point on the axis of the family
  set p : ℂ := bif c then ⟨0, sgn τ * (r / 2)⟩ else ⟨sgn σ * (r / 2), 0⟩
  have hsg : ∀ v, |sgn v * (r / 2)| = r / 2 := fun v => by
    cases v <;> simp [abs_of_pos, hr]
  have hp : p ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im p).trans_lt ?_
    cases c <;> simp [p, hsg, half_lt_self hr]
  have hne : ∀ v, sgn v * (r / 2) ≠ 0 := fun v => mul_ne_zero (sgn_ne_zero v) (by positivity)
  refine ⟨f.chart.symm p, (hsub hp).2.1, ?_, ?_,
    closure_mono hQC (mem_closure_image (f.chart.continuousAt_symm (hsub hp).1) ?_)⟩
  · cases c
    exacts [(f.mem_union_iff p (hunit p hp)).1.2 rfl, (f.mem_union_iff p (hunit p hp)).2.2 rfl]
  · cases c
    exacts [fun h => hne σ ((f.mem_union_iff p (hunit p hp)).2.1 h),
      fun h => hne τ ((f.mem_union_iff p (hunit p hp)).1.1 h)]
  set m : ℂ := ⟨sgn σ, sgn τ⟩
  have hlim : Tendsto (fun u : ℝ => p + (u : ℂ) * m) (𝓝[>] 0) (𝓝 p) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun u : ℝ => p + (u : ℂ) * m).tendsto' 0 p (by simp))
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hlim.eventually (isOpen_ball.mem_nhds hp),
    eventually_mem_nhdsWithin] with u hu (hu0 : 0 < u)
  refine ⟨hu, ?_, ?_⟩
  · show 0 < sgn σ * (p + (u : ℂ) * m).re
    cases c <;> simp [p, m, mul_add, mul_left_comm _ u, sgn_mul_self] <;>
      nlinarith [sgn_mul_self σ]
  · show 0 < sgn τ * (p + (u : ℂ) * m).im
    cases c <;> simp [p, m, mul_add, mul_left_comm _ u, sgn_mul_self] <;>
      nlinarith [sgn_mul_self τ]

end Pair

namespace Stage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop} (s : Stage F Q)
  {q : F.Closed}

/-- A region with closure in the surface that is not a disc has a curve in it all whose parts
leave the region. -/
theorem exists_cutCurve (hq : q ∈ s.fine.off)
    (hsub : closure (s.fine.regionOf q) ⊆ F.surface)
    (hdisc : IsEmpty (s.fine.regionOf q ≃ₜ ball (0 : ℂ) 1)) :
    ∃ δ : Canon.SimpleClosedCurve (𝓡 2) F.Closed, δ.range ⊆ s.fine.regionOf q ∧
      ∀ z ∉ δ.range,
        (connectedComponentIn δ.rangeᶜ z ∩ (s.fine.regionOf q)ᶜ).Nonempty := by
  set R := s.fine.regionOf q
  have hqR : q ∈ R := mem_connectedComponentIn hq
  let S' : Canon.ClosedOrientedManifold 2 :=
    { carrier := F.Closed, orientation := F.orientation }
  obtain ⟨w, -, hw⟩ := s.exists_notMem_of_union false (s.fine.mem_off_iff.1 hq false)
  have hmeet : ∀ y : F.Closed, (connectedComponent y ∩ Rᶜ).Nonempty := fun y =>
    ⟨w, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      fun h => hw (hsub (subset_closure h))⟩
  have hR : connectedComponentIn Rᶜᶜ q = R := by
    rw [compl_compl]
    exact isPreconnected_connectedComponentIn.connectedComponentIn hqR
  rcases Canon.plane_or_curve_of_region (S := S') (Z := Rᶜ)
      (s.fine.isOpen_regionOf q).isClosed_compl hmeet (not_not_intro hqR) with
    ⟨φ, hinj, hld, hrange⟩ | ⟨δ, hd, hz⟩
  · refine (hdisc.false ?_).elim
    have hemb : IsOpenEmbedding φ := .of_continuous_injective_isOpenMap
      hld.contMDiff.continuous hinj hld.isOpenMap
    exact ((Homeomorph.setCongr (hrange.trans hR)).symm.trans
      hemb.isEmbedding.toHomeomorph.symm).trans
      ((Frame.toPlane.toHomeomorph.symm).trans Homeomorph.unitBall)
  · exact ⟨δ, disjoint_compl_right_iff_subset.1 hd, hz⟩

variable {s} {δ : Canon.SimpleClosedCurve (𝓡 2) F.Closed}
  (hsub : closure (s.fine.regionOf q) ⊆ F.surface) (hδ : δ.range ⊆ s.fine.regionOf q)
  (hsep : ∀ z ∉ δ.range, (connectedComponentIn δ.rangeᶜ z ∩ (s.fine.regionOf q)ᶜ).Nonempty)
  (hs : s.IsCrossed) {a : F.Closed} (ha : a ∈ s.fine.regionOf q) (ha' : a ∉ δ.range)
include hsub hδ hsep hs ha ha'

omit hδ hs hsep ha' in
/-- A part of the cut region has its closure in the surface. -/
theorem closure_cut_subset :
    closure (connectedComponentIn (s.fine.off \ δ.range) a) ⊆ F.surface :=
  (closure_mono ((connectedComponentIn_mono _ sdiff_subset).trans
    (connectedComponentIn_eq ha).ge)).trans hsub

omit hsub in
/-- Each part of the cut region comes close to a crossing. -/
theorem exists_crossing_of_cut : ∃ x ∈ s.fine.crossings,
    x ∈ closure (connectedComponentIn (s.fine.off \ δ.range) a) := by
  set O := s.fine.off \ δ.range
  set C := connectedComponentIn O a
  have := ChartedSpace.locallyConnectedSpace ℂ F.Closed
  have hK := δ.isCompact_range.isClosed
  have hCR : C ⊆ s.fine.regionOf q :=
    (connectedComponentIn_mono a sdiff_subset).trans (connectedComponentIn_eq ha).ge
  have haO : a ∈ O := ⟨connectedComponentIn_subset _ _ ha, ha'⟩
  obtain ⟨y, c, hy, hyu⟩ : ∃ y, ∃ c, y ∈ closure C ∧ y ∈ s.fine.union c := by
    by_contra! hno
    obtain ⟨z, hz, hzR⟩ := hsep a ha'
    refine hzR (hCR ?_)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      ((s.fine.isOpen_off.sdiff hK).connectedComponentIn) ?_ ?_ hz
    · exact ⟨a, mem_connectedComponentIn ha', mem_connectedComponentIn haO⟩
    · rintro w ⟨hw, hwK⟩
      have hwO : w ∈ O := ⟨s.fine.mem_off_iff.2 fun c => hno w c hw,
        connectedComponentIn_subset _ _ hwK⟩
      exact (isPreconnected_connectedComponentIn.subset_closure
        (subset_insert w _) (insert_subset hw subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem _ (mem_connectedComponentIn haO))
        (insert_subset hwO (connectedComponentIn_subset _ _)) (mem_insert w _)
  exact exists_crossing_mem_closure s.fine hK (hδ.trans (connectedComponentIn_subset _ _)) hs
    hyu hy

omit hsub in
/-- Each part of the cut region comes close to points of each family alone. -/
theorem exists_mem_closure_of_cut (c : Bool) :
    ∃ p ∈ closure (connectedComponentIn (s.fine.off \ δ.range) a),
      p ∈ s.fine.union c ∧ p ∉ s.fine.union (!c) := by
  obtain ⟨x, hx, hcl⟩ := exists_crossing_of_cut hδ hsep hs ha ha'
  obtain ⟨p, -, h⟩ := exists_axis_mem_closure s.fine δ.isCompact_range.isClosed
    (hδ.trans (connectedComponentIn_subset _ _)) hx hcl c univ_mem
  exact ⟨p, h.2.2, h.1, h.2.1⟩

/-- Each part of the cut region comes close, for one of the families, to points of it alone that
are off its completed edges. -/
theorem exists_free_of_cut :
    ∃ c, ∃ p ∈ closure (connectedComponentIn (s.fine.off \ δ.range) a),
      p ∈ s.fine.union c ∧ p ∉ s.fine.union (!c) ∧ p ∉ s.addedUnion c := by
  obtain ⟨x, hx, hcl⟩ := exists_crossing_of_cut hδ hsep hs ha ha'
  obtain ⟨c, hc⟩ : ∃ c, x ∉ s.addedUnion c := by
    by_contra! h
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h false)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h true)
    exact F.crossing_notMem i j x ⟨hi, hj⟩ (closure_cut_subset hsub ha hcl)
  obtain ⟨p, hpN, h⟩ := exists_axis_mem_closure s.fine δ.isCompact_range.isClosed
    (hδ.trans (connectedComponentIn_subset _ _)) hx hcl c
    ((s.isClosed_addedUnion c).isOpen_compl.mem_nhds hc)
  exact ⟨c, p, h.2.2, h.1, h.2.1, hpN⟩

omit hsub hδ hsep hs ha ha' in
/-- A box about a point of one family alone, with a given part off a closed set upward. -/
theorem exists_familyBox (s : Stage F Q) {c : Bool} {p : F.Closed} (hp : p ∈ s.fine.union c)
    (hp' : p ∉ s.fine.union (!c)) {K : Set F.Closed} (hK : IsClosed K) (hpK : p ∉ K)
    (hcl : p ∈ closure (connectedComponentIn (s.fine.off \ K) a)) {U : Set F.Closed}
    (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ (ε : ℝ) (cp : OpenPartialHomeomorph F.Closed (EuclideanSpace ℝ (Fin 2))), 0 < ε ∧
      IsPositiveChart F.orientation cp ∧ cp.target = {w | |w 0| < ε ∧ |w 1| < ε} ∧
      cp.source ⊆ U ∧ (∀ z ∈ cp.source, z ∈ s.fine.union c ↔ cp z 1 = 0) ∧ cp.symm 0 = p ∧
      ∀ z ∈ cp.source, 0 < cp z 1 → z ∈ connectedComponentIn (s.fine.off \ K) a := by
  obtain ⟨i, θ, rfl⟩ := s.fine.exists_path_eq hp
  obtain ⟨e, he, hcore⟩ := exists_pairBand s.fine s.contMDiff_path c i
  have hr : (range fun t => e (t, (0 : ℝ))) = range (s.fine.curve c i) := by
    rw [funext hcore, ← range_path]
    exact Surjective.range_comp (f := fun u : ℝ => 2 * π * u)
      (fun x => ⟨x / (2 * π), by field_simp⟩) (s.fine.path c i)
  have ht : e (θ / (2 * π), 0) = s.fine.path c i θ := by
    rw [hcore, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  rw [← ht] at hcl hpU ⊢
  refine exists_componentBox he _ ?_ hcl hU hpU
  rw [ht, hr]
  exact eventually_mem_off_diff s.fine hK hp' hpK

end Stage

end Sutured.Nice
