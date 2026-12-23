/-
Periodic domains of a glued diagram restricted to one piece.
-/
import Canon.Lemmas.BorderedFloer.Gluing.RadialPush
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart

/-!
# Domains read in a piece

A periodic domain of a surface that contains a bordered diagram outside a disc about its puncture
gives a function on the regions of the diagram, its value at the point pushed out of the disc.
A crossing of the diagram has a small crossing chart there, so this is a periodic domain.

## Main results

* `BorderedFloer.Gluing.alternatingSum_eq_zero`: the condition at a crossing passes to the piece.
* `BorderedFloer.Gluing.isPeriodicDomain_restrict`: the restricted domain.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3

noncomputable section

namespace BorderedFloer.Gluing

/-- A crossing of the piece has a small crossing chart in the target, each quarter of which meets
the image of the quarter of the piece. -/
theorem exists_pieceChart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {A B O : Set X} {L U : Set Y} (hO : IsOpen O)
    (hOe : O ⊆ e.source) (hL : ∀ x ∈ O, (e x ∈ L ↔ x ∈ A)) (hU : ∀ x ∈ O, (e x ∈ U ↔ x ∈ B))
    {p : X} (hpO : p ∈ O) {c : OpenPartialHomeomorph (univ : Set X) ℂ}
    (hc : IsCrossingChart univ A B p c) :
    ∃ c', IsCrossingChart univ L U (e p) c' ∧
      ∀ j, ∃ x ∈ cornerSet c j ∩ O, e x ∈ cornerSet c' j := by
  set Ψ : OpenPartialHomeomorph X ℂ :=
    (Homeomorph.Set.univ X).symm.toOpenPartialHomeomorph.trans c with hΨdef
  have hΨs : ∀ z, Ψ.symm z = (c.symm z : X) := fun z => rfl
  have hΨt : Ψ.target = ball 0 1 := by simp [hΨdef, hc.1]
  have h0 : (0 : ℂ) ∈ Ψ.target := hΨt ▸ mem_ball_self one_pos
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1
    ((Ψ.continuousAt_symm h0).preimage_mem_nhds (hO.mem_nhds
      (show Ψ.symm 0 ∈ O by rw [hΨs, hc.2.1]; exact hpO)))
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  -- the small chart in the surface
  set Φ : OpenPartialHomeomorph Y ℂ := (((e.symm.trans Ψ).symm.restrOpen (ball 0 δ) isOpen_ball).symm).trans
    (Homeomorph.mulLeft₀ ((δ : ℂ)⁻¹) (inv_ne_zero hδC)).toOpenPartialHomeomorph with hΦdef
  have hball : ∀ z ∈ ball (0 : ℂ) 1, (δ : ℂ) * z ∈ ball (0 : ℂ) δ := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ hz
  have hmul : ∀ z, (Homeomorph.mulLeft₀ ((δ : ℂ)⁻¹) (inv_ne_zero hδC)).symm z = (δ : ℂ) * z :=
    fun z => (Homeomorph.symm_apply_eq _).2 (by
      simp [Homeomorph.coe_mulLeft₀, hδC])
  have hΦs : ∀ z, Φ.symm z = e (Ψ.symm ((δ : ℂ) * z)) := fun z => by
    simp [hΦdef]
  have hΦt : Φ.target = ball 0 1 := by
    ext z
    simp only [hΦdef, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      mem_inter_iff, mem_univ, true_and, mem_preimage]
    rw [hmul, mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    refine ⟨fun h => (mul_lt_iff_lt_one_right hδ).1 h.2, fun h => ⟨?_, mul_lt_of_lt_one_right hδ h⟩⟩
    have hb : (δ : ℂ) * z ∈ Ψ.target := hΨt ▸ ball_subset_ball (min_le_right ε 1)
      (hball z (mem_ball_zero_iff.2 h))
    exact ⟨hb, hOe (hεO (ball_subset_ball (min_le_left ε 1) (hball z (mem_ball_zero_iff.2 h))))⟩
  have hchart : IsCrossingChart univ L U (e p) (FloerAnalysis.CornerChart.onUniv Φ) := by
    refine ⟨?_, ?_, fun z hz => ?_⟩
    · simp [FloerAnalysis.CornerChart.onUniv, hΦt]
    · rw [FloerAnalysis.CornerChart.onUniv_symm_apply, hΦs, mul_zero, hΨs, hc.2.1]
    · have hzO : Ψ.symm ((δ : ℂ) * z) ∈ O :=
        hεO (ball_subset_ball (min_le_left ε 1) (hball z hz))
      have h := hc.2.2 _ (ball_subset_ball (min_le_right ε 1) (hball z hz))
      simp only [FloerAnalysis.CornerChart.onUniv_symm_apply, hΦs, hL _ hzO, hU _ hzO]
      simp only [Complex.im_ofReal_mul, Complex.re_ofReal_mul, mul_eq_zero, hδ.ne', false_or] at h
      exact h
  refine ⟨_, hchart, fun j => ?_⟩
  obtain ⟨z, hz, -⟩ := exists_mem_sector_inter_ball j one_pos
  exact ⟨_, ⟨⟨(δ : ℂ) * z, smul_mem_sector hz hδ (min_le_right _ _), rfl⟩,
    hεO (ball_subset_ball (min_le_left ε 1) (hball z (sector_subset_ball j hz)))⟩,
    z, hz, hΦs z⟩

/-- The condition of a periodic domain at a crossing passes back along a piece. -/
theorem alternatingSum_eq_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {A B O : Set X} {L U b : Set Y} {P : Y → ℤ} {n : X → ℤ}
    (hP : IsPeriodicDomain univ L U b P) (hO : IsOpen O) (hOe : O ⊆ e.source)
    (hL : ∀ x ∈ O, (e x ∈ L ↔ x ∈ A)) (hU : ∀ x ∈ O, (e x ∈ U ↔ x ∈ B))
    (hn : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, n y = n x)
    (hval : ∀ x ∈ O, x ∉ A ∪ B → n x = P (e x)) {p : X} (hp : p ∈ A ∩ B) (hpO : p ∈ O)
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} (hc : IsCrossingChart univ A B p c)
    {q : ZMod 4 → X} (hq : ∀ j, q j ∈ cornerSet c j) :
    ∑ j : ZMod 4, (-1) ^ j.val * n (q j) = 0 := by
  obtain ⟨c', hc', hx⟩ := exists_pieceChart e hO hOe hL hU hpO hc
  choose x hx hxc using hx
  have hn' : ∀ j, n (q j) = P (e (x j)) := fun j => by
    have hsub := hc.cornerSet_subset j
    rw [← compl_eq_univ_sdiff] at hsub
    rw [← hval _ (hx j).2 (hsub (hx j).1)]
    exact hn _ (hsub (hx j).1) _ ((hc.isPreconnected_cornerSet j).subset_connectedComponentIn
      (hx j).1 hsub (hq j))
  have h := hP.2.2 (e p) ⟨(hL p hpO).2 hp.1, (hU p hpO).2 hp.2⟩ _ hc' (fun j => e (x j)) hxc
  simpa only [hn'] using h

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- A domain of a surface, read at the points of a diagram pushed out of the disc. -/
def restrictDomain {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph H.Surface Y)
    (P : Y → ℤ) (x : H.Surface) : ℤ :=
  P (e (radialPush H x))

/-- Pushed points are outside the disc. -/
theorem radialPush_notMem :
    ∀ x ≠ H.puncture, radialPush H x ∉ H.endChart.symm '' ball 0 (1 / 2) := by
  intro x hne
  by_cases hs : x ∈ H.endChart.source
  · rintro ⟨w, hw, hwe⟩
    rw [mem_ball_zero_iff] at hw
    rw [radialPush, if_pos hs] at hwe
    have hb := push_mem_ball H hs hne
    rw [H.endChart.symm.injOn (mem_endChart_target H (hw.trans (by norm_num)))
      (mem_endChart_target H (mem_ball_zero_iff.1 hb)) hwe,
      norm_push (chart_ne_zero H hs hne)] at hw
    exact hw.not_ge (le_max_right _ _)
  · rw [radialPush, if_neg hs]
    exact notMem_disc H hs (ball_subset_ball (by norm_num))

/-- A point off the curves is read at a point off both families. -/
theorem restrict_notMem {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph H.Surface Y) {L U : Set Y}
    (hL : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ L ↔ x ∈ H.alphaSet))
    (hU : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ U ↔ x ∈ H.betaSet)) :
    ∀ {x}, x ∉ H.alphaSet ∪ H.betaSet → e (radialPush H x) ∉ L ∪ U := by
  intro x hx
  have hne : x ≠ H.puncture := fun h => hx (.inl (h ▸ .inl (.inl rfl)))
  have hd := radialPush_notMem H x hne
  rw [mem_union, hL _ hd, hU _ hd]
  by_cases hs : x ∈ H.endChart.source
  · have hz := chart_ne_zero H hs hne
    have hzb : H.endChart x ∈ ball (0 : ℂ) 1 :=
      H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs
    have hc0 : (0 : ℝ) < max 1 (1 / (2 * ‖H.endChart x‖)) :=
      zero_lt_one.trans_le (le_max_left _ _)
    rw [radialPush, if_pos hs,
      alphaSet_radial H _ hzb hz _ hc0 (push_mem_ball H hs hne),
      betaSet_radial H _ hzb hz _ hc0 (push_mem_ball H hs hne), H.endChart.left_inv hs]
    exact hx
  · rw [radialPush, if_neg hs]
    exact hx

/-- The direction of the basepoint is pushed along itself. -/
theorem radialPush_real {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radialPush H (H.endChart.symm (r : ℂ)) = H.endChart.symm ((max r (1 / 2) : ℝ) : ℂ) := by
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hb := mem_endChart_target H (hn.trans_lt hr.2)
  rw [radialPush, if_pos (H.endChart.map_target hb), H.endChart.right_inv hb, hn,
    ← Complex.ofReal_mul, max_mul_of_nonneg _ _ hr.1.le, one_mul]
  congr 3
  have := hr.1.ne'
  field_simp

/-- The points of a region, pushed out of the disc, are read in one region. -/
theorem push_mem_component {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph H.Surface Y) {L U : Set Y}
    (hsrc : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), x ∈ e.source)
    (hL : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ L ↔ x ∈ H.alphaSet))
    (hU : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ U ↔ x ∈ H.betaSet)) {x y : H.Surface}
    (hx : x ∉ H.alphaSet ∪ H.betaSet)
    (hy : y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) :
    e (radialPush H y) ∈ connectedComponentIn (L ∪ U)ᶜ (e (radialPush H x)) := by
  set C := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x
  have hne : ∀ z ∈ C, z ≠ H.puncture := fun z hz h =>
    connectedComponentIn_subset _ _ hz (.inl (h ▸ .inl (.inl rfl)))
  have hcont : ContinuousOn (fun x => e (radialPush H x)) C :=
    e.continuousOn.comp ((continuousOn_radialPush H).mono hne)
      fun z hz => hsrc _ (radialPush_notMem H z (hne z hz))
  refine (isPreconnected_connectedComponentIn.image _ hcont).subset_connectedComponentIn
    ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_ ⟨y, hy, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact restrict_notMem H e hL hU (connectedComponentIn_subset _ _ hz)

/-- The restriction of a periodic domain to a piece is a periodic domain, when it is zero in the
direction of the basepoint. -/
theorem isPeriodicDomain_restrict {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph H.Surface Y) {L U b : Set Y} {P : Y → ℤ}
    (hP : IsPeriodicDomain univ L U b P)
    (hsrc : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), x ∈ e.source)
    (hL : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ L ↔ x ∈ H.alphaSet))
    (hU : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ U ↔ x ∈ H.betaSet))
    (hbase : ∀ r ∈ Ico (1 / 2 : ℝ) 1, P (e (H.endChart.symm (r : ℂ))) = 0) :
    H.IsPeriodicDomain (restrictDomain H e P) := by
  have hconst := hP.1
  have hoff : ∀ x, x ∉ H.alphaSet ∪ H.betaSet → e (radialPush H x) ∉ L ∪ U :=
    fun _ hx => restrict_notMem H e hL hU hx
  have hn : ∀ x ∉ H.alphaSet ∪ H.betaSet, ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x,
      restrictDomain H e P y = restrictDomain H e P x :=
    fun x hx y hy => hconst _ ⟨mem_univ _, hoff x hx⟩ _
      (compl_eq_univ_sdiff (L ∪ U) ▸ push_mem_component H e hsrc hL hU hx hy)
  refine ⟨fun x hx y hy => ?_, ?_, fun p hp c hc q hq => ?_⟩
  · rw [← compl_eq_univ_sdiff] at hy
    exact hn x hx.2 y hy
  · rintro _ ⟨r, hr, rfl⟩
    rw [restrictDomain, radialPush_real H hr]
    exact hbase _ ⟨le_max_right _ _, max_lt hr.2 (by norm_num)⟩
  · set K := H.endChart.symm '' closedBall 0 (1 / 2)
    have hKc : IsClosed K := (((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono (by
        rw [H.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num))))).isClosed
    have hKd : ∀ x ∈ Kᶜ, x ∉ H.endChart.symm '' ball 0 (1 / 2) := fun x hx h =>
      hx (image_mono ball_subset_closedBall h)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
    refine alternatingSum_eq_zero e hP hKc.isOpen_compl
      (fun x hx => hsrc x (hKd x hx)) (fun x hx => hL x (hKd x hx))
      (fun x hx => hU x (hKd x hx)) hn (fun x hx _ => ?_) hp
      (notMem_disc H (disjoint_left.1 (H.circle_spec.1 j).2 hj)
        (closedBall_subset_ball (by norm_num))) hc hq
    rw [restrictDomain, radialPush_of_notMem H (hKd x hx)]

end BorderedFloer.Gluing
