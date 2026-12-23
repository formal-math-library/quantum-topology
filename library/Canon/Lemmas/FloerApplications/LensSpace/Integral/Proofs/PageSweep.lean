/-
The exterior of a tube with tunnels in a page, swept by the page.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.PageTunnels
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeTopology

/-!
# The swept exterior

Let tunnels be swept by strips of a page of an open book of a knot.  Then the exterior of the tube
with the tunnels is the image of the page off the tube times the interval: each point lies over
one point of the page at one angle, except that the top over a point outside the profiles of the
tunnels is the bottom over its image under the monodromy.

## Main results

* `FarFloer.LensSpace.IsPageTunnels.image_pageSweep`: the image is the exterior.
* `FarFloer.LensSpace.IsPageTunnels.continuousOn_pageSweep`: the sweep is continuous.
* `FarFloer.LensSpace.IsPageTunnels.pageSweep_eq_iff`: what is identified.
* `FarFloer.LensSpace.IsPageTunnels.pageSweep_mem_frontier_iff`: what lies on the surface.
-/

open Set Function Filter Manifold3 Manifold3.TunnelFilling FloerAnalysis.Surgery
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FarFloer.LensSpace

/-- Over the closed segment the inside of the tunnel model is the open solid of revolution. -/
theorem modelDefect_neg_iff {q : E3} (hz : |q 2| ≤ 1) :
    modelDefect q < 0 ↔ q 0 ^ 2 + q 1 ^ 2 < sideSq (q 2) := by
  have h1 := smoothTransition_sideSq hz
  rw [modelDefect]
  constructor
  · intro h
    by_contra hn
    have := Real.smoothTransition.monotone (not_lt.1 hn)
    linarith
  · intro h
    have := Real.smoothTransition_lt_of_lt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sideSq_mem (q 2)).2 h
    linarith

/-- Over the open segment the tunnel model is the closed solid of revolution. -/
theorem modelDefect_nonpos_iff {q : E3} (hz : |q 2| < 1) :
    modelDefect q ≤ 0 ↔ q 0 ^ 2 + q 1 ^ 2 ≤ sideSq (q 2) := by
  have h1 := smoothTransition_sideSq hz.le
  have h2 : q 2 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hz
  rw [modelDefect]
  constructor
  · intro h
    by_contra hn
    rw [not_le] at hn
    rcases le_or_gt (q 0 ^ 2 + q 1 ^ 2) 1 with h3 | h3
    · have := Real.smoothTransition_lt_of_lt (sideSq_mem (q 2)).1 h3 hn
      linarith
    · rw [Real.smoothTransition.one_of_one_le h3.le] at h
      linarith
  · intro h
    have := Real.smoothTransition.monotone h
    linarith

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M}

omit [T2Space M] in
/-- A point off the open tube is off the binding. -/
theorem notMem_binding {x : M} (hx : x ∉ T.openTube) : x ∉ ⋃ j, range (K j) := fun hm => by
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hm
  rw [← T.core j t] at hx
  exact hx (T.apply_mem_openTube_iff.2 (by simp))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] in
/-- Off the strips the offset is zero. -/
theorem pageOffset_of_forall_ne {q : M} (hq : ¬∃ i p, G i p = q) : pageOffset G q = 0 := by
  rw [pageOffset]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [extend_apply' _ _ _ fun e => hq ⟨i, e⟩]
  rfl

namespace IsPageTunnels

variable (h : IsPageTunnels θ H T G)
include h

omit [T2Space M] in
/-- The turn by the opposite angle undoes a turn. -/
theorem turn_neg (u : ℝ) (x : M) : H (-u) (H u x) = x := by
  rw [← h.turn_add, neg_add_cancel]
  exact h.isPageTurn.2.1 x

omit [T2Space M] in
/-- The turn keeps the open and the closed tube. -/
theorem turn_mem_tube_iff (u : ℝ) (x : M) :
    (H u x ∈ T.openTube ↔ x ∈ T.openTube) ∧ (H u x ∈ T.closedTube ↔ x ∈ T.closedTube) := by
  have key : ∀ v y, (y ∈ T.openTube → H v y ∈ T.openTube) ∧
      (y ∈ T.closedTube → H v y ∈ T.closedTube) := fun v y => by
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
      obtain rfl := Subsingleton.elim i 0
      rw [mem_ball_zero_iff] at hw
      rw [h.turn_tube v t w hw.le, T.apply_mem_openTube_iff, norm_mul, Circle.norm_coe, one_mul]
      exact hw
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
      obtain rfl := Subsingleton.elim i 0
      rw [mem_closedBall_zero_iff] at hw
      rw [h.turn_tube v t w hw, T.apply_mem_closedTube_iff, norm_mul, Circle.norm_coe, one_mul]
      exact hw
  exact ⟨⟨fun hx => h.turn_neg u x ▸ (key (-u) _).1 hx, (key u x).1⟩,
    ⟨fun hx => h.turn_neg u x ▸ (key (-u) _).2 hx, (key u x).2⟩⟩

omit [T2Space M] in
/-- The angle of a turned point of the page. -/
theorem angle_turn {q : M} (hq : θ q = -1) (hb : q ∉ ⋃ j, range (K j)) (u : ℝ) :
    θ (H u q) = -(Circle.exp u : ℂ) := by
  rw [h.isPageTurn.2.2.2 u q hb, hq, mul_neg_one]

omit [T2Space M] in
/-- The monodromy keeps the page off the tube. -/
theorem turn_two_pi_mem {q : M} (hq : q ∈ cutPage θ T) : H (2 * π) q ∈ cutPage θ T := by
  refine ⟨?_, fun hm => hq.2 ((h.turn_mem_tube_iff _ _).1.1 hm)⟩
  show θ (H (2 * π) q) = -1
  rw [h.angle_turn hq.1 (notMem_binding hq.2), Circle.exp_two_pi, Circle.coe_one]

omit [T2Space M] in
/-- The rim lies in the page off the tube and the monodromy fixes it. -/
theorem rim_subset {q : M} (hq : q ∈ pageRim T) :
    q ∈ cutPage θ T ∧ q ∈ T.closedTube ∧ H (2 * π) q = q := by
  obtain ⟨⟨t, w⟩, ⟨-, rfl : w = -1⟩, rfl⟩ := hq
  refine ⟨⟨?_, fun hm => ?_⟩, T.apply_mem_closedTube_iff.2 (by simp), ?_⟩
  · show θ (T 0 (t, -1)) = -1
    rw [h.angle_tube t _ (by norm_num)]
    simp
  · simpa using T.apply_mem_openTube_iff.1 hm
  · rw [h.turn_tube _ _ _ (by simp), Circle.exp_two_pi, Circle.coe_one, one_mul]

omit [T2Space M] in
/-- The page off the tube meets the closed tube in the rim. -/
theorem mem_rim_iff {q : M} (hq : q ∈ cutPage θ T) : q ∈ T.closedTube ↔ q ∈ pageRim T := by
  refine ⟨fun hm => ?_, fun hm => (h.rim_subset hm).2.1⟩
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hm
  obtain rfl := Subsingleton.elim i 0
  rw [mem_closedBall_zero_iff] at hw
  have hw1 : ‖w‖ = 1 := hw.antisymm (not_lt.1 fun hlt => hq.2 (T.apply_mem_openTube_iff.2 hlt))
  have hw0 : w ≠ 0 := fun e => by simp [e] at hw1
  have e : θ (T 0 (t, w)) = -1 := hq.1
  rw [h.angle_tube t w hw0, hw1, Complex.ofReal_one, div_one] at e
  exact ⟨(t, w), ⟨mem_univ _, e⟩, rfl⟩

omit [T2Space M] in
/-- The middle slice of the tunnels is the strips. -/
theorem pageTunnel_flat (i : Fin d) (p : ℝ × ℝ) :
    pageTunnel H G i (WithLp.toLp 2 ![0, p.1, p.2]) = G i p := by
  simp [pageTunnel, h.isPageTurn.2.1]

omit [T2Space M] in
/-- The strips are disjoint and embedded. -/
theorem strip_eq_strip {i j : Fin d} {p p' : ℝ × ℝ} (he : G i p = G j p') : i = j ∧ p = p' := by
  rw [← h.pageTunnel_flat i p, ← h.pageTunnel_flat j p'] at he
  obtain rfl : i = j := by
    by_contra hne
    exact disjoint_left.1 (h.isTunnelCharts.2.1 hne) (mem_range_self _) ⟨_, he.symm⟩
  have e := (h.isTunnelCharts.1 i).2 he
  exact ⟨rfl, Prod.ext (congrArg (fun v : E3 => v 1) e :) (congrArg (fun v : E3 => v 2) e :)⟩

omit [T2Space M] in
/-- A strip is off the open tube exactly over the closed segment, and it is on the rim exactly at
its ends. -/
theorem strip_mem_cutPage_iff (i : Fin d) (p : ℝ × ℝ) :
    (G i p ∈ cutPage θ T ↔ |p.2| ≤ 1) ∧ (G i p ∈ T.closedTube ↔ 1 ≤ |p.2|) := by
  set v : E3 := WithLp.toLp 2 ![0, p.1, p.2]
  have hv : v 2 = p.2 := by simp [v]
  have hc : pageTunnel H G i v ∈ T.closedTube ↔ 1 ≤ |v 2| :=
    Set.ext_iff.1 (h.isTunnelCharts.2.2 i) v
  have ht : pageTunnel H G i v ∈ T.boundaryTorus 0 ↔ |v 2| = 1 :=
    Set.ext_iff.1 (preimage_boundaryTorus h.isTunnelCharts i) v
  rw [h.pageTunnel_flat, hv] at hc ht
  refine ⟨⟨fun hq => ?_, fun hz => ⟨(h.mem_page i p).1, fun hm => ?_⟩⟩, hc⟩
  · by_contra hz
    rw [not_le] at hz
    have hcl := hc.2 hz.le
    rw [T.closedTube_eq] at hcl
    rcases hcl.resolve_left hq.2 |> mem_iUnion.1 with ⟨j, hj⟩
    rw [Subsingleton.elim j 0] at hj
    exact hz.not_ge (ht.1 hj).le
  · have hcl : G i p ∈ T.closedTube := by rw [T.closedTube_eq]; exact Or.inl hm
    have h1 := hz.antisymm (hc.1 hcl)
    exact T.boundaryTorus_subset_exterior 0 (ht.2 h1) hm

omit [T2Space M] in
/-- The offset over a strip. -/
theorem pageOffset_strip (i : Fin d) (p : ℝ × ℝ) :
    pageOffset G (G i p) = Real.arctan (profileWidth p) := by
  rw [pageOffset, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · exact Injective.extend_apply (fun a b e => (h.strip_eq_strip e).2) _ _ p
  · exact extend_apply' _ _ _ fun ⟨p', hp'⟩ => hj (h.strip_eq_strip hp').1

omit [T2Space M] in
/-- The offset is an angle less than a quarter turn, not negative. -/
theorem pageOffset_mem (q : M) : pageOffset G q ∈ Ico (0 : ℝ) (π / 2) := by
  by_cases hq : ∃ i p, G i p = q
  · obtain ⟨i, p, rfl⟩ := hq
    rw [h.pageOffset_strip]
    exact ⟨Real.arctan_nonneg.2 (Real.sqrt_nonneg _), Real.arctan_lt_pi_div_two _⟩
  · rw [pageOffset_of_forall_ne hq]
    exact ⟨le_rfl, by positivity⟩

omit [T2Space M] in
/-- On the page off the tube the offset is positive exactly on the open profiles. -/
theorem pageOffset_pos_iff {q : M} (hq : q ∈ cutPage θ T) :
    0 < pageOffset G q ↔ q ∈ pageProfile G := by
  constructor
  · intro hpos
    by_cases hs : ∃ i p, G i p = q
    · obtain ⟨i, p, rfl⟩ := hs
      rw [h.pageOffset_strip, Real.arctan_pos, profileWidth, Real.sqrt_pos] at hpos
      refine mem_iUnion.2 ⟨i, p, ⟨(h.strip_mem_cutPage_iff i p).1.1 hq, ?_⟩, rfl⟩
      rcases lt_max_iff.1 hpos with h1 | h1
      · exact sub_pos.1 h1
      · exact absurd h1 (lt_irrefl 0)
    · rw [pageOffset_of_forall_ne hs] at hpos
      exact absurd hpos (lt_irrefl 0)
  · intro hm
    obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hm
    rw [h.pageOffset_strip, Real.arctan_pos, profileWidth, Real.sqrt_pos]
    exact lt_max_of_lt_left (sub_pos.2 hp)

omit [T2Space M] in
/-- The page off the tube is closed. -/
theorem isClosed_cutPage : IsClosed (cutPage θ T) := by
  have he : cutPage θ T = T.exterior ∩ θ ⁻¹' {-1} := by
    ext q
    exact and_comm
  rw [he]
  exact (h.continuousOn.mono fun q hq => notMem_binding hq).preimage_isClosed_of_isClosed
    T.isClosed_exterior isClosed_singleton

omit [T2Space M] in
/-- A point of a strip that is met by a tunnel is met at angle zero. -/
theorem eq_strip_of_pageTunnel_eq {i : Fin d} {v : E3} (hq : θ (pageTunnel H G i v) = -1) :
    pageTunnel H G i v = G i (v 1, v 2) := by
  have e := h.angle_turn (h.mem_page i (v 1, v 2)).1 (h.mem_page i (v 1, v 2)).2 (Real.arctan (v 0))
  rw [show θ (H (Real.arctan (v 0)) (G i (v 1, v 2))) = -1 from hq, neg_inj] at e
  have e' : Circle.exp (Real.arctan (v 0)) = Circle.exp 0 := by
    rw [Circle.exp_zero]
    exact Subtype.ext e.symm
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e'
  have hb := Real.arctan_mem_Ioo (v 0)
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h1
      nlinarith [Real.pi_pos, hb.1]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h1
      nlinarith [Real.pi_pos, hb.2]
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  rw [pageTunnel, hm, h.isPageTurn.2.1]

/-- **The offset is continuous** on the page off the tube. -/
theorem continuousOn_pageOffset : ContinuousOn (pageOffset G) (cutPage θ T) := by
  refine continuousOn_finsetSum _ fun i _ q hq => ?_
  have ho := isOpenEmbedding_chart h.isTunnelCharts i
  have hval : ∀ v : E3, θ (pageTunnel H G i v) = -1 →
      extend (G i) (fun p => Real.arctan (profileWidth p)) 0 (pageTunnel H G i v) =
        Real.arctan (profileWidth (v 1, v 2)) := fun v hv => by
    rw [h.eq_strip_of_pageTunnel_eq hv]
    exact Injective.extend_apply (fun a b e => (h.strip_eq_strip e).2) _ _ _
  by_cases hr : q ∈ range (pageTunnel H G i)
  · obtain ⟨v, rfl⟩ := hr
    have hg : Continuous fun v : E3 => Real.arctan (profileWidth (v 1, v 2)) := by
      unfold profileWidth
      exact Real.continuous_arctan.comp (Real.continuous_sqrt.comp
        (((continuous_sideSq.comp (by fun_prop)).sub (by fun_prop)).max continuous_const))
    refine ((hg.continuousAt.comp (ho.toOpenPartialHomeomorph.continuousAt_symm
      (x := pageTunnel H G i v) (by simp))).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ho.isOpen_range.mem_nhds (mem_range_self v))] with x hx hxr
      obtain ⟨w, rfl⟩ := hxr
      rw [Function.comp_apply, hval w hx.1, ho.toOpenPartialHomeomorph_left_inv]
    · rw [Function.comp_apply, hval v hq.1, ho.toOpenPartialHomeomorph_left_inv]
  · set C : Set M := G i '' (Icc (-1) 1 ×ˢ Icc (-1) 1)
    have hGc : Continuous (G i) := by
      rw [show G i = fun p => pageTunnel H G i (WithLp.toLp 2 ![0, p.1, p.2]) from
        funext fun p => (h.pageTunnel_flat i p).symm]
      refine ho.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
      fin_cases j <;> simp <;> fun_prop
    have hC : IsClosed C := ((isCompact_Icc.prod isCompact_Icc).image hGc).isClosed
    have hqC : q ∉ C := by
      rintro ⟨p, -, hp⟩
      exact hr ⟨_, (h.pageTunnel_flat i p).trans hp⟩
    have hz : ∀ x ∈ cutPage θ T \ C,
        extend (G i) (fun p => Real.arctan (profileWidth p)) 0 x = 0 := by
      rintro x ⟨hx, hxC⟩
      by_cases hxr : ∃ p, G i p = x
      · obtain ⟨p, rfl⟩ := hxr
        rw [Injective.extend_apply (fun a b e => (h.strip_eq_strip e).2), profileWidth,
          max_eq_right, Real.sqrt_zero, Real.arctan_zero]
        have hz2 := abs_le.1 ((h.strip_mem_cutPage_iff i p).1.1 hx)
        have hy : ¬|p.1| ≤ 1 := fun hy => hxC ⟨p, ⟨abs_le.1 hy, hz2⟩, rfl⟩
        rw [not_le] at hy
        nlinarith [(sideSq_mem p.2).2, sq_abs p.1, abs_nonneg p.1]
      · exact extend_apply' _ _ _ hxr
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (hz q ⟨hq, hqC⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds hqC)]
      with x hx hxC
    exact hz x ⟨hx, hxC⟩

/-- **The sweep is continuous** on the page off the tube times the interval. -/
theorem continuousOn_pageSweep :
    ContinuousOn (pageSweep H G) (cutPage θ T ×ˢ Icc (0 : ℝ) 1) := by
  have hb := h.continuousOn_pageOffset
  have h1 : ContinuousOn (fun a : M × ℝ => pageOffset G a.1) (cutPage θ T ×ˢ Icc (0 : ℝ) 1) :=
    hb.comp continuous_fst.continuousOn fun a ha => ha.1
  have h2 : ContinuousOn (fun a : M × ℝ => pageOffset G (H (2 * π) a.1))
      (cutPage θ T ×ˢ Icc (0 : ℝ) 1) :=
    hb.comp ((H (2 * π)).continuous.comp continuous_fst).continuousOn
      fun a ha => h.turn_two_pi_mem ha.1
  refine h.isPageTurn.1.comp_continuousOn (ContinuousOn.prodMk ?_ continuous_fst.continuousOn)
  exact ((continuousOn_const.sub continuous_snd.continuousOn).mul h1).add
    (continuous_snd.continuousOn.mul (continuousOn_const.sub h2))

omit [T2Space M] in
/-- Points over the page at two angles of one turn are equal only as they stand or at the two
ends of the turn. -/
theorem turn_eq_turn {q q' : M} (hq : q ∈ cutPage θ T) (hq' : q' ∈ cutPage θ T) {u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (2 * π)) (hu' : u' ∈ Icc (0 : ℝ) (2 * π)) (he : H u q = H u' q') :
    (u = u' ∧ q = q') ∨ (u = 2 * π ∧ u' = 0 ∧ q' = H (2 * π) q) ∨
      (u = 0 ∧ u' = 2 * π ∧ q = H (2 * π) q') := by
  have e := congrArg θ he
  rw [h.angle_turn hq.1 (notMem_binding hq.2), h.angle_turn hq'.1 (notMem_binding hq'.2),
    neg_inj, Circle.coe_inj] at e
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
  have hπ := Real.pi_pos
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    have h2 : u = 0 := by nlinarith [hu.1, hu'.2]
    have h3 : u' = 2 * π := by nlinarith [hu.1, hu'.2]
    subst h2 h3
    refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
    rwa [h.isPageTurn.2.1] at he
  · rw [Int.cast_zero, zero_mul, add_zero] at hm
    subst hm
    exact Or.inl ⟨rfl, (H u).injective he⟩
  · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have h2 : u = 2 * π := by nlinarith [hu'.1, hu.2]
    have h3 : u' = 0 := by nlinarith [hu'.1, hu.2]
    subst h2 h3
    refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
    rw [h.isPageTurn.2.1] at he
    exact he.symm

omit [T2Space M] in
/-- A turned point of the page is in a set of the tunnels exactly if it or its image under the
monodromy is in a strip at that angle. -/
theorem turn_mem_tunnels_iff {q : M} (hq : q ∈ cutPage θ T) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (2 * π)) (A : Set E3) :
    H u q ∈ ⋃ i, pageTunnel H G i '' A ↔ ∃ i, ∃ v ∈ A,
      (u = Real.arctan (v 0) ∧ q = G i (v 1, v 2)) ∨
        (u = 2 * π + Real.arctan (v 0) ∧ H (2 * π) q = G i (v 1, v 2)) := by
  constructor
  · intro hm
    obtain ⟨i, v, hv, he⟩ := mem_iUnion.1 hm
    set a := Real.arctan (v 0)
    set g := G i (v 1, v 2)
    have hg := h.mem_page i (v 1, v 2)
    have e := congrArg θ he
    rw [pageTunnel, h.angle_turn hg.1 hg.2, h.angle_turn hq.1 (notMem_binding hq.2), neg_inj,
      Circle.coe_inj] at e
    obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 e.symm
    have hπ := Real.pi_pos
    have ha := Real.arctan_mem_Ioo (v 0)
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      nlinarith [hu.1, ha.2]
    · rw [Int.cast_zero, zero_mul, add_zero] at hm'
      refine ⟨i, v, hv, Or.inl ⟨hm', (H u).injective ?_⟩⟩
      rw [← he, pageTunnel, ← hm']
    · obtain rfl : m = 1 := by
        by_contra hne
        have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (show (2 : ℤ) ≤ m by omega)
        nlinarith [hu.2, ha.1]
      rw [Int.cast_one, one_mul, add_comm] at hm'
      refine ⟨i, v, hv, Or.inr ⟨hm', (H a).injective ?_⟩⟩
      rw [← h.turn_add, add_comm, ← hm', ← he, pageTunnel]
  · rintro ⟨i, v, hv, (⟨rfl, rfl⟩ | ⟨rfl, he⟩)⟩
    · exact mem_iUnion.2 ⟨i, v, hv, rfl⟩
    · refine mem_iUnion.2 ⟨i, v, hv, ?_⟩
      rw [pageTunnel, ← he, add_comm, h.turn_add]

omit [T2Space M] in
/-- **Inside the tunnels over the page**: below the offset, or above one turn less the offset at
the image under the monodromy. -/
theorem turn_mem_openTunnels_iff {q : M} (hq : q ∈ cutPage θ T) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (2 * π)) :
    H u q ∈ (⋃ i, pageTunnel H G i '' {v | |v 2| ≤ 1 ∧ v 0 ^ 2 + v 1 ^ 2 < sideSq (v 2)}) ↔
      u < pageOffset G q ∨ 2 * π - u < pageOffset G (H (2 * π) q) := by
  rw [h.turn_mem_tunnels_iff hq hu]
  constructor
  · rintro ⟨i, v, ⟨-, hr⟩, (⟨rfl, rfl⟩ | ⟨rfl, he⟩)⟩
    · left
      rw [h.pageOffset_strip]
      refine Real.arctan_strictMono (Real.lt_sqrt_of_sq_lt ?_)
      exact lt_max_of_lt_left (lt_sub_iff_add_lt.2 hr)
    · right
      rw [he, h.pageOffset_strip, sub_add_cancel_left, ← Real.arctan_neg]
      refine Real.arctan_strictMono (Real.lt_sqrt_of_sq_lt ?_)
      exact lt_max_of_lt_left (by nlinarith)
  · have key : ∀ {x : M}, x ∈ cutPage θ T → ∀ {a : ℝ}, 0 ≤ a → a < pageOffset G x → ∀ σ : ℝ,
        σ ^ 2 = 1 → ∃ i, ∃ v ∈ {v : E3 | |v 2| ≤ 1 ∧ v 0 ^ 2 + v 1 ^ 2 < sideSq (v 2)},
          Real.arctan (v 0) = Real.arctan (σ * Real.tan a) ∧ x = G i (v 1, v 2) ∧
            Real.arctan (Real.tan a) = a := by
      intro x hx a ha hlt σ hσ
      obtain ⟨i, p, ⟨hz, hp⟩, rfl⟩ :=
        mem_iUnion.1 ((h.pageOffset_pos_iff hx).1 (ha.trans_lt hlt))
      have hb := (h.pageOffset_mem (G i p)).2
      have hat : Real.arctan (Real.tan a) = a :=
        Real.arctan_tan (by linarith [Real.pi_pos]) (hlt.trans_le hb.le)
      rw [h.pageOffset_strip, ← hat] at hlt
      have ht := Real.arctan_strictMono.lt_iff_lt.1 hlt
      have ht0 : 0 ≤ Real.tan a := Real.arctan_nonneg.1 (hat.symm ▸ ha)
      refine ⟨i, WithLp.toLp 2 ![σ * Real.tan a, p.1, p.2], ⟨by simpa using hz, ?_⟩,
        by simp, by simp, hat⟩
      rw [profileWidth, Real.lt_sqrt ht0] at ht
      rcases lt_max_iff.1 ht with h1 | h1
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        nlinarith
      · nlinarith [sq_nonneg (Real.tan a)]
    rintro (hlt | hlt)
    · obtain ⟨i, v, hv, e1, e2, e3⟩ := key hq hu.1 hlt 1 (by norm_num)
      exact ⟨i, v, hv, Or.inl ⟨by rw [e1, one_mul, e3], e2⟩⟩
    · obtain ⟨i, v, hv, e1, e2, e3⟩ :=
        key (h.turn_two_pi_mem hq) (sub_nonneg.2 hu.2) hlt (-1) (by norm_num)
      refine ⟨i, v, hv, Or.inr ⟨?_, e2⟩⟩
      rw [e1, neg_one_mul, Real.arctan_neg, e3]
      ring

/-- The exterior of the tube with the tunnels is what is off the open tube and off the insides of
the tunnels. -/
theorem tunnelExterior_eq : tunnelExterior T (pageTunnel H G) =
    T.openTubeᶜ \ ⋃ i, pageTunnel H G i '' {v | |v 2| ≤ 1 ∧ v 0 ^ 2 + v 1 ^ 2 < sideSq (v 2)} := by
  set φ := pageTunnel H G
  have hφ := h.isTunnelCharts
  have htor : ∀ i (v : E3), φ i v ∈ T.boundaryTorus 0 ↔ |v 2| = 1 := fun i v =>
    Set.ext_iff.1 (preimage_boundaryTorus hφ i) v
  have hcl : ∀ i (v : E3), φ i v ∈ T.closedTube ↔ 1 ≤ |v 2| := fun i v =>
    Set.ext_iff.1 (hφ.2.2 i) v
  have hsplit : ∀ x, x ∈ T.closedTube ↔ x ∈ T.openTube ∨ x ∈ T.boundaryTorus 0 := fun x => by
    rw [T.closedTube_eq, mem_union, mem_iUnion]
    exact or_congr_right ⟨fun ⟨j, hj⟩ => Subsingleton.elim j 0 ▸ hj, fun hx => ⟨0, hx⟩⟩
  have hint : interior (tunnelBody T φ) = T.openTube ∪
      ⋃ i, φ i '' {v | |v 2| ≤ 1 ∧ v 0 ^ 2 + v 1 ^ 2 < sideSq (v 2)} := by
    rw [← self_sdiff_frontier, frontier_tunnelBody hφ, tunnelBody_eq hφ]
    ext x
    simp only [Set.mem_sdiff, mem_union, mem_iUnion, mem_image, not_or, not_exists]
    constructor
    · rintro ⟨hb, hn, hs⟩
      rcases hb with hb | ⟨i, v, hv, rfl⟩
      · refine ((hsplit x).1 hb).imp_right fun ht => ?_
        obtain ⟨i, v, hv, rfl⟩ : ∃ i, ∃ v ∈ tunnelFeet, φ i v = x := by
          by_contra hne
          push Not at hne
          exact hn ⟨ht, fun i v => fun e => hne i v e.1 e.2⟩
        exact ⟨i, v, ⟨hv.1.le, by rw [sideSq_eq_one hv.1]; exact hv.2⟩, rfl⟩
      · refine Or.inr ⟨i, v, ⟨hv.2.le, (modelDefect_neg_iff hv.2.le).1 ?_⟩, rfl⟩
        exact (mem_tunnelModel_iff.1 hv.1).lt_of_ne fun e => hs i v ⟨⟨hv.2, e⟩, rfl⟩
    · rintro (ho | ⟨i, v, ⟨hz, hr⟩, rfl⟩)
      · refine ⟨Or.inl ((hsplit x).2 (Or.inl ho)),
          fun e => T.boundaryTorus_subset_exterior 0 e.1 ho, fun i v e => ?_⟩
        rw [← e.2] at ho
        have := (hcl i v).1 ((hsplit _).2 (Or.inl ho))
        exact e.1.1.not_ge this
      · rcases hz.lt_or_eq with hz | hz
        · refine ⟨Or.inr ⟨i, v, ⟨mem_tunnelModel_iff.2 ((modelDefect_neg_iff hz.le).2 hr).le, hz⟩,
            rfl⟩, fun e => hz.ne ((htor i v).1 e.1), fun j w e => ?_⟩
          obtain rfl : j = i := by
            by_contra hne
            exact disjoint_left.1 (hφ.2.1 hne) ⟨w, e.2⟩ (mem_range_self v)
          obtain rfl := (hφ.1 j).2 e.2
          exact ((modelDefect_neg_iff hz.le).2 hr).ne e.1.2
        · rw [sideSq_eq_one hz] at hr
          refine ⟨Or.inl ((hcl i v).2 hz.ge), fun e => e.2 i v ⟨⟨hz, hr⟩, rfl⟩, fun j w e => ?_⟩
          have h1 : |w 2| = 1 := (htor j w).1 (by
            show pageTunnel H G j w ∈ _
            rw [e.2]
            exact (htor i v).2 hz)
          exact e.1.1.not_ge h1.ge
  rw [tunnelExterior, closure_compl, hint, compl_union]
  rfl

omit [T2Space M] in
/-- The angle of the sweep lies in one turn, after the offset and before one turn less the offset
at the image, strictly between them inside the interval. -/
theorem sweepAngle_mem (q : M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let u := (1 - s) * pageOffset G q + s * (2 * π - pageOffset G (H (2 * π) q))
    u ∈ Icc (0 : ℝ) (2 * π) ∧ pageOffset G q ≤ u ∧ u ≤ 2 * π - pageOffset G (H (2 * π) q) ∧
      (0 < s → pageOffset G q < u) ∧ (s < 1 → u < 2 * π - pageOffset G (H (2 * π) q)) := by
  intro u
  obtain ⟨h1, h2⟩ := h.pageOffset_mem q
  obtain ⟨h3, h4⟩ := h.pageOffset_mem (H (2 * π) q)
  have hπ := Real.pi_pos
  have e1 : u - pageOffset G q =
      s * (2 * π - pageOffset G (H (2 * π) q) - pageOffset G q) := by ring
  have e2 : 2 * π - pageOffset G (H (2 * π) q) - u =
      (1 - s) * (2 * π - pageOffset G (H (2 * π) q) - pageOffset G q) := by ring
  have hD : 0 < 2 * π - pageOffset G (H (2 * π) q) - pageOffset G q := by linarith
  have ha : pageOffset G q ≤ u := by nlinarith [mul_nonneg hs.1 hD.le]
  have hb : u ≤ 2 * π - pageOffset G (H (2 * π) q) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hD.le]
  exact ⟨⟨h1.trans ha, hb.trans (sub_le_self _ h3)⟩, ha, hb, fun h0 => by nlinarith [mul_pos h0 hD],
    fun h0 => by nlinarith [mul_pos (sub_pos.2 h0) hD]⟩

/-- **The page sweeps the exterior.** -/
theorem image_pageSweep : pageSweep H G '' (cutPage θ T ×ˢ Icc (0 : ℝ) 1) =
    tunnelExterior T (pageTunnel H G) := by
  rw [h.tunnelExterior_eq]
  ext x
  constructor
  · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
    obtain ⟨hu, ha, hb, -, -⟩ := h.sweepAngle_mem q hs
    refine ⟨fun hm => hq.2 ((h.turn_mem_tube_iff _ _).1.1 hm), fun hm => ?_⟩
    rcases (h.turn_mem_openTunnels_iff hq hu).1 hm with e | e
    · exact ha.not_gt e
    · exact hb.not_gt (sub_lt_comm.1 e)
  · rintro ⟨hx, hn⟩
    have hxb := notMem_binding hx
    obtain ⟨u, hu, he⟩ : ∃ u ∈ Ico (0 : ℝ) (2 * π), (Circle.exp u : ℂ) = -θ x := by
      have hn1 : ‖-θ x‖ = 1 := by rw [norm_neg]; exact h.norm_eq_one x hxb
      set a := (-θ x).arg
      refine ⟨toIcoMod Real.two_pi_pos 0 a, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 a, ?_⟩
      have e : Circle.exp (toIcoMod Real.two_pi_pos 0 a) = Circle.exp a :=
        Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 a, by
          rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
          push_cast
          ring⟩
      rw [e, Circle.coe_exp]
      simpa [hn1] using Complex.norm_mul_exp_arg_mul_I (-θ x)
    set q := H (-u) x with hq'
    have hx' : x = H u q := by
      rw [hq', ← h.turn_add, add_neg_cancel]
      exact (h.isPageTurn.2.1 x).symm
    have hq : q ∈ cutPage θ T := by
      refine ⟨?_, fun hm => hx ((h.turn_mem_tube_iff _ _).1.1 hm)⟩
      show θ (H (-u) x) = -1
      rw [h.isPageTurn.2.2.2 _ _ hxb, Circle.exp_neg, Circle.coe_inv, he]
      have hne : θ x ≠ 0 := fun e => by simpa [e] using h.norm_eq_one x hxb
      field_simp
    have hI : u ∈ Icc (0 : ℝ) (2 * π) := ⟨hu.1, hu.2.le⟩
    rw [hx', h.turn_mem_openTunnels_iff hq hI, not_or, not_lt, not_lt] at hn
    set D := 2 * π - pageOffset G (H (2 * π) q) - pageOffset G q
    have hD : 0 < D := by
      linarith [(h.pageOffset_mem q).2, (h.pageOffset_mem (H (2 * π) q)).2, Real.pi_pos]
    refine ⟨(q, (u - pageOffset G q) / D), ⟨hq, div_nonneg (sub_nonneg.2 hn.1) hD.le,
      (div_le_one hD).2 (sub_le_sub (le_sub_comm.1 hn.2) le_rfl)⟩, ?_⟩
    rw [hx', pageSweep]
    congr 2
    field_simp
    ring

omit [T2Space M] in
/-- **What the sweep identifies**: only the top over a point outside the profiles with the bottom
over its image. -/
theorem pageSweep_eq_iff {q q' : M} (hq : q ∈ cutPage θ T) (hq' : q' ∈ cutPage θ T) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    pageSweep H G (q, s) = pageSweep H G (q', s') ↔ (q = q' ∧ s = s') ∨
      (s = 1 ∧ s' = 0 ∧ q' = H (2 * π) q ∧ q' ∉ pageProfile G) ∨
      (s = 0 ∧ s' = 1 ∧ q = H (2 * π) q' ∧ q ∉ pageProfile G) := by
  have hzero : ∀ {x : M}, x ∈ cutPage θ T → (x ∉ pageProfile G ↔ pageOffset G x = 0) :=
    fun hx => by
      rw [← h.pageOffset_pos_iff hx, not_lt]
      exact ⟨fun e => le_antisymm e (h.pageOffset_mem _).1, le_of_eq⟩
  have hend : ∀ {x : M} {t : ℝ}, x ∈ cutPage θ T → t ∈ Icc (0 : ℝ) 1 →
      ((1 - t) * pageOffset G x + t * (2 * π - pageOffset G (H (2 * π) x)) = 0 ↔
        t = 0 ∧ pageOffset G x = 0) ∧
      ((1 - t) * pageOffset G x + t * (2 * π - pageOffset G (H (2 * π) x)) = 2 * π ↔
        t = 1 ∧ pageOffset G (H (2 * π) x) = 0) := fun {x t} hx ht => by
    obtain ⟨-, ha, hb, ha', hb'⟩ := h.sweepAngle_mem x ht
    have h1 := (h.pageOffset_mem x).1
    have h2 := (h.pageOffset_mem (H (2 * π) x)).1
    refine ⟨⟨fun e => ?_, fun ⟨e1, e2⟩ => by simp [e1, e2]⟩,
      ⟨fun e => ?_, fun ⟨e1, e2⟩ => by simp [e1, e2]⟩⟩
    · exact ⟨(ht.1.eq_or_lt.resolve_right fun h0 => (ha' h0).not_ge (e.le.trans h1)).symm,
        le_antisymm
        (ha.trans e.le) h1⟩
    · exact ⟨ht.2.eq_or_lt.resolve_right fun h0 => by linarith [hb' h0], by linarith⟩
  constructor
  · intro he
    rcases h.turn_eq_turn hq hq' (h.sweepAngle_mem q hs).1 (h.sweepAngle_mem q' hs').1 he with
      ⟨e, rfl⟩ | ⟨e, e', rfl⟩ | ⟨e, e', rfl⟩
    · refine Or.inl ⟨rfl, ?_⟩
      have hD : 0 < 2 * π - pageOffset G (H (2 * π) q) - pageOffset G q := by
        linarith [(h.pageOffset_mem q).2, (h.pageOffset_mem (H (2 * π) q)).2, Real.pi_pos]
      exact mul_right_cancel₀ hD.ne' (by linarith)
    · obtain ⟨rfl, e2⟩ := (hend hq hs).2.1 e
      obtain ⟨rfl, -⟩ := (hend hq' hs').1.1 e'
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl, (hzero hq').2 e2⟩)
    · obtain ⟨rfl, e2⟩ := (hend hq hs).1.1 e
      obtain ⟨rfl, -⟩ := (hend hq' hs').2.1 e'
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl, (hzero hq).2 e2⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, hp⟩ | ⟨rfl, rfl, rfl, hp⟩)
    · rfl
    · have e := (hzero hq').1 hp
      simp [pageSweep, e, h.isPageTurn.2.1]
    · have e := (hzero hq).1 hp
      simp [pageSweep, e, h.isPageTurn.2.1]

/-- **The surface in the sweep**: over the rim, at the bottom over the closed profiles, and at the
top where the image is in them. -/
theorem pageSweep_mem_frontier_iff {q : M} (hq : q ∈ cutPage θ T) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    pageSweep H G (q, s) ∈ frontier (tunnelBody T (pageTunnel H G)) ↔
      q ∈ pageRim T ∨ (s = 0 ∧ q ∈ pageProfileClosure G) ∨
        (s = 1 ∧ H (2 * π) q ∈ pageProfileClosure G) := by
  have hφ := h.isTunnelCharts
  have hmem : pageSweep H G (q, s) ∈ tunnelExterior T (pageTunnel H G) :=
    h.image_pageSweep ▸ mem_image_of_mem _ ⟨hq, hs⟩
  rw [← tunnelExterior_inter_tunnelBody hφ, mem_inter_iff, and_iff_right hmem, tunnelBody_eq hφ,
    mem_union, pageSweep, (h.turn_mem_tube_iff _ _).2, h.mem_rim_iff hq]
  obtain ⟨hu, ha, hb, ha', hb'⟩ := h.sweepAngle_mem q hs
  set u := (1 - s) * pageOffset G q + s * (2 * π - pageOffset G (H (2 * π) q))
  rw [h.turn_mem_tunnels_iff hq hu]
  -- a strip point over the segment at angle at least the offset is on the profile
  have key : ∀ {v : E3}, v 0 ^ 2 + v 1 ^ 2 ≤ sideSq (v 2) →
      |v 0| ≤ profileWidth (v 1, v 2) ∧ v 1 ^ 2 ≤ sideSq (v 2) := fun {v} hv => by
    refine ⟨?_, by nlinarith⟩
    rw [profileWidth, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((by linarith : v 0 ^ 2 ≤ sideSq (v 2) - v 1 ^ 2).trans
      (le_max_left _ _))
  constructor
  · rintro (hr | ⟨i, v, ⟨hv, hz⟩, hcase⟩)
    · exact Or.inl hr
    have hv' := (modelDefect_nonpos_iff hz).1 (mem_tunnelModel_iff.1 hv)
    obtain ⟨hw, hy⟩ := key hv'
    right
    rcases hcase with ⟨e, rfl⟩ | ⟨e, he⟩
    · left
      refine ⟨hs.1.eq_or_lt.elim Eq.symm fun h0 => ?_,
        mem_iUnion.2 ⟨i, _, ⟨hz.le, hy⟩, rfl⟩⟩
      have h1 := ha' h0
      rw [h.pageOffset_strip, e] at h1
      linarith [Real.arctan_strictMono.lt_iff_lt.1 h1, le_abs_self (v 0)]
    · right
      refine ⟨hs.2.eq_or_lt.elim id fun h0 => ?_, he ▸ mem_iUnion.2 ⟨i, _, ⟨hz.le, hy⟩, rfl⟩⟩
      have h1 := hb' h0
      rw [he, h.pageOffset_strip, e] at h1
      have h2 : Real.arctan (profileWidth (v 1, v 2)) < Real.arctan (-(v 0)) := by
        rw [Real.arctan_neg]
        linarith
      linarith [Real.arctan_strictMono.lt_iff_lt.1 h2, neg_le_abs (v 0)]
  · have build : ∀ {x : M}, x ∈ pageProfileClosure G → ∀ σ : ℝ, σ ^ 2 = 1 →
        x ∈ T.closedTube ∨ ∃ i, ∃ v ∈ tunnelPiece,
          Real.arctan (v 0) = Real.arctan (σ * profileWidth (v 1, v 2)) ∧ x = G i (v 1, v 2) := by
      intro x hx σ hσ
      obtain ⟨i, p, ⟨hz, hy⟩, rfl⟩ := mem_iUnion.1 hx
      rcases hz.lt_or_eq with hz | hz
      · refine Or.inr ⟨i, WithLp.toLp 2 ![σ * profileWidth p, p.1, p.2], ⟨?_, by simpa using hz⟩,
          by simp, by simp⟩
        rw [mem_tunnelModel_iff, modelDefect_nonpos_iff (by simpa using hz)]
        simp [mul_pow, hσ, profileWidth, Real.sq_sqrt, sub_nonneg.2 hy]
      · exact Or.inl ((h.strip_mem_cutPage_iff i p).2.2 hz.ge)
    rintro (hr | ⟨rfl, hp⟩ | ⟨rfl, hp⟩)
    · exact Or.inl hr
    · rcases build hp 1 (by norm_num) with hc | ⟨i, v, hv, e, rfl⟩
      · exact Or.inl ((h.mem_rim_iff hq).1 hc)
      · exact Or.inr ⟨i, v, hv, Or.inl ⟨by simp [u, h.pageOffset_strip, e], rfl⟩⟩
    · rcases build hp (-1) (by norm_num) with hc | ⟨i, v, hv, e, he⟩
      · exact Or.inl ((h.mem_rim_iff hq).1 ((h.turn_mem_tube_iff _ _).2.1 hc))
      · refine Or.inr ⟨i, v, hv, Or.inr ⟨?_, he⟩⟩
        simp [u, he, h.pageOffset_strip, e, Real.arctan_neg, sub_eq_add_neg]

end IsPageTunnels

end FarFloer.LensSpace

end
