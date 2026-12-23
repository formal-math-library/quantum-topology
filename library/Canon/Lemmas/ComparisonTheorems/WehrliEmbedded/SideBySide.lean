/-
Curves and cobordisms side by side.
-/
import Canon.BarNatan.EmbeddedCob3

/-!
# Curves and cobordisms side by side

Properly embedded curves in the disc that do not meet form a properly embedded curve, and surfaces
in the cylinder that do not meet form a cobordism.  A surface that does not reach the side wall may
be shrunk into the cylinder over a smaller disc, to make room for others.

## Main results

* `ComparisonTheorems.WehrliEmbedded.isSmoothing_union`, `isCobordism_union`, `isVertical_union`.
* `ComparisonTheorems.WehrliEmbedded.isSmoothing_shrinkCurve`, `isCobordism_shrink`, `isVertical_shrink`.
-/

open Set Metric BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open scoped ContDiff

namespace ComparisonTheorems.WehrliEmbedded

variable {B B' T T' T₀ T₁ T₀' T₁' : Set ℂ} {C C' : Set (ℂ × ℝ)}

/-- Curves in the disc that do not meet form a curve. -/
theorem isSmoothing_union (h : IsSmoothing B T) (h' : IsSmoothing B' T') (hd : Disjoint T T') :
    IsSmoothing (B ∪ B') (T ∪ T') := by
  refine ⟨h.1.union h'.1, h.2.1.union h'.2.1, union_subset h.2.2.1 h'.2.2.1, ?_, by
    rw [union_inter_distrib_right, h.2.2.2.2, h'.2.2.2.2]⟩
  rintro p (hp | hp)
  · obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := h.2.2.2.1 p hp
    refine ⟨U \ T', g, hU.sdiff h'.2.1.isClosed, ⟨hpU, disjoint_left.1 hd hp⟩, hg,
      fun q hq => hv q hq.1, Set.ext fun q => ?_⟩
    have := Set.ext_iff.1 heq q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_sdiff] at this ⊢
    tauto
  · obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := h'.2.2.2.1 p hp
    refine ⟨U \ T, g, hU.sdiff h.2.1.isClosed, ⟨hpU, disjoint_right.1 hd hp⟩, hg,
      fun q hq => hv q hq.1, Set.ext fun q => ?_⟩
    have := Set.ext_iff.1 heq q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_sdiff] at this ⊢
    tauto

/-- Surfaces in the cylinder that do not meet form a cobordism. -/
theorem isCobordism_union (h : IsCobordism B T₀ T₁ C) (h' : IsCobordism B' T₀' T₁' C')
    (hd : Disjoint C C') : IsCobordism (B ∪ B') (T₀ ∪ T₀') (T₁ ∪ T₁') (C ∪ C') := by
  obtain ⟨hT₀, hT₁, hc, hs, hn, hbot, htop, hwall⟩ := h
  obtain ⟨hT₀', hT₁', hc', hs', hn', hbot', htop', hwall'⟩ := h'
  refine ⟨isSmoothing_union hT₀ hT₀' (disjoint_left.2 fun z hz hz' => disjoint_left.1 hd
    ((hbot z).2 hz) ((hbot' z).2 hz')), isSmoothing_union hT₁ hT₁' (disjoint_left.2 fun z hz hz' =>
    disjoint_left.1 hd ((htop z).2 hz) ((htop' z).2 hz')), hc.union hc', union_subset hs hs', ?_,
    fun z => or_congr (hbot z) (hbot' z), fun z => or_congr (htop z) (htop' z),
    fun z t hz => (or_congr (hwall z t hz) (hwall' z t hz)).trans or_and_right.symm⟩
  rintro p (hp | hp)
  · obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hn p hp
    refine ⟨U \ C', g, hU.sdiff hc'.isClosed, ⟨hpU, disjoint_left.1 hd hp⟩, hg,
      fun q hq => hv q hq.1, Set.ext fun q => ?_⟩
    have := Set.ext_iff.1 heq q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_sdiff] at this ⊢
    tauto
  · obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hn' p hp
    refine ⟨U \ C, g, hU.sdiff hc.isClosed, ⟨hpU, disjoint_right.1 hd hp⟩, hg,
      fun q hq => hv q hq.1, Set.ext fun q => ?_⟩
    have := Set.ext_iff.1 heq q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_sdiff] at this ⊢
    tauto

/-- Sets that are vertical near the two discs form one. -/
theorem isVertical_union (h : IsVertical C) (h' : IsVertical C') : IsVertical (C ∪ C') := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ε', hε', h'⟩ := h'
  exact ⟨min ε ε', lt_min hε hε', fun z t =>
    ⟨fun h0 h1 => or_congr ((h z t).1 h0 (h1.trans_le (min_le_left _ _)))
      ((h' z t).1 h0 (h1.trans_le (min_le_right _ _))),
    fun h0 h1 => or_congr ((h z t).2 (by linarith [min_le_left ε ε']) h1)
      ((h' z t).2 (by linarith [min_le_right ε ε']) h1)⟩⟩

/-- The points of the plane whose place in the disc of radius `r` about `c` is in the set `T`. -/
def shrinkCurve (c : ℂ) (r : ℝ) (T : Set ℂ) : Set ℂ :=
  {z | r⁻¹ • (z - c) ∈ T}

/-- The points over the disc of radius `r` about `c` whose place in it is in the set `C`. -/
def shrink (c : ℂ) (r : ℝ) (C : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  {q | (r⁻¹ • (q.1 - c), q.2) ∈ C}

variable {c : ℂ} {r : ℝ}

/-- A point whose place in the smaller disc is inside that disc lies inside the unit disc. -/
theorem norm_lt_one_of_shrink (hr : 0 < r) (hc : ‖c‖ + r ≤ 1) {z : ℂ} (hz : ‖r⁻¹ • (z - c)‖ < 1) :
    ‖z‖ < 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_one₀ hr] at hz
  linarith [norm_le_norm_add_norm_sub' z c]

/-- A closed curve in the disc may be shrunk into a smaller disc. -/
theorem isSmoothing_shrinkCurve (hr : 0 < r) (hc : ‖c‖ + r ≤ 1) (h : IsSmoothing ∅ T) :
    IsSmoothing ∅ (shrinkCurve c r T) := by
  obtain ⟨-, hT, hs, hn, hb⟩ := h
  have hT1 : ∀ z ∈ T, ‖z‖ < 1 := fun z hz => (mem_closedBall_zero_iff.1 (hs hz)).lt_of_ne fun h1 =>
    notMem_empty z (hb ▸ ⟨hz, mem_sphere_zero_iff_norm.2 h1⟩)
  have h1 : ∀ z ∈ shrinkCurve c r T, ‖z‖ < 1 := fun z hz => norm_lt_one_of_shrink hr hc (hT1 _ hz)
  have hcont : Continuous fun z : ℂ => r⁻¹ • (z - c) := by fun_prop
  refine ⟨finite_empty, (isCompact_closedBall 0 1).of_isClosed_subset (hT.isClosed.preimage hcont)
    fun z hz => mem_closedBall_zero_iff.2 (h1 z hz).le, fun z hz =>
    mem_closedBall_zero_iff.2 (h1 z hz).le, fun p hp => ?_, eq_empty_of_forall_notMem fun z hz =>
    (h1 z hz.1).ne (mem_sphere_zero_iff_norm.1 hz.2)⟩
  obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hn _ hp
  refine ⟨(fun z => r⁻¹ • (z - c)) ⁻¹' (U ∩ ball 0 1), fun z => g (r⁻¹ • (z - c)),
    (hU.inter isOpen_ball).preimage hcont, ⟨hpU, mem_ball_zero_iff.2 (hT1 _ hp)⟩,
    hg.comp (by fun_prop), fun q hq => ?_, Set.ext fun q => ?_⟩
  · obtain ⟨v, -, hv⟩ := hv _ hq.1
    refine ⟨r • v, fun h => absurd h
      (norm_lt_one_of_shrink hr hc (mem_ball_zero_iff.1 hq.2)).ne, ?_⟩
    have h2 : HasFDerivAt (fun z : ℂ => r⁻¹ • (z - c)) (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) q :=
      ((hasFDerivAt_id q).sub_const c).const_smul r⁻¹
    have h3 : HasFDerivAt (fun z => g (r⁻¹ • (z - c))) _ q :=
      ((hg.differentiable (by simp)) _).hasFDerivAt.comp q h2
    rw [h3.fderiv]
    show fderiv ℝ g (r⁻¹ • (q - c)) (r⁻¹ • r • v) ≠ 0
    rwa [inv_smul_smul₀ hr.ne']
  · have h2 := Set.ext_iff.1 heq (r⁻¹ • (q - c))
    have h3 : ‖r⁻¹ • (q - c)‖ < 1 → ‖q‖ ≤ 1 := fun h => (norm_lt_one_of_shrink hr hc h).le
    have h4 : ‖r⁻¹ • (q - c)‖ < 1 → ‖r⁻¹ • (q - c)‖ ≤ 1 := le_of_lt
    simp only [shrinkCurve, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_ball_zero_iff,
      mem_closedBall_zero_iff] at h2 ⊢
    tauto

/-- A surface without boundary points does not reach the side wall. -/
theorem norm_fst_lt_one (h : IsCobordism ∅ T₀ T₁ C) {q : ℂ × ℝ} (hq : q ∈ C) : ‖q.1‖ < 1 :=
  (mem_solidCylinder'.1 (h.2.2.2.1 hq)).1.lt_of_ne fun h1 => ((h.2.2.2.2.2.2.2 q.1 q.2 h1).1 hq).1

/-- A surface that has been shrunk lies over the smaller disc. -/
theorem disjoint_shrink (hr : 0 < r) (h : IsCobordism ∅ T₀ T₁ C) {A : Set (ℂ × ℝ)}
    (hA : ∀ q ∈ A, r ≤ ‖q.1 - c‖) : Disjoint A (shrink c r C) :=
  disjoint_left.2 fun q hq hq' => by
    have h1 := norm_fst_lt_one h hq'
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_one₀ hr] at h1
    exact h1.not_ge (hA q hq)

/-- A surface that does not reach the side wall may be shrunk into the cylinder over a smaller
disc. -/
theorem isCobordism_shrink (hr : 0 < r) (hc : ‖c‖ + r ≤ 1) (h : IsCobordism ∅ T₀ T₁ C) :
    IsCobordism ∅ (shrinkCurve c r T₀) (shrinkCurve c r T₁) (shrink c r C) := by
  have hC1 : ∀ q ∈ C, ‖q.1‖ < 1 := fun q => norm_fst_lt_one h
  obtain ⟨hT₀, hT₁, hC, hs, hn, hbot, htop, -⟩ := h
  have h1 : ∀ q ∈ shrink c r C, ‖q.1‖ < 1 := fun q hq => norm_lt_one_of_shrink hr hc (hC1 _ hq)
  have h2 : shrink c r C ⊆ solidCylinder := fun q hq =>
    mem_solidCylinder.2 ⟨(h1 q hq).le, (mem_solidCylinder.1 (hs hq)).2⟩
  have hcont : Continuous fun q : ℂ × ℝ => (r⁻¹ • (q.1 - c), q.2) := by fun_prop
  refine ⟨isSmoothing_shrinkCurve hr hc hT₀, isSmoothing_shrinkCurve hr hc hT₁,
    ((isCompact_closedBall 0 1).prod isCompact_Icc).of_isClosed_subset
      (hC.isClosed.preimage hcont) h2, h2, fun p hp => ?_, fun z => hbot _, fun z => htop _,
    fun z t hz => iff_of_false (fun h => (h1 _ h).ne hz) fun h => h.1⟩
  obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hn _ hp
  refine ⟨(fun q => (r⁻¹ • (q.1 - c), q.2)) ⁻¹' (U ∩ Prod.fst ⁻¹' ball 0 1),
    fun q => g (r⁻¹ • (q.1 - c), q.2),
    (hU.inter (isOpen_ball.preimage continuous_fst)).preimage hcont,
    ⟨hpU, mem_ball_zero_iff.2 (hC1 _ hp)⟩, hg.comp (by fun_prop), fun q hq => ?_,
    Set.ext fun q => ?_⟩
  · obtain ⟨v, hv0, hv⟩ := hv _ hq.1
    refine ⟨(r • v.1, v.2), ⟨fun h => absurd h
      (norm_lt_one_of_shrink hr hc (mem_ball_zero_iff.1 hq.2)).ne, hv0.2⟩, ?_⟩
    have h3 : HasFDerivAt (fun q : ℂ × ℝ => (r⁻¹ • (q.1 - c), q.2))
        ((r⁻¹ • ContinuousLinearMap.fst ℝ ℂ ℝ).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)) q :=
      ((hasFDerivAt_fst.sub_const c).const_smul r⁻¹).prodMk hasFDerivAt_snd
    have h4 : HasFDerivAt (fun q : ℂ × ℝ => g (r⁻¹ • (q.1 - c), q.2)) _ q :=
      ((hg.differentiable (by simp)) _).hasFDerivAt.comp q h3
    rw [h4.fderiv]
    show fderiv ℝ g (r⁻¹ • (q.1 - c), q.2) (r⁻¹ • r • v.1, v.2) ≠ 0
    rwa [inv_smul_smul₀ hr.ne']
  · have h3 := Set.ext_iff.1 heq (r⁻¹ • (q.1 - c), q.2)
    have h4 : ‖r⁻¹ • (q.1 - c)‖ < 1 → ‖q.1‖ ≤ 1 := fun h => (norm_lt_one_of_shrink hr hc h).le
    have h5 : ‖r⁻¹ • (q.1 - c)‖ < 1 → ‖r⁻¹ • (q.1 - c)‖ ≤ 1 := le_of_lt
    simp only [shrink, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_ball_zero_iff,
      mem_solidCylinder'] at h3 ⊢
    tauto

/-- A set that is vertical near the two discs stays so. -/
theorem isVertical_shrink (h : IsVertical C) (c : ℂ) (r : ℝ) : IsVertical (shrink c r C) := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun z t => h (r⁻¹ • (z - c)) t⟩

end ComparisonTheorems.WehrliEmbedded
