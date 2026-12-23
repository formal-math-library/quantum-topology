/-
Tests for the cobordisms in the cylinder over a disc.
-/
import Canon.BarNatan.CylinderCobordism
import Canon.Lemmas.BarNatan.CylinderModels

/-!
# Tests for the cobordisms in the cylinder over a disc

Examples: the vertical curtain over the real diameter of the disc (the identity cobordism of the
smoothing with one arc), a round sphere inside the cylinder (a closed surface, a cobordism from
the empty smoothing to itself), the curtain together with the sphere, a cup (the birth of a
round loop), and a saddle between the two smoothings with four boundary points.  The curtain
with the sphere is a cobordism other than the curtain, for it is not connected; so the
cobordisms from the diameter to itself form a type with more than one element.  A twist of the
cylinder that fixes its boundary carries the curtain to another surface, isotopic to it.

Things that fail: a solid ball (not a surface), a horizontal disc (its boundary is a horizontal
circle in the side wall), an open horizontal disc (not compact), the upper disc (it lies in the
boundary of the cylinder), a circle touching the boundary circle of the disc from the inside
(not a smoothing), and the cup read from the top to the bottom.  Two surfaces that differ in the
boundary of the cylinder are never isotopic.
-/

namespace BarNatan

namespace CylinderCobordism

open Set Metric Filter Topology CylinderModels
open scoped ContDiff

/-! ### The solid cylinder and the tangent vectors of its boundary -/

/-- The solid cylinder consists of the points `(z, t)` with `‖z‖ ≤ 1` and `0 ≤ t ≤ 1`. -/
theorem mem_solidCylinder_iff (z : ℂ) (t : ℝ) :
    (z, t) ∈ solidCylinder ↔ ‖z‖ ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 := by
  simp [solidCylinder]

/-- The solid cylinder is compact. -/
theorem isCompact_solidCylinder : IsCompact solidCylinder :=
  (isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc

/-- At the point `1` of the unit circle the tangent vectors are the vertical ones. -/
theorem isTangentToDisc_one_iff (v : ℂ) : IsTangentToDisc 1 v ↔ v.re = 0 := by
  simp [IsTangentToDisc]

/-- The vector `i z` is tangent to the unit circle at each of its points `z`. -/
theorem isTangentToDisc_I_mul (z : ℂ) : IsTangentToDisc z (Complex.I * z) := by
  intro _
  simp only [Complex.I_mul_re, Complex.I_mul_im]
  ring

/-- At a point off the unit circle every vector counts as tangent. -/
theorem isTangentToDisc_of_norm_ne_one {z : ℂ} (hz : ‖z‖ ≠ 1) (v : ℂ) : IsTangentToDisc z v :=
  fun h => absurd h hz

/-- At a point of the upper disc, off the corner circle, the tangent vectors are the horizontal
ones. -/
theorem isTangentToCylinder_top_iff (v : ℂ × ℝ) : IsTangentToCylinder (0, 1) v ↔ v.2 = 0 := by
  simp [IsTangentToCylinder, IsTangentToDisc]

/-- At a point of the side wall, off the corner circles, the tangent vectors are those whose
horizontal part is tangent to the unit circle. -/
theorem isTangentToCylinder_wall_iff (v : ℂ × ℝ) :
    IsTangentToCylinder (1, 1 / 2) v ↔ v.1.re = 0 := by
  simp [IsTangentToCylinder, IsTangentToDisc]

/-- At a point of the lower corner circle the tangent vectors are those tangent to this
circle. -/
theorem isTangentToCylinder_corner_iff (v : ℂ × ℝ) :
    IsTangentToCylinder (1, 0) v ↔ v.1.re = 0 ∧ v.2 = 0 := by
  simp [IsTangentToCylinder, IsTangentToDisc]

/-- At a point inside the cylinder every vector counts as tangent. -/
theorem isTangentToCylinder_inside (v : ℂ × ℝ) : IsTangentToCylinder (0, 1 / 2) v := by
  simp [IsTangentToCylinder, IsTangentToDisc]

/-! ### Examples of smoothings and of cobordisms -/

/-- Example.  The empty curve is a smoothing without boundary points. -/
theorem isSmoothing_empty : IsSmoothing ∅ ∅ :=
  ⟨finite_empty, isCompact_empty, empty_subset _, fun _ hp => absurd hp (notMem_empty _),
    empty_inter _⟩

/-- Example.  The real diameter of the disc is a smoothing with the boundary points `1` and
`-1`: one arc. -/
theorem isSmoothing_diameter :
    IsSmoothing {1, -1} {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} := by
  refine ⟨Set.toFinite _, ?_, fun z hz => hz.1, ?_, ?_⟩
  · exact (isCompact_closedBall (0 : ℂ) 1).inter_right
      (isClosed_eq Complex.continuous_im continuous_const)
  · intro p hp
    refine ⟨{z | z.re ≠ 0} ∪ ball (0 : ℂ) 1, Complex.imCLM,
      (isOpen_ne_fun Complex.continuous_re continuous_const).union isOpen_ball, ?_,
      Complex.imCLM.contDiff, ?_, ?_⟩
    · by_cases h : p.re = 0
      · right
        have : p = 0 := Complex.ext h hp.2
        rw [this]
        exact mem_ball_self one_pos
      · exact Or.inl h
    · intro q hq
      rw [Complex.imCLM.fderiv]
      by_cases h : ‖q‖ = 1
      · refine ⟨Complex.I * q, isTangentToDisc_I_mul q, ?_⟩
        rcases hq with hq | hq
        · simpa using hq
        · rw [mem_ball_zero_iff, h] at hq
          exact absurd hq (lt_irrefl _)
      · exact ⟨Complex.I, isTangentToDisc_of_norm_ne_one h _, by simp⟩
    · ext q
      simp only [mem_inter_iff, mem_ofPred_eq, Complex.imCLM_apply]
      tauto
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_sphere_iff_norm, sub_zero,
      mem_insert_iff, mem_singleton_iff, mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨⟨-, him⟩, hz⟩
      exact (im_eq_zero_iff_of_norm_eq_one hz).1 him
    · rintro (rfl | rfl) <;> simp

/-- Example.  A round loop inside the disc is a smoothing without boundary points. -/
theorem isSmoothing_loop : IsSmoothing ∅ (sphere (0 : ℂ) (1 / 2)) := by
  refine ⟨finite_empty, isCompact_sphere _ _,
    (sphere_subset_closedBall).trans (closedBall_subset_closedBall (by norm_num)), ?_, ?_⟩
  · intro p hp
    refine ⟨{q | q ≠ 0 ∧ ‖q‖ < 1}, fun z => z.re ^ 2 + z.im ^ 2 - 1 / 4,
      isOpen_ne.inter (isOpen_lt continuous_norm continuous_const), ?_, contDiff_loopEq,
      fun q hq => ⟨q, fun h => absurd h hq.2.ne, ?_⟩, ?_⟩
    · rw [mem_sphere_iff_norm, sub_zero] at hp
      refine ⟨fun h => ?_, by rw [hp]; norm_num⟩
      rw [h, norm_zero] at hp
      norm_num at hp
    · rw [fderiv_loopEq_apply]
      have hpos : 0 < ‖q‖ ^ 2 := by
        have : q ≠ 0 := hq.1
        positivity
      rw [← re_mul_re_add_im_mul_im] at hpos
      nlinarith
    · ext q
      constructor
      · rintro ⟨hq, hqU⟩
        exact ⟨hqU, (sphere_subset_closedBall.trans
          (closedBall_subset_closedBall (by norm_num))) hq, (mem_sphere_zero_half_iff q).1 hq⟩
      · rintro ⟨hqU, -, hq⟩
        exact ⟨(mem_sphere_zero_half_iff q).2 hq, hqU⟩
  · ext q
    constructor
    · rintro ⟨hq, hq1⟩
      rw [mem_sphere_iff_norm, sub_zero] at hq hq1
      rw [hq] at hq1
      norm_num at hq1
    · exact fun h => absurd h (notMem_empty _)

/-- Example.  The empty surface is a cobordism from the empty smoothing to itself. -/
theorem isCobordism_empty : IsCobordism ∅ ∅ ∅ ∅ :=
  ⟨isSmoothing_empty, isSmoothing_empty, isCompact_empty, empty_subset _,
    fun _ hp => absurd hp (notMem_empty _), fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ _ _ => ⟨fun h => absurd h (notMem_empty _), fun h => absurd h.1 (notMem_empty _)⟩⟩

/-- Example.  **Vertical curtains.**  The curtain over the real diameter of the disc, the
identity cobordism of the smoothing made of this one arc, is a cobordism from the diameter to
itself. -/
theorem isCobordism_curtain :
    IsCobordism {1, -1} {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0}
      {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} := by
  refine ⟨isSmoothing_diameter, isSmoothing_diameter,
    isCompact_solidCylinder.inter_right isClosed_setOf_fst_im_eq_zero, fun q hq => hq.1, ?_, ?_,
    ?_, ?_⟩
  · intro p hp
    refine ⟨_, imFst, isOpen_setOf_re_ne_zero_union, mem_setOf_re_ne_zero_union hp.2,
      imFst.contDiff, fun q hq => ?_, ?_⟩
    · rw [imFst.fderiv]
      by_cases h : ‖q.1‖ = 1
      · refine ⟨(Complex.I * q.1, 0), ⟨isTangentToDisc_I_mul q.1, fun _ => rfl⟩, ?_⟩
        rcases hq with hq | hq
        · simpa [imFst_apply] using hq
        · rw [mem_ofPred_eq, h] at hq
          exact absurd hq (lt_irrefl _)
      · exact ⟨(Complex.I, 0), ⟨isTangentToDisc_of_norm_ne_one h _, fun _ => rfl⟩,
          by simp [imFst_apply]⟩
    · ext q
      simp only [mem_inter_iff, mem_ofPred_eq, imFst_apply]
      tauto
  · intro z
    simp [solidCylinder]
  · intro z
    simp [solidCylinder]
  · intro z t hz
    simp only [solidCylinder, mem_ofPred_eq, mem_prod, mem_closedBall, dist_zero_right,
      hz, le_refl, true_and, mem_insert_iff, mem_singleton_iff]
    rw [im_eq_zero_iff_of_norm_eq_one hz]
    tauto

/-- Example.  A round sphere inside the cylinder is a closed surface: a cobordism from the empty
smoothing to itself. -/
theorem isCobordism_roundSphere :
    IsCobordism ∅ ∅ ∅
      {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16} := by
  have hsub : ∀ q : ℂ × ℝ, sqDist q = 1 / 16 →
      ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧ 1 / 4 ≤ q.1.im :=
    fun q hq => lt_of_sqDist_le (le_of_eq hq)
  have hcyl : {q : ℂ × ℝ | sqDist q = 1 / 16} ⊆ solidCylinder := fun q hq =>
    ⟨mem_closedBall_zero_iff.2 (hsub q hq).1.le, (hsub q hq).2.1.le, (hsub q hq).2.2.1.le⟩
  refine ⟨isSmoothing_empty, isSmoothing_empty, isCompact_solidCylinder.of_isClosed_subset
    (isClosed_eq contDiff_sqDist.continuous continuous_const) hcyl, hcyl, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : sqDist p = 1 / 16 := hp
    refine ⟨_, fun q => sqDist q - 1 / 16, isOpen_setOf_sqDist_pos,
      ⟨by rw [hp']; norm_num, (hsub p hp).1, (hsub p hp).2.1, (hsub p hp).2.2.1⟩,
      contDiff_sqDist.sub contDiff_const, fun q hq => ?_, ?_⟩
    · exact ⟨(q.1 - Complex.I / 2, q.2 - 1 / 2),
        ⟨fun h => absurd h hq.2.1.ne, fun h => h.elim (fun h => absurd h hq.2.2.1.ne')
          fun h => absurd h hq.2.2.2.ne⟩, fderiv_sqDist_ne_zero hq.1⟩
    · ext q
      constructor
      · rintro ⟨hq, hqU⟩
        exact ⟨hqU, hcyl hq, sub_eq_zero.2 hq⟩
      · rintro ⟨hqU, -, hq⟩
        exact ⟨sub_eq_zero.1 hq, hqU⟩
  · intro z
    exact ⟨fun h => absurd (hsub _ h).2.1 (lt_irrefl _), fun h => absurd h (notMem_empty _)⟩
  · intro z
    exact ⟨fun h => absurd (hsub _ h).2.2.1 (lt_irrefl _), fun h => absurd h (notMem_empty _)⟩
  · intro z t hz
    exact ⟨fun h => absurd (hsub _ h).1 (by simp [hz]), fun h => absurd h.1 (notMem_empty _)⟩

/-- A cobordism together with a closed surface in the cylinder that does not meet it is a
cobordism again: cobordisms need not be connected. -/
theorem IsCobordism.union {B T₀ T₁ : Set ℂ} {C C' : Set (ℂ × ℝ)} (h : IsCobordism B T₀ T₁ C)
    (h' : IsCobordism ∅ ∅ ∅ C') (hd : Disjoint C C') : IsCobordism B T₀ T₁ (C ∪ C') := by
  obtain ⟨hT₀, hT₁, hc, hsub, hneat, hbot, htop, hside⟩ := h
  obtain ⟨-, -, hc', hsub', hneat', hbot', htop', hside'⟩ := h'
  obtain ⟨V, V', hV, hV', hCV, hCV', hVV'⟩ := SeparatedNhds.of_isCompact_isCompact hc hc' hd
  refine ⟨hT₀, hT₁, hc.union hc', union_subset hsub hsub', ?_, ?_, ?_, ?_⟩
  · rintro p (hp | hp)
    · obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hneat p hp
      refine ⟨U ∩ V, g, hU.inter hV, ⟨hpU, hCV hp⟩, hg, fun q hq => hv q hq.1, ?_⟩
      ext q
      constructor
      · rintro ⟨hq | hq, hqU, hqV⟩
        · have : q ∈ {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} := heq ▸ (⟨hq, hqU⟩ : q ∈ C ∩ U)
          exact ⟨⟨hqU, hqV⟩, this.2⟩
        · exact absurd (hCV' hq) (disjoint_left.1 hVV' hqV)
      · rintro ⟨⟨hqU, hqV⟩, hq⟩
        have : q ∈ C ∩ U := heq ▸ (⟨hqU, hq⟩ : q ∈ {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0})
        exact ⟨Or.inl this.1, hqU, hqV⟩
    · obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hneat' p hp
      refine ⟨U ∩ V', g, hU.inter hV', ⟨hpU, hCV' hp⟩, hg, fun q hq => hv q hq.1, ?_⟩
      ext q
      constructor
      · rintro ⟨hq | hq, hqU, hqV⟩
        · exact absurd hqV (disjoint_left.1 hVV' (hCV hq))
        · have : q ∈ {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} := heq ▸ (⟨hq, hqU⟩ : q ∈ C' ∩ U)
          exact ⟨⟨hqU, hqV⟩, this.2⟩
      · rintro ⟨⟨hqU, hqV⟩, hq⟩
        have : q ∈ C' ∩ U := heq ▸ (⟨hqU, hq⟩ : q ∈ {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0})
        exact ⟨Or.inr this.1, hqU, hqV⟩
  · intro z
    rw [mem_union, hbot, hbot', mem_empty_iff_false, or_false]
  · intro z
    rw [mem_union, htop, htop', mem_empty_iff_false, or_false]
  · intro z t hz
    rw [mem_union, hside z t hz, hside' z t hz, mem_empty_iff_false, false_and, or_false]

/-- Example.  **A vertical curtain and a closed surface.**  The curtain over the real diameter
together with a round sphere beside it is a cobordism from the diameter to itself. -/
theorem isCobordism_curtain_union_roundSphere :
    IsCobordism {1, -1} {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0}
      ({q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} ∪
        {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16}) := by
  refine isCobordism_curtain.union isCobordism_roundSphere (disjoint_left.2 fun q hq hq' => ?_)
  have h1 : q.1.im = 0 := hq.2
  have h2 := (lt_of_sqDist_le (le_of_eq hq')).2.2.2
  rw [h1] at h2
  norm_num at h2

/-- Example.  **A cup.**  The lower half of the round sphere of radius `1 / 2` about the centre
of the upper disc is a cobordism from the empty smoothing to a round loop: the birth of a
loop. -/
theorem isCobordism_cup :
    IsCobordism ∅ ∅ (sphere (0 : ℂ) (1 / 2))
      {q : ℂ × ℝ | q ∈ solidCylinder ∧ ‖q.1‖ ^ 2 + (q.2 - 1) ^ 2 = 1 / 4} := by
  have hiff : ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + (q.2 - 1) ^ 2 = 1 / 4 ↔
      q.1.re ^ 2 + q.1.im ^ 2 + (q.2 - 1) ^ 2 - 1 / 4 = 0 := fun q => by
    have h := re_mul_re_add_im_mul_im q.1
    constructor <;> intro h' <;> linarith
  have hclosed : IsClosed {q : ℂ × ℝ | ‖q.1‖ ^ 2 + (q.2 - 1) ^ 2 = 1 / 4} :=
    isClosed_eq (((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)) continuous_const
  refine ⟨⟨finite_empty, isCompact_empty, empty_subset _, fun _ hp => absurd hp (notMem_empty _),
    empty_inter _⟩, isSmoothing_loop,
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).inter_right hclosed,
    fun q hq => hq.1, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp1 : ‖p.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.1.1
    have hp2 : 0 ≤ p.2 ∧ p.2 ≤ 1 := hp.1.2
    have hpe : ‖p.1‖ ^ 2 + (p.2 - 1) ^ 2 = 1 / 4 := hp.2
    have hn := norm_nonneg p.1
    by_cases h0 : p.1 = 0
    · refine ⟨{q | ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < 1},
        fun q => q.1.re ^ 2 + q.1.im ^ 2 + (q.2 - 1) ^ 2 - 1 / 4,
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)), ?_, contDiff_cupEq,
        fun q hq => ⟨(0, 1), ⟨fun h => absurd h hq.1.ne, fun h => h.elim
          (fun h => absurd h hq.2.1.ne') fun h => absurd h hq.2.2.ne⟩, ?_⟩, ?_⟩
      · rw [h0, norm_zero] at hpe
        have h2 : p.2 = 1 / 2 := by nlinarith
        exact ⟨by rw [h0, norm_zero]; exact one_pos, by rw [h2]; norm_num,
          by rw [h2]; norm_num⟩
      · rw [fderiv_cupEq_apply]
        have : q.2 - 1 ≠ 0 := sub_ne_zero.2 hq.2.2.ne
        simpa using this
      · ext q
        constructor
        · rintro ⟨hq, hqU⟩
          exact ⟨hqU, hq.1, (hiff q).1 hq.2⟩
        · rintro ⟨hqU, hq, hq0⟩
          exact ⟨⟨hq, (hiff q).2 hq0⟩, hqU⟩
    · refine ⟨{q | q.1 ≠ 0 ∧ ‖q.1‖ < 1 ∧ 0 < q.2},
        fun q => q.1.re ^ 2 + q.1.im ^ 2 + (q.2 - 1) ^ 2 - 1 / 4,
        (isOpen_ne_fun continuous_fst continuous_const).inter
          ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
            (isOpen_lt continuous_const continuous_snd)), ?_, contDiff_cupEq,
        fun q hq => ⟨(q.1, 0), ⟨fun h => absurd h hq.2.1.ne, fun _ => rfl⟩, ?_⟩, ?_⟩
      · have hpos : 0 < ‖p.1‖ := norm_pos_iff.2 h0
        refine ⟨h0, ?_, ?_⟩
        · show ‖p.1‖ < 1
          nlinarith
        · show 0 < p.2
          nlinarith
      · rw [fderiv_cupEq_apply]
        have hpos : 0 < ‖q.1‖ ^ 2 := by
          have : q.1 ≠ 0 := hq.1
          positivity
        rw [← re_mul_re_add_im_mul_im] at hpos
        simp only [mul_zero, add_zero]
        nlinarith
      · ext q
        constructor
        · rintro ⟨hq, hqU⟩
          exact ⟨hqU, hq.1, (hiff q).1 hq.2⟩
        · rintro ⟨hqU, hq, hq0⟩
          exact ⟨⟨hq, (hiff q).2 hq0⟩, hqU⟩
  · intro z
    refine ⟨fun h => ?_, fun h => absurd h (notMem_empty _)⟩
    have h2 : ‖z‖ ^ 2 + ((0 : ℝ) - 1) ^ 2 = 1 / 4 := h.2
    nlinarith [sq_nonneg ‖z‖]
  · intro z
    rw [mem_sphere_iff_norm, sub_zero]
    constructor
    · intro h
      have h2 : ‖z‖ ^ 2 + ((1 : ℝ) - 1) ^ 2 = 1 / 4 := h.2
      have h0 := norm_nonneg z
      have : (‖z‖ - 1 / 2) * (‖z‖ + 1 / 2) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · linarith
    · intro h
      refine ⟨⟨mem_closedBall_zero_iff.2 (by rw [h]; norm_num), zero_le_one, le_rfl⟩, ?_⟩
      show ‖z‖ ^ 2 + ((1 : ℝ) - 1) ^ 2 = 1 / 4
      rw [h]
      norm_num
  · intro z t hz
    refine ⟨fun h => ?_, fun h => absurd h.1 (notMem_empty _)⟩
    have h2 : ‖z‖ ^ 2 + (t - 1) ^ 2 = 1 / 4 := h.2
    rw [hz] at h2
    nlinarith [sq_nonneg (t - 1)]

/-- Example.  A level `2 x y = c (1 - ‖z‖ ^ 2)` of the saddle, for `c ≠ 0` with `c ^ 2 < 1`, is a
smoothing with the four boundary points `1`, `-1`, `i` and `-i`: two arcs, which lie in the
quadrants where `x y` has the sign of `c`. -/
theorem isSmoothing_saddleLevel {c : ℝ} (hc : c ≠ 0) (hc' : c ^ 2 < 1) :
    IsSmoothing {1, -1, Complex.I, -Complex.I}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = c * (1 - ‖z‖ ^ 2)} := by
  have hiff : ∀ z : ℂ, 2 * z.re * z.im = c * (1 - ‖z‖ ^ 2) ↔
      2 * z.re * z.im - c * (1 - (z.re ^ 2 + z.im ^ 2)) = 0 := fun z => by
    rw [← re_mul_re_add_im_mul_im, sub_eq_zero, sq, sq]
  have hclosed : IsClosed {z : ℂ | 2 * z.re * z.im = c * (1 - ‖z‖ ^ 2)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine ⟨Set.toFinite _, (isCompact_closedBall (0 : ℂ) 1).inter_right hclosed,
    fun z hz => hz.1, ?_, ?_⟩
  · intro p hp
    have hp1 : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.1
    have hpe := (hiff p).1 hp.2
    have hn := re_mul_re_add_im_mul_im p
    by_cases hd : p.re ^ 2 = p.im ^ 2
    · refine ⟨{q | q ≠ 0 ∧ ‖q‖ < 1},
        fun z => 2 * z.re * z.im - c * (1 - (z.re ^ 2 + z.im ^ 2)),
        isOpen_ne.inter (isOpen_lt continuous_norm continuous_const), ⟨?_, ?_⟩,
        contDiff_saddleLevel c, fun q hq =>
          ⟨⟨2 * q.im + 2 * c * q.re, 2 * q.re + 2 * c * q.im⟩, fun h => absurd h hq.2.ne, ?_⟩, ?_⟩
      · rintro rfl
        simp at hpe
        exact hc hpe
      · refine lt_of_le_of_ne hp1 fun h1 => ?_
        rw [h1] at hn
        have hs : p.re ^ 2 + p.im ^ 2 = 1 := by linarith
        rw [hs] at hpe
        have hxy : p.re * p.im = 0 := by linarith
        have h2 : p.re ^ 2 = 1 / 2 := by linarith
        have h3 : p.im ^ 2 = 1 / 2 := by linarith
        have h4 : (p.re * p.im) ^ 2 = 1 / 4 := by
          rw [mul_pow, h2, h3]
          norm_num
        rw [hxy] at h4
        norm_num at h4
      · rw [fderiv_saddleLevel_apply]
        have hq0 : q.re ≠ 0 ∨ q.im ≠ 0 := by
          by_contra h
          rw [not_or, not_not, not_not] at h
          exact hq.1 (Complex.ext (by simpa using h.1) (by simpa using h.2))
        have := saddle_grad_pos hq0 hc'
        nlinarith
      · ext q
        constructor
        · rintro ⟨hq, hqU⟩
          exact ⟨hqU, hq.1, (hiff q).1 hq.2⟩
        · rintro ⟨hqU, hq, hq0⟩
          exact ⟨⟨hq, (hiff q).2 hq0⟩, hqU⟩
    · refine ⟨{q | q.re ^ 2 ≠ q.im ^ 2},
        fun z => 2 * z.re * z.im - c * (1 - (z.re ^ 2 + z.im ^ 2)),
        isOpen_ne_fun (by fun_prop) (by fun_prop), hd, contDiff_saddleLevel c,
        fun q hq => ⟨Complex.I * q, isTangentToDisc_I_mul q, ?_⟩, ?_⟩
      · rw [fderiv_saddleLevel_apply, Complex.I_mul_re, Complex.I_mul_im]
        have hq' : q.re ^ 2 - q.im ^ 2 ≠ 0 := sub_ne_zero.2 hq
        intro h0
        exact hq' (by linear_combination h0 / 2)
      · ext q
        constructor
        · rintro ⟨hq, hqU⟩
          exact ⟨hqU, hq.1, (hiff q).1 hq.2⟩
        · rintro ⟨hqU, hq, hq0⟩
          exact ⟨⟨hq, (hiff q).2 hq0⟩, hqU⟩
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_sphere_iff_norm, sub_zero, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, he⟩, hz⟩
      rw [hz] at he
      exact (re_mul_im_eq_zero_iff_of_norm_eq_one hz).1 (by linarith)
    · intro hz
      have h1 : ‖z‖ = 1 := by
        rcases hz with rfl | rfl | rfl | rfl <;> simp
      have h2 := (re_mul_im_eq_zero_iff_of_norm_eq_one h1).2 hz
      refine ⟨⟨mem_closedBall_zero_iff.2 h1.le, ?_⟩, h1⟩
      rw [h1]
      linarith

/-- Example.  **A saddle.**  The surface `2 x y = (t - 1 / 2) (1 - ‖z‖ ^ 2)` in the cylinder is a
cobordism between the two smoothings with the boundary points `1`, `-1`, `i` and `-i`: from the
two arcs in the quadrants where `x y < 0` to the two arcs in the quadrants where `x y > 0`.  Its
level at the height `1 / 2` is the pair of the two diameters, which cross. -/
theorem isCobordism_saddle :
    IsCobordism {1, -1, Complex.I, -Complex.I}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = -(1 / 2) * (1 - ‖z‖ ^ 2)}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = 1 / 2 * (1 - ‖z‖ ^ 2)}
      {q : ℂ × ℝ | q ∈ solidCylinder ∧
        2 * q.1.re * q.1.im = (q.2 - 1 / 2) * (1 - ‖q.1‖ ^ 2)} := by
  have hiff : ∀ q : ℂ × ℝ, 2 * q.1.re * q.1.im = (q.2 - 1 / 2) * (1 - ‖q.1‖ ^ 2) ↔
      2 * q.1.re * q.1.im - (q.2 - 1 / 2) * (1 - (q.1.re ^ 2 + q.1.im ^ 2)) = 0 := fun q => by
    rw [← re_mul_re_add_im_mul_im, sub_eq_zero, sq, sq]
  have hclosed : IsClosed {q : ℂ × ℝ | 2 * q.1.re * q.1.im = (q.2 - 1 / 2) * (1 - ‖q.1‖ ^ 2)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine ⟨isSmoothing_saddleLevel (by norm_num) (by norm_num),
    isSmoothing_saddleLevel (by norm_num) (by norm_num),
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).inter_right hclosed,
    fun q hq => hq.1, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp1 : ‖p.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.1.1
    have hp2 : 0 ≤ p.2 ∧ p.2 ≤ 1 := hp.1.2
    have hpe := (hiff p).1 hp.2
    have hn := re_mul_re_add_im_mul_im p.1
    by_cases hd : p.1.re ^ 2 = p.1.im ^ 2
    · have hlt : ‖p.1‖ < 1 := by
        refine lt_of_le_of_ne hp1 fun h1 => ?_
        rw [h1] at hn
        have hs : p.1.re ^ 2 + p.1.im ^ 2 = 1 := by linarith
        rw [hs] at hpe
        have hxy : p.1.re * p.1.im = 0 := by linarith
        have h2 : p.1.re ^ 2 = 1 / 2 := by linarith
        have h3 : p.1.im ^ 2 = 1 / 2 := by linarith
        have h4 : (p.1.re * p.1.im) ^ 2 = 1 / 4 := by
          rw [mul_pow, h2, h3]
          norm_num
        rw [hxy] at h4
        norm_num at h4
      by_cases ht : 0 < p.2 ∧ p.2 < 1
      · refine ⟨{q | ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < 1},
          fun q => 2 * q.1.re * q.1.im - (q.2 - 1 / 2) * (1 - (q.1.re ^ 2 + q.1.im ^ 2)),
          (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
            ((isOpen_lt continuous_const continuous_snd).inter
              (isOpen_lt continuous_snd continuous_const)), ⟨hlt, ht⟩, contDiff_saddle,
          fun q hq => ⟨(0, 1), ⟨fun h => absurd h hq.1.ne, fun h => h.elim
            (fun h => absurd h hq.2.1.ne') fun h => absurd h hq.2.2.ne⟩, ?_⟩, ?_⟩
        · rw [fderiv_saddle_apply]
          have hq1 : ‖q.1‖ ^ 2 < 1 := by
            have := norm_nonneg q.1
            nlinarith [hq.1]
          rw [← re_mul_re_add_im_mul_im] at hq1
          simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero, mul_one, zero_sub]
          intro h0
          nlinarith
        · ext q
          constructor
          · rintro ⟨hq, hqU⟩
            exact ⟨hqU, hq.1, (hiff q).1 hq.2⟩
          · rintro ⟨hqU, hq, hq0⟩
            exact ⟨⟨hq, (hiff q).2 hq0⟩, hqU⟩
      · have ht' : (p.2 - 1 / 2) ^ 2 = 1 / 4 := by
          rcases hp2.1.eq_or_lt with h0 | h0
          · rw [← h0]
            norm_num
          · have h1 : p.2 = 1 := le_antisymm hp2.2 (not_lt.1 fun h => ht ⟨h0, h⟩)
            rw [h1]
            norm_num
        refine ⟨{q | q.1 ≠ 0 ∧ ‖q.1‖ < 1 ∧ (q.2 - 1 / 2) ^ 2 < 1},
          fun q => 2 * q.1.re * q.1.im - (q.2 - 1 / 2) * (1 - (q.1.re ^ 2 + q.1.im ^ 2)),
          (isOpen_ne_fun continuous_fst continuous_const).inter
            ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
              (isOpen_lt ((continuous_snd.sub continuous_const).pow 2) continuous_const)),
          ⟨?_, hlt, by rw [ht']; norm_num⟩,
          contDiff_saddle, fun q hq =>
            ⟨(⟨2 * q.1.im + 2 * (q.2 - 1 / 2) * q.1.re, 2 * q.1.re + 2 * (q.2 - 1 / 2) * q.1.im⟩,
              0), ⟨fun h => absurd h hq.2.1.ne, fun _ => rfl⟩, ?_⟩, ?_⟩
        · intro h0
          rw [h0] at hpe
          simp at hpe
          have h2 : p.2 = 1 / 2 := by linarith
          rw [h2] at ht'
          norm_num at ht'
        · rw [fderiv_saddle_apply]
          have hq0 : q.1.re ≠ 0 ∨ q.1.im ≠ 0 := by
            by_contra h
            rw [not_or, not_not, not_not] at h
            exact hq.1 (Complex.ext (by simpa using h.1) (by simpa using h.2))
          have := saddle_grad_pos hq0 hq.2.2
          simp only [mul_zero, sub_zero]
          nlinarith
        · ext q
          constructor
          · rintro ⟨hq, hqU⟩
            exact ⟨hqU, hq.1, (hiff q).1 hq.2⟩
          · rintro ⟨hqU, hq, hq0⟩
            exact ⟨⟨hq, (hiff q).2 hq0⟩, hqU⟩
    · refine ⟨{q | q.1.re ^ 2 ≠ q.1.im ^ 2},
        fun q => 2 * q.1.re * q.1.im - (q.2 - 1 / 2) * (1 - (q.1.re ^ 2 + q.1.im ^ 2)),
        isOpen_ne_fun (by fun_prop) (by fun_prop), hd, contDiff_saddle,
        fun q hq => ⟨(Complex.I * q.1, 0), ⟨isTangentToDisc_I_mul q.1, fun _ => rfl⟩, ?_⟩, ?_⟩
      · rw [fderiv_saddle_apply]
        simp only [Complex.I_mul_re, Complex.I_mul_im, mul_zero, sub_zero]
        have hq' : q.1.re ^ 2 - q.1.im ^ 2 ≠ 0 := sub_ne_zero.2 hq
        intro h0
        exact hq' (by linear_combination h0 / 2)
      · ext q
        constructor
        · rintro ⟨hq, hqU⟩
          exact ⟨hqU, hq.1, (hiff q).1 hq.2⟩
        · rintro ⟨hqU, hq, hq0⟩
          exact ⟨⟨hq, (hiff q).2 hq0⟩, hqU⟩
  · intro z
    simp only [mem_ofPred_eq, solidCylinder, mem_prod, mem_Icc, le_refl, zero_le_one, and_self,
      and_true, zero_sub]
  · intro z
    simp only [mem_ofPred_eq, solidCylinder, mem_prod, mem_Icc, le_refl, zero_le_one, and_self,
      and_true]
    norm_num
  · intro z t hz
    simp only [mem_ofPred_eq, solidCylinder, mem_prod, mem_Icc, mem_closedBall_zero_iff, hz,
      le_refl, true_and, mem_insert_iff, mem_singleton_iff]
    rw [← re_mul_im_eq_zero_iff_of_norm_eq_one hz]
    constructor
    · rintro ⟨ht, he⟩
      exact ⟨by linarith, ht⟩
    · rintro ⟨he, ht⟩
      exact ⟨ht, by linarith⟩

/-! ### Isotopy -/

/-- Isotopic surfaces in the cylinder have the same points in the boundary of the cylinder. -/
theorem Isotopic.mem_iff {C C' : Set (ℂ × ℝ)} (h : Isotopic C C') (hC : C ⊆ solidCylinder)
    {p : ℂ × ℝ} (hp : p ∈ solidCylinder) (hb : ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1) :
    p ∈ C ↔ p ∈ C' := by
  obtain ⟨H, G, -, -, hs, -, rfl⟩ := h
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have fix : H 1 p = p := (hs 1 one).2.2.2 p hp hb
  constructor
  · exact fun hpC => ⟨p, hpC, fix⟩
  · rintro ⟨q, hq, hqp⟩
    have h1 := ((hs 1 one).2.2.1 q (hC hq)).1
    have h2 := ((hs 1 one).2.2.1 p hp).1
    rw [hqp] at h1
    rw [fix] at h2
    exact (h1.symm.trans h2) ▸ hq

/-- The curtains over the real and over the imaginary diameter of the disc are not isotopic:
they differ in the lower disc. -/
theorem not_isotopic_curtain_curtain :
    ¬ Isotopic {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0}
      {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.re = 0} := by
  intro h
  have hp : ((1 : ℂ), (0 : ℝ)) ∈ solidCylinder := (mem_solidCylinder_iff 1 0).2 (by simp)
  have := (h.mem_iff (fun q hq => hq.1) hp (Or.inl (by simp))).1 ⟨hp, by simp⟩
  exact one_ne_zero this.2

/-- An isotopy carries a connected surface in the cylinder to a connected surface. -/
theorem Isotopic.isPreconnected {C C' : Set (ℂ × ℝ)} (h : Isotopic C C')
    (hC : C ⊆ solidCylinder) (hc : IsPreconnected C) : IsPreconnected C' := by
  obtain ⟨H, G, hH, -, -, -, rfl⟩ := h
  have hcont : ContinuousOn (H 1) solidCylinder :=
    hH.continuousOn.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p))
      (continuous_const.prodMk continuous_id).continuousOn
      fun p hp => ⟨⟨zero_le_one, le_rfl⟩, hp⟩
  exact hc.image _ (hcont.mono hC)

/-- The curtain over the real diameter is not isotopic to the curtain together with a round
sphere beside it: the first is connected, the second is not. -/
theorem not_isotopic_curtain_union_roundSphere :
    ¬ Isotopic {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0}
      ({q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} ∪
        {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16}) := by
  intro h
  have hconv : Convex ℝ (solidCylinder ∩ imFst ⁻¹' {0}) :=
    ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc (0 : ℝ) 1)).inter
      ((convex_singleton (0 : ℝ)).linear_preimage (imFst : ℂ × ℝ →ₗ[ℝ] ℝ))
  have hpre := h.isPreconnected (fun q hq => hq.1) hconv.isPreconnected
  have hsub : {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} ∪
      {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16} ⊆
      {q : ℂ × ℝ | q.1.im < 1 / 8} ∪ {q : ℂ × ℝ | 1 / 8 < q.1.im} := by
    rintro q (hq | hq)
    · left
      have h1 : q.1.im = 0 := hq.2
      show q.1.im < 1 / 8
      rw [h1]
      norm_num
    · right
      have h2 := (lt_of_sqDist_le (le_of_eq hq)).2.2.2
      show 1 / 8 < q.1.im
      linarith
  have hne : (({q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} ∪
      {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16}) ∩
      {q : ℂ × ℝ | q.1.im < 1 / 8}).Nonempty := by
    refine ⟨(0, 0), Or.inl ⟨(mem_solidCylinder_iff 0 0).2 (by simp), by simp⟩, ?_⟩
    show ((0 : ℂ), (0 : ℝ)).1.im < 1 / 8
    norm_num
  have hne' : (({q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} ∪
      {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16}) ∩
      {q : ℂ × ℝ | 1 / 8 < q.1.im}).Nonempty := by
    refine ⟨(Complex.I / 2, 3 / 4), Or.inr ?_, ?_⟩
    · show ‖Complex.I / 2 - Complex.I / 2‖ ^ 2 + ((3 / 4 : ℝ) - 1 / 2) ^ 2 = 1 / 16
      rw [sub_self, norm_zero]
      norm_num
    · show 1 / 8 < (Complex.I / 2).im
      simp
      norm_num
  obtain ⟨q, -, hq1, hq2⟩ := hpre {q | q.1.im < 1 / 8} {q | 1 / 8 < q.1.im}
    (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const)
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)) hsub hne hne'
  exact lt_asymm (show q.1.im < 1 / 8 from hq1) (show 1 / 8 < q.1.im from hq2)

/-- Example.  **An isotopy.**  The twist of the cylinder about its axis by the angle
`(1 - ‖z‖ ^ 2) t (1 - t)` at the point `(z, t)`, which vanishes on the boundary, carries the
curtain over the real diameter to a twisted curtain: the two surfaces are isotopic. -/
theorem isotopic_curtain_twistedCurtain :
    Isotopic {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0}
      {q : ℂ × ℝ | q ∈ solidCylinder ∧
        (Complex.exp (-(((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2) : ℝ) : ℂ) * Complex.I) * q.1).im =
          0} := by
  have hmaps : ∀ s : ℝ, MapsTo (twist s) solidCylinder solidCylinder := fun s p hp =>
    ⟨mem_closedBall_zero_iff.2
      ((norm_twist_fst s p).le.trans (mem_closedBall_zero_iff.1 hp.1)), hp.2⟩
  have hinv : ∀ (s : ℝ) (p : ℂ × ℝ), twist s (twist (-s) p) = p := fun s p => by
    simpa using twist_neg_twist (-s) p
  refine ⟨twist, fun s => twist (-s), contDiff_twist.contDiffOn,
    (contDiff_twist.comp (contDiff_fst.neg.prodMk contDiff_snd)).contDiffOn,
    fun s _ => ⟨hmaps s, hmaps (-s), fun p _ => ⟨twist_neg_twist s p, hinv s p⟩,
      fun p _ hb => twist_eq_self s hb⟩, fun p _ => twist_zero p, ?_⟩
  ext p
  constructor
  · rintro ⟨q, ⟨hq, him⟩, rfl⟩
    refine ⟨hmaps 1 hq, ?_⟩
    have h1 := twist_neg_one (twist 1 q)
    rw [twist_neg_twist] at h1
    have h2 := congrArg (fun x : ℂ × ℝ => x.1.im) h1
    exact h2.symm.trans him
  · rintro ⟨hp, him⟩
    refine ⟨twist (-1) p, ⟨hmaps (-1) hp, ?_⟩, hinv 1 p⟩
    rw [twist_neg_one]
    exact him

/-- The twisted curtain is another surface than the curtain: isotopic surfaces need not be
equal. -/
theorem curtain_ne_twistedCurtain :
    {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} ≠
      {q : ℂ × ℝ | q ∈ solidCylinder ∧
        (Complex.exp (-(((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2) : ℝ) : ℂ) * Complex.I) * q.1).im =
          0} := by
  intro h
  have hmem : twist 1 ((1 / 2 : ℂ), (1 / 2 : ℝ)) ∈ {q : ℂ × ℝ | q ∈ solidCylinder ∧
      (Complex.exp (-(((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2) : ℝ) : ℂ) * Complex.I) * q.1).im =
        0} := by
    have h1 := twist_neg_one (twist 1 ((1 / 2 : ℂ), (1 / 2 : ℝ)))
    rw [twist_neg_twist] at h1
    have h2 := congrArg (fun x : ℂ × ℝ => x.1.im) h1
    refine ⟨⟨mem_closedBall_zero_iff.2 ?_, (by norm_num : (0 : ℝ) ≤ 1 / 2),
      (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩, h2.symm.trans (by simp)⟩
    rw [norm_twist_fst]
    norm_num
  rw [← h] at hmem
  exact twist_one_fst_im_ne_zero hmem.2

/-! ### The type of the cobordisms -/

/-- Two surfaces are the same cobordism exactly when they are isotopic. -/
theorem mk_eq_mk_iff {B T₀ T₁ : Set ℂ} {C C' : Set (ℂ × ℝ)} (h : IsCobordism B T₀ T₁ C)
    (h' : IsCobordism B T₀ T₁ C') : mk C h = mk C' h' ↔ Isotopic C C' :=
  Quotient.eq

/-- Every cobordism is the class of a surface. -/
theorem exists_mk_eq {B T₀ T₁ : Set ℂ} (x : CylinderCobordism B T₀ T₁) :
    ∃ (C : Set (ℂ × ℝ)) (h : IsCobordism B T₀ T₁ C), mk C h = x :=
  Quotient.inductionOn x fun C => ⟨C.1, C.2, rfl⟩

/-- There are at least two cobordisms from the real diameter of the disc to itself: the curtain,
and the curtain together with a round sphere. -/
theorem nontrivial_cylinderCobordism_diameter :
    Nontrivial (CylinderCobordism {1, -1} {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0}) :=
  ⟨⟨mk _ isCobordism_curtain, mk _ isCobordism_curtain_union_roundSphere, fun h =>
    not_isotopic_curtain_union_roundSphere ((mk_eq_mk_iff _ _).1 h)⟩⟩

/-- There is no cobordism unless both ends are smoothings with the given boundary. -/
theorem isEmpty_cylinderCobordism {B T₀ T₁ : Set ℂ} (h : ¬ (IsSmoothing B T₀ ∧ IsSmoothing B T₁)) :
    IsEmpty (CylinderCobordism B T₀ T₁) :=
  ⟨fun x => by
    obtain ⟨C, hC, -⟩ := exists_mk_eq x
    exact h ⟨hC.1, hC.2.1⟩⟩

/-- The real diameter is not a smoothing without boundary points, so no cobordism begins at it
when the set of boundary points is empty. -/
theorem isEmpty_cylinderCobordism_diameter (T₁ : Set ℂ) :
    IsEmpty (CylinderCobordism ∅ {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} T₁) := by
  refine isEmpty_cylinderCobordism fun h => ?_
  have h1 : (1 : ℂ) ∈ {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} ∩ sphere (0 : ℂ) 1 :=
    ⟨⟨by simp, by simp⟩, by simp⟩
  rw [h.1.2.2.2.2] at h1
  exact h1

/-! ### Things that are not smoothings or cobordisms -/

/-- A solid ball inside the cylinder is not a cobordism: it is not a surface. -/
theorem not_isCobordism_ball :
    ¬ IsCobordism ∅ ∅ ∅
      {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 16} := by
  intro h
  have hp : sqDist (Complex.I / 2, 1 / 2) ≤ 1 / 16 := by
    simp [sqDist]
  obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := h.2.2.2.2.1 _ hp
  obtain ⟨v, -, hv⟩ := hv _ hpU
  refine hv (fderiv_apply_eq_zero_of_eventually
    (γ := fun s : ℝ => ((Complex.I / 2, 1 / 2) : ℂ × ℝ) + s • v) (hg.differentiable (by simp) _)
    (hasDerivAt_add_smul _ v) (by rw [zero_smul, add_zero]) ?_)
  have hopen : IsOpen (U ∩ {q : ℂ × ℝ | sqDist q < 1 / 16}) :=
    hU.inter (isOpen_lt contDiff_sqDist.continuous continuous_const)
  have hmem : ((Complex.I / 2, 1 / 2) : ℂ × ℝ) + (0 : ℝ) • v ∈
      U ∩ {q : ℂ × ℝ | sqDist q < 1 / 16} := by
    rw [zero_smul, add_zero]
    exact ⟨hpU, by simp [sqDist]⟩
  have hcont : Continuous fun s : ℝ => ((Complex.I / 2, 1 / 2) : ℂ × ℝ) + s • v := by fun_prop
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with s hs
  have hs' : sqDist (((Complex.I / 2, 1 / 2) : ℂ × ℝ) + s • v) < 1 / 16 := hs.2
  have : ((Complex.I / 2, 1 / 2) : ℂ × ℝ) + s • v ∈
      {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} :=
    heq ▸ (⟨hs'.le, hs.1⟩ : _ ∈ {q : ℂ × ℝ | sqDist q ≤ 1 / 16} ∩ U)
  exact this.2.2

/-- A horizontal disc is not a cobordism between empty smoothings: its boundary is a horizontal
circle in the side wall of the cylinder. -/
theorem not_isCobordism_horizontalDisc :
    ¬ IsCobordism ∅ ∅ ∅ {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.2 = 1 / 2} := by
  intro h
  have := (h.2.2.2.2.2.2.2 1 (1 / 2) (by simp)).1
    ⟨(mem_solidCylinder_iff _ _).2 (by norm_num), rfl⟩
  exact this.1

/-- An open horizontal disc is not a cobordism: it is not compact. -/
theorem not_isCobordism_openDisc :
    ¬ IsCobordism ∅ ∅ ∅ {q : ℂ × ℝ | ‖q.1‖ < 1 ∧ q.2 = 1 / 2} := by
  intro h
  have hne : ({q : ℂ × ℝ | ‖q.1‖ < 1 ∧ q.2 = 1 / 2}).Nonempty := ⟨(0, 1 / 2), by simp⟩
  obtain ⟨q, hq, hmax⟩ := h.2.2.1.exists_isMaxOn hne
    (continuous_norm.comp continuous_fst).continuousOn
  have hq1 : ‖q.1‖ < 1 := hq.1
  have hnorm : ‖(((1 + ‖q.1‖) / 2 : ℝ) : ℂ)‖ = (1 + ‖q.1‖) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hmem : ((((1 + ‖q.1‖) / 2 : ℝ) : ℂ), (1 / 2 : ℝ)) ∈
      {q : ℂ × ℝ | ‖q.1‖ < 1 ∧ q.2 = 1 / 2} :=
    ⟨by rw [hnorm]; linarith, rfl⟩
  have hle : ‖(((1 + ‖q.1‖) / 2 : ℝ) : ℂ)‖ ≤ ‖q.1‖ := hmax hmem
  rw [hnorm] at hle
  linarith

/-- The cup is not a cobordism from the round loop to the empty smoothing: the first of the two
smoothings is the one in the lower disc. -/
theorem not_isCobordism_cup :
    ¬ IsCobordism ∅ (sphere (0 : ℂ) (1 / 2)) ∅
      {q : ℂ × ℝ | q ∈ solidCylinder ∧ ‖q.1‖ ^ 2 + (q.2 - 1) ^ 2 = 1 / 4} := by
  intro h
  have h1 : ((1 / 2 : ℂ), (0 : ℝ)) ∈
      {q : ℂ × ℝ | q ∈ solidCylinder ∧ ‖q.1‖ ^ 2 + (q.2 - 1) ^ 2 = 1 / 4} :=
    (h.2.2.2.2.2.1 (1 / 2)).2 (by rw [mem_sphere_iff_norm, sub_zero]; norm_num)
  have h2 : ‖(1 / 2 : ℂ)‖ ^ 2 + ((0 : ℝ) - 1) ^ 2 = 1 / 4 := h1.2
  norm_num at h2

/-- A circle that touches the boundary circle of the disc from the inside is not a smoothing: it
is not transverse to the boundary circle at the point `1` where they touch. -/
theorem not_isSmoothing_sphere : ¬ IsSmoothing {1} (sphere (1 / 2 : ℂ) (1 / 2)) := by
  intro h
  have hp : (1 : ℂ) ∈ sphere (1 / 2 : ℂ) (1 / 2) := by
    rw [mem_sphere_iff_norm]
    norm_num
  obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := h.2.2.2.1 1 hp
  obtain ⟨v, hvt, hv⟩ := hv 1 hpU
  have hre : v.re = 0 := (isTangentToDisc_one_iff v).1 hvt
  have hvI : v = (2 * v.im) • (Complex.I / 2) := by
    apply Complex.ext
    · simp [hre]
    · simp
      ring
  have h0 : (1 / 2 : ℂ) + 1 / 2 * Complex.exp ((0 : ℝ) * Complex.I) = 1 := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    norm_num
  have hzero : fderiv ℝ g 1 (Complex.I / 2) = 0 := by
    refine fderiv_apply_eq_zero_of_eventually (hg.differentiable (by simp) _)
      hasDerivAt_half_add_half_exp h0 ?_
    have hmem : (1 / 2 : ℂ) + 1 / 2 * Complex.exp ((0 : ℝ) * Complex.I) ∈ U := by
      rw [h0]
      exact hpU
    filter_upwards [hasDerivAt_half_add_half_exp.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hmem)] with θ hθ
    have : (1 / 2 : ℂ) + 1 / 2 * Complex.exp (θ * Complex.I) ∈
        {q | q ∈ U ∧ q ∈ closedBall (0 : ℂ) 1 ∧ g q = 0} :=
      heq ▸ (⟨half_add_half_exp_mem_sphere θ, hθ⟩ : _ ∈ sphere (1 / 2 : ℂ) (1 / 2) ∩ U)
    exact this.2.2
  rw [hvI, map_smul, hzero, smul_zero] at hv
  exact hv rfl

/-- The upper disc of the cylinder is not a surface transverse to the boundary of the cylinder:
it lies in the boundary. -/
theorem not_isNeatSurface_topDisc :
    ¬ IsNeatSurface {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.2 = 1} := by
  intro h
  have hp : ((0 : ℂ), (1 : ℝ)) ∈ {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.2 = 1} :=
    ⟨(mem_solidCylinder_iff _ _).2 (by simp), rfl⟩
  obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := h _ hp
  obtain ⟨v, hvt, hv⟩ := hv _ hpU
  have hv2 : v.2 = 0 := (isTangentToCylinder_top_iff v).1 hvt
  refine hv (fderiv_apply_eq_zero_of_eventually
    (γ := fun s : ℝ => ((0 : ℂ), (1 : ℝ)) + s • v) (hg.differentiable (by simp) _)
    (hasDerivAt_add_smul _ v) (by rw [zero_smul, add_zero]) ?_)
  have hopen : IsOpen (U ∩ {q : ℂ × ℝ | ‖q.1‖ < 1}) :=
    hU.inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
  have hmem : ((0 : ℂ), (1 : ℝ)) + (0 : ℝ) • v ∈ U ∩ {q : ℂ × ℝ | ‖q.1‖ < 1} := by
    rw [zero_smul, add_zero]
    exact ⟨hpU, by simp⟩
  have hcont : Continuous fun s : ℝ => ((0 : ℂ), (1 : ℝ)) + s • v := by fun_prop
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with s hs
  have hs2 : (((0 : ℂ), (1 : ℝ)) + s • v).2 = 1 := by simp [hv2]
  have h01 : 0 ≤ (((0 : ℂ), (1 : ℝ)) + s • v).2 ∧ (((0 : ℂ), (1 : ℝ)) + s • v).2 ≤ 1 := by
    rw [hs2]
    exact ⟨zero_le_one, le_rfl⟩
  have hcyl : ((0 : ℂ), (1 : ℝ)) + s • v ∈ solidCylinder :=
    (mem_solidCylinder_iff _ _).2 ⟨le_of_lt hs.2, h01⟩
  have : ((0 : ℂ), (1 : ℝ)) + s • v ∈ {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} :=
    heq ▸ (⟨⟨hcyl, hs2⟩, hs.1⟩ : _ ∈ {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.2 = 1} ∩ U)
  exact this.2.2

end CylinderCobordism

end BarNatan
