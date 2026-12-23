/-
Curves and surfaces placed into the holes of a picture.
-/
import Canon.BarNatan.Bracket.ArcDrawing

/-!
# Placing curves and surfaces into the holes of a picture

If smoothings and cobordisms are placed into the holes of a picture of a planar arc diagram, the
result is a smoothing or a cobordism. Stacks are placed on top of each other, and vertical curtains
give vertical curtains.

## Main results

* `RefinedNotions.ArcPicture.isSmoothing_curve`: smoothings in the holes give a smoothing.
* `RefinedNotions.ArcPicture.isCobordism_surface`, `RefinedNotions.ArcPicture.isVertical_surface`:
  cobordisms in the holes give a cobordism.
* `RefinedNotions.ArcPicture.surface_curtain`, `RefinedNotions.ArcPicture.surface_stack`: curtains and
  stacks.
-/

open Set Metric BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying
open scoped ContDiff

noncomputable section

namespace RefinedNotions

/-! ### Marked points -/

/-- Marked points lie on the unit circle. -/
theorem norm_markedPoint {k : ℕ} (j : Fin k) : ‖markedPoint k j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The angle of a marked point. -/
theorem arg_markedPoint {k : ℕ} (j : Fin k) :
    (markedPoint k j).arg = ((2 * j + 1) / k - 1) * Real.pi := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 j.pos
  have hj : (2 * j + 1 : ℝ) < 2 * k := by
    have : (j : ℕ) + 1 ≤ k := j.2
    have : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast this
    linarith
  have h1 : ((2 * j + 1) / k : ℝ) < 2 := (div_lt_iff₀ hk).2 hj
  have h0 : (0 : ℝ) < (2 * j + 1) / k := by positivity
  rw [markedPoint, Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> nlinarith [Real.pi_pos]

/-- Marked points are numbered counterclockwise. -/
theorem strictMono_arg_markedPoint (k : ℕ) : StrictMono fun j : Fin k => (markedPoint k j).arg := by
  intro i j h
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 i.pos
  have : ((i : ℕ) : ℝ) < j := Nat.cast_lt.2 h
  simp only [arg_markedPoint]
  gcongr

/-- The rays to the marked points, in terms of the circle. -/
theorem mem_spokes_iff {k : ℕ} {w : ℂ} (hw : 2 ≤ ‖w‖) :
    w ∈ spokes k ↔ shrink w ∈ range (markedPoint k) := by
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    linarith
  rw [shrink_of_ge hw]
  constructor
  · rintro ⟨j, r, hr, rfl⟩
    refine ⟨j, ?_⟩
    have : ‖(r : ℂ) * markedPoint k j‖ = r := by
      rw [norm_mul, norm_markedPoint, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [this, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀, one_mul]
    rw [Complex.ofReal_ne_zero]
    linarith
  · rintro ⟨j, hj⟩
    refine ⟨j, ‖w‖, hw, ?_⟩
    rw [hj, Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ hw0]

/-- The rays begin at the radius `2`. -/
theorem two_le_norm_of_mem_spokes {k : ℕ} {w : ℂ} (hw : w ∈ spokes k) : 2 ≤ ‖w‖ := by
  obtain ⟨j, r, hr, rfl⟩ := hw
  rwa [norm_mul, norm_markedPoint, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)

/-! ### The holes -/

/-- The coordinate about a hole. -/
def coord (i : Fin d) (z : ℂ) : ℂ :=
  (z - P.center i) / P.axis i

@[simp]
theorem hole_coord (i : Fin d) (z : ℂ) : P.hole i (P.coord i z) = z := by
  rw [hole, coord, mul_div_cancel₀ _ (P.axis_ne_zero i), add_sub_cancel]

@[simp]
theorem coord_hole (i : Fin d) (w : ℂ) : P.coord i (P.hole i w) = w := by
  rw [hole, coord, add_sub_cancel_left, mul_div_cancel_left₀ _ (P.axis_ne_zero i)]

theorem hole_injective (i : Fin d) : Function.Injective (P.hole i) :=
  Function.LeftInverse.injective (P.coord_hole i)

theorem contDiff_coord (i : Fin d) : ContDiff ℝ ∞ (P.coord i) := by
  unfold coord
  simp only [div_eq_mul_inv]
  fun_prop

theorem contDiff_hole (i : Fin d) : ContDiff ℝ ∞ (P.hole i) := by
  unfold hole
  fun_prop

/-- Round discs about a hole. -/
theorem hole_mem_closedBall (i : Fin d) {w : ℂ} {r : ℝ} :
    P.hole i w ∈ closedBall (P.center i) (r * ‖P.axis i‖) ↔ ‖w‖ ≤ r := by
  rw [mem_closedBall, dist_eq_norm, hole, add_sub_cancel_left, norm_mul, mul_comm,
    mul_le_mul_iff_left₀ (norm_pos_iff.2 (P.axis_ne_zero i))]

/-- The holes lie in the open disc. -/
theorem norm_hole_lt_one (i : Fin d) {w : ℂ} (hw : ‖w‖ ≤ 3) : ‖P.hole i w‖ < 1 :=
  mem_ball_zero_iff.1 (P.closedBall_subset i ((P.hole_mem_closedBall i).2 hw))

/-- Different holes are disjoint. -/
theorem eq_of_hole_eq {i j : Fin d} {w v : ℂ} (hw : ‖w‖ ≤ 3) (hv : ‖v‖ ≤ 3)
    (h : P.hole i w = P.hole j v) : i = j := by
  by_contra hij
  exact disjoint_left.1 (P.disjoint hij) ((P.hole_mem_closedBall i).2 hw)
    (h ▸ (P.hole_mem_closedBall j).2 hv)

/-- A neighbourhood of a hole meets the strands in rays. -/
theorem hole_mem_strands_iff (i : Fin d) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    P.hole i w ∈ P.strands ↔ w ∈ spokes (ks i) :=
  P.mem_strands_iff i w hw

/-! ### Curves -/

section Curve

variable {T : Fin d → Set ℂ}

/-- **In a neighbourhood of a hole** the placed curve is the given curve, continued by rays. -/
theorem hole_mem_curve_iff (hT : ∀ i z, ‖z‖ = 1 → (z ∈ T i ↔ z ∈ range (markedPoint (ks i))))
    (i : Fin d) {w : ℂ} (hw : ‖w‖ ≤ 3) : P.hole i w ∈ P.curve T ↔ shrink w ∈ T i := by
  have h1 : 2 ≤ ‖w‖ → ‖shrink w‖ = 1 := fun h => by
    rw [norm_shrink, radialStep_of_ge h]
    ring
  constructor
  · rintro (h | h)
    · have h' := (P.hole_mem_strands_iff i hw).1 h
      have h2 := two_le_norm_of_mem_spokes h'
      exact (hT i _ (h1 h2)).2 ((mem_spokes_iff h2).1 h')
    · obtain ⟨j, v, ⟨hv, hv'⟩, h⟩ := mem_iUnion.1 h
      rw [mem_closedBall_zero_iff] at hv
      obtain rfl := P.eq_of_hole_eq hw (by linarith) h.symm
      rwa [P.hole_injective i h] at hv'
  · intro h
    rcases le_or_gt 2 ‖w‖ with h2 | h2
    · exact Or.inl ((P.hole_mem_strands_iff i hw).2
        ((mem_spokes_iff h2).2 ((hT i _ (h1 h2)).1 h)))
    · exact Or.inr (mem_iUnion.2 ⟨i, w, ⟨mem_closedBall_zero_iff.2 h2.le, h⟩, rfl⟩)

/-- Outside the holes the placed curve consists of the strands. -/
theorem mem_curve_iff_of_notMem {z : ℂ} (hz : ∀ i, 2 < ‖P.coord i z‖) :
    z ∈ P.curve T ↔ z ∈ P.strands := by
  refine ⟨fun h => h.resolve_right fun h => ?_, Or.inl⟩
  obtain ⟨i, w, ⟨hw, -⟩, rfl⟩ := mem_iUnion.1 h
  have := hz i
  rw [coord_hole] at this
  exact this.not_ge (mem_closedBall_zero_iff.1 hw)

/-- The discs about the holes, in terms of the coordinates. -/
theorem mem_iUnion_closedBall_iff {z : ℂ} :
    z ∈ ⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖) ↔ ∃ i, ‖P.coord i z‖ ≤ 2 := by
  rw [mem_iUnion]
  refine exists_congr fun i => ?_
  rw [← P.hole_mem_closedBall i, hole_coord]

/-- The strands lie in the disc. -/
theorem strands_subset : P.strands ⊆ closedBall 0 1 := fun z hz => by
  by_cases h : ∃ i, ‖P.coord i z‖ ≤ 2
  · obtain ⟨i, hi⟩ := h
    have := P.norm_hole_lt_one i (w := P.coord i z) (by linarith)
    rw [hole_coord] at this
    exact mem_closedBall_zero_iff.2 this.le
  · obtain ⟨U, g, -, hzU, -, -, h'⟩ :=
      P.isNeatCurve z ⟨hz, fun h' => h (P.mem_iUnion_closedBall_iff.1 h')⟩
    exact (h'.subset ⟨⟨hz, fun h' => h (P.mem_iUnion_closedBall_iff.1 h')⟩, hzU⟩).2.1

/-- The strands form a compact set. -/
theorem isCompact_strands : IsCompact P.strands :=
  (isCompact_closedBall 0 1).of_isClosed_subset P.isClosed_strands P.strands_subset

/-- The placed curve lies in the disc. -/
theorem curve_subset : P.curve T ⊆ closedBall 0 1 := by
  refine union_subset P.strands_subset (iUnion_subset fun i => ?_)
  rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
  rw [mem_closedBall_zero_iff] at hw ⊢
  exact (P.norm_hole_lt_one i (by linarith)).le

/-- The placed curve meets the circle in the marked points. -/
theorem curve_inter_sphere : P.curve T ∩ sphere 0 1 = range p := by
  rw [← P.strands_inter_sphere, curve, union_inter_distrib_right, union_eq_left]
  rintro z ⟨h, hz⟩
  obtain ⟨i, w, ⟨hw, -⟩, rfl⟩ := mem_iUnion.1 h
  rw [mem_closedBall_zero_iff] at hw
  exact absurd (mem_sphere_zero_iff_norm.1 hz) (P.norm_hole_lt_one i (by linarith)).ne

/-- The placed curve is compact. -/
theorem isCompact_curve (hT : ∀ i, IsClosed (T i)) : IsCompact (P.curve T) := by
  refine P.isCompact_strands.union (isCompact_iUnion fun i => IsCompact.image ?_
    (P.contDiff_hole i).continuous)
  exact (isCompact_closedBall 0 2).inter_right ((hT i).preimage contDiff_shrink.continuous)

/-- The placed curve is smooth. -/
theorem isNeatCurve_curve (hT : ∀ i, IsNeatCurve (T i))
    (hT' : ∀ i z, ‖z‖ = 1 → (z ∈ T i ↔ z ∈ range (markedPoint (ks i)))) :
    IsNeatCurve (P.curve T) := by
  intro z hz
  by_cases h : ∃ i, ‖P.coord i z‖ ≤ 2
  · obtain ⟨i, hi⟩ := h
    have hi3 : ‖P.coord i z‖ < 3 := by linarith
    have hzT : shrink (P.coord i z) ∈ T i := by
      rw [← P.hole_mem_curve_iff hT' i hi3.le, hole_coord]
      exact hz
    obtain ⟨U, g, hU, hzU, hg, hgv, hTU⟩ := hT i _ hzT
    have hc := P.contDiff_coord i
    refine ⟨{q | ‖P.coord i q‖ < 3 ∧ shrink (P.coord i q) ∈ U}, g ∘ shrink ∘ P.coord i,
      (isOpen_lt hc.continuous.norm continuous_const).inter
        (hU.preimage (contDiff_shrink.continuous.comp hc.continuous)), ⟨hi3, hzU⟩,
      hg.comp (contDiff_shrink.comp hc), fun q hq => ?_, ?_⟩
    · obtain ⟨v, hv, hv0⟩ := hgv _ hq.2
      obtain ⟨w, hw⟩ := exists_fderiv_shrink_eq hv
      have hq1 := P.norm_hole_lt_one i hq.1.le
      rw [hole_coord] at hq1
      refine ⟨P.axis i * w, fun h => absurd h hq1.ne, ?_⟩
      have hd : HasFDerivAt (P.coord i)
          ((P.axis i)⁻¹ • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) q := by
        have := ((hasFDerivAt_id (𝕜 := ℝ) q).sub_const (P.center i)).const_smul (P.axis i)⁻¹
        refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
        simp only [coord, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul, id]
      have hd' := ((hg.differentiable (by simp) (shrink (P.coord i q))).hasFDerivAt.comp q
        (((contDiff_shrink.differentiable (by simp)) (P.coord i q)).hasFDerivAt.comp q hd))
      rw [hd'.fderiv]
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rwa [inv_mul_cancel_left₀ (P.axis_ne_zero i), hw]
    · ext q
      have hq : ‖P.coord i q‖ < 3 → (q ∈ P.curve T ↔ shrink (P.coord i q) ∈ T i) := fun h => by
        rw [← P.hole_mem_curve_iff hT' i h.le, hole_coord]
      have hTU' := Set.ext_iff.1 hTU (shrink (P.coord i q))
      constructor
      · rintro ⟨hqT, hq3, hqU⟩
        exact ⟨⟨hq3, hqU⟩, P.curve_subset hqT, (hTU'.1 ⟨(hq hq3).1 hqT, hqU⟩).2.2⟩
      · rintro ⟨⟨hq3, hqU⟩, -, hq0⟩
        exact ⟨(hq hq3).2 (hTU'.2 ⟨hqU, mem_closedBall_zero_iff.2 (norm_shrink_le _), hq0⟩).1,
          hq3, hqU⟩
  · push Not at h
    have hz' : z ∈ P.strands \ ⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖) :=
      ⟨(P.mem_curve_iff_of_notMem h).1 hz, fun h' => by
        obtain ⟨i, hi⟩ := P.mem_iUnion_closedBall_iff.1 h'
        exact (h i).not_ge hi⟩
    obtain ⟨U, g, hU, hzU, hg, hgv, hTU⟩ := P.isNeatCurve z hz'
    refine ⟨U \ ⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖), g,
      hU.sdiff (isClosed_iUnion_of_finite fun i => isClosed_closedBall), ⟨hzU, hz'.2⟩, hg,
      fun q hq => hgv q hq.1, ?_⟩
    ext q
    have hTU' := Set.ext_iff.1 hTU q
    have hq : q ∉ ⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖) →
        (q ∈ P.curve T ↔ q ∈ P.strands) := fun h => by
      refine P.mem_curve_iff_of_notMem fun i => ?_
      by_contra hi
      exact h (P.mem_iUnion_closedBall_iff.2 ⟨i, not_lt.1 hi⟩)
    constructor
    · rintro ⟨hqT, hqU, hq'⟩
      exact ⟨⟨hqU, hq'⟩, (hTU'.1 ⟨⟨(hq hq').1 hqT, hq'⟩, hqU⟩).2⟩
    · rintro ⟨⟨hqU, hq'⟩, h⟩
      exact ⟨(hq hq').2 (hTU'.2 ⟨hqU, h⟩).1.1, hqU, hq'⟩

/-- **Smoothings in the holes** of a picture give a smoothing. -/
theorem isSmoothing_curve (hT : ∀ i, IsSmoothing (range (markedPoint (ks i))) (T i)) :
    IsSmoothing (range p) (P.curve T) :=
  ⟨finite_range p, P.isCompact_curve fun i => (hT i).2.1.isClosed, P.curve_subset,
    P.isNeatCurve_curve (fun i => (hT i).2.2.2.1) fun i z hz => by
      rw [← (hT i).2.2.2.2]
      exact ⟨fun h => ⟨h, mem_sphere_zero_iff_norm.2 hz⟩, fun h => h.1⟩, P.curve_inter_sphere⟩

end Curve

/-! ### Surfaces -/

section Surface

variable {C D : Fin d → Set (ℂ × ℝ)}

/-- The levels of a placed surface are placed curves. -/
theorem mem_surface_iff (hC : ∀ i, C i ⊆ solidCylinder) {z : ℂ} {t : ℝ} :
    (z, t) ∈ P.surface C ↔ t ∈ Icc (0 : ℝ) 1 ∧ z ∈ P.curve fun i => {w | (w, t) ∈ C i} := by
  constructor
  · rintro (h | h)
    · exact ⟨h.2, Or.inl h.1⟩
    · obtain ⟨i, ⟨w, s⟩, ⟨hw, hw'⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ : P.hole i w = z ∧ s = t := Prod.ext_iff.1 h
      exact ⟨(hC i hw').2, Or.inr (mem_iUnion.2 ⟨i, w, ⟨hw.1, hw'⟩, rfl⟩)⟩
  · rintro ⟨ht, h | h⟩
    · exact Or.inl ⟨h, ht⟩
    · obtain ⟨i, w, ⟨hw, hw'⟩, rfl⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, (w, t), ⟨⟨hw, mem_univ t⟩, hw'⟩, rfl⟩)

/-- **In a neighbourhood of a hole** the placed surface is the given surface, continued by vertical
half planes. -/
theorem hole_mem_surface_iff (hC : ∀ i, C i ⊆ solidCylinder)
    (hC' : ∀ i z t, ‖z‖ = 1 →
      ((z, t) ∈ C i ↔ z ∈ range (markedPoint (ks i)) ∧ t ∈ Icc (0 : ℝ) 1))
    (i : Fin d) {w : ℂ} (hw : ‖w‖ ≤ 3) {t : ℝ} :
    (P.hole i w, t) ∈ P.surface C ↔ (shrink w, t) ∈ C i := by
  rw [P.mem_surface_iff hC]
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [P.hole_mem_curve_iff (fun j z hz => ?_) i hw]
    · exact and_iff_right ht
    · simp only [mem_ofPred_eq, hC' j z t hz, ht, and_true]
  · exact iff_of_false (fun h => ht h.1) fun h => ht (hC i h).2

/-- Vertical curtains in the holes give a vertical curtain. -/
theorem surface_curtain (T : Fin d → Set ℂ) :
    P.surface (fun i => curtain (T i)) = curtain (P.curve T) := by
  ext ⟨z, t⟩
  constructor
  · rintro (h | h)
    · exact ⟨Or.inl h.1, h.2⟩
    · obtain ⟨i, ⟨w, s⟩, ⟨hw, hw'⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ : P.hole i w = z ∧ s = t := Prod.ext_iff.1 h
      exact ⟨Or.inr (mem_iUnion.2 ⟨i, w, ⟨hw.1, hw'.1⟩, rfl⟩), hw'.2⟩
  · rintro ⟨h | h, ht⟩
    · exact Or.inl ⟨h, ht⟩
    · obtain ⟨i, w, ⟨hw, hw'⟩, rfl⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, (w, t), ⟨⟨hw, mem_univ t⟩, hw', ht⟩, rfl⟩)

/-- Stacks in the holes give a stack. -/
theorem surface_stack :
    P.surface (fun i => stack (C i) (D i)) = stack (P.surface C) (P.surface D) := by
  ext ⟨z, t⟩
  simp only [mem_stack]
  constructor
  · rintro (⟨hz, ht⟩ | h)
    · rcases le_total t (1 / 2) with h | h
      · exact Or.inl (Or.inl ⟨hz, by linarith [ht.1], by linarith⟩)
      · exact Or.inr (Or.inl ⟨hz, by linarith, by linarith [ht.2]⟩)
    · obtain ⟨i, ⟨w, s⟩, ⟨hw, hw'⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ : P.hole i w = z ∧ s = t := Prod.ext_iff.1 h
      rcases hw' with hw' | hw'
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, (w, 2 * s), ⟨⟨hw.1, mem_univ _⟩, hw'⟩, rfl⟩))
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, (w, 2 * s - 1), ⟨⟨hw.1, mem_univ _⟩, hw'⟩, rfl⟩))
  · rintro ((⟨hz, ht⟩ | h) | (⟨hz, ht⟩ | h))
    · exact Or.inl ⟨hz, by linarith [ht.1], by linarith [ht.2]⟩
    · obtain ⟨i, ⟨w, s⟩, ⟨hw, hw'⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ : P.hole i w = z ∧ s = 2 * t := Prod.ext_iff.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, (w, t), ⟨⟨hw.1, mem_univ _⟩, Or.inl hw'⟩, rfl⟩)
    · exact Or.inl ⟨hz, by linarith [ht.1], by linarith [ht.2]⟩
    · obtain ⟨i, ⟨w, s⟩, ⟨hw, hw'⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ : P.hole i w = z ∧ s = 2 * t - 1 := Prod.ext_iff.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, (w, t), ⟨⟨hw.1, mem_univ _⟩, Or.inr hw'⟩, rfl⟩)

/-- Surfaces that are vertical near the two discs give such a surface. -/
theorem isVertical_surface (hC : ∀ i, C i ⊆ solidCylinder) (hv : ∀ i, IsVertical (C i)) :
    IsVertical (P.surface C) := by
  choose ε hε h using hv
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, δ ≤ ε i := by
    obtain ⟨δ, h⟩ := (Filter.eventually_all.2 fun i : Option (Fin d) =>
      Ioo_mem_nhdsGT (show (0 : ℝ) < i.elim 1 ε by cases i <;> simp [hε])).exists
    exact ⟨δ, (h none).1, (h none).2.le, fun i => (h (some i)).2.le⟩
  refine ⟨δ, hδ, fun z t => ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩⟩
  · have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
    have h' : (fun i => {w | (w, t) ∈ C i}) = fun i => {w | (w, (0 : ℝ)) ∈ C i} :=
      funext fun i => Set.ext fun w => (h i w t).1 h0 (h1.trans_le (hδ'.2 i))
    rw [P.mem_surface_iff hC, P.mem_surface_iff hC, h']
    simp [ht.1, ht.2]
  · have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h1⟩
    have h' : (fun i => {w | (w, t) ∈ C i}) = fun i => {w | (w, (1 : ℝ)) ∈ C i} :=
      funext fun i => Set.ext fun w => (h i w t).2 (by linarith [hδ'.2 i]) h1
    rw [P.mem_surface_iff hC, P.mem_surface_iff hC, h']
    simp [ht.1, ht.2]

/-- The placed surface lies in the cylinder. -/
theorem surface_subset (hC : ∀ i, C i ⊆ solidCylinder) : P.surface C ⊆ solidCylinder := by
  rintro ⟨z, t⟩ h
  obtain ⟨ht, hz⟩ := (P.mem_surface_iff hC).1 h
  exact ⟨P.curve_subset hz, ht⟩

/-- The placed surface is compact. -/
theorem isCompact_surface (hC : ∀ i, C i ⊆ solidCylinder) (hc : ∀ i, IsClosed (C i)) :
    IsCompact (P.surface C) := by
  refine (P.isCompact_strands.prod isCompact_Icc).union (isCompact_iUnion fun i =>
    IsCompact.image ?_ ((P.contDiff_hole i).continuous.prodMap continuous_id))
  have h := (isCompact_closedBall (0 : ℂ) 2).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  refine h.of_isClosed_subset ((isClosed_closedBall.prod isClosed_univ).inter
    ((hc i).preimage (contDiff_shrink.continuous.prodMap continuous_id))) ?_
  rintro ⟨w, t⟩ ⟨hw, h⟩
  exact ⟨hw.1, (hC i h).2⟩

/-- The placed surface is smooth. -/
theorem isNeatSurface_surface (hC : ∀ i, C i ⊆ solidCylinder) (hn : ∀ i, IsNeatSurface (C i))
    (hC' : ∀ i z t, ‖z‖ = 1 →
      ((z, t) ∈ C i ↔ z ∈ range (markedPoint (ks i)) ∧ t ∈ Icc (0 : ℝ) 1)) :
    IsNeatSurface (P.surface C) := by
  rintro ⟨z, t⟩ hz
  by_cases h : ∃ i, ‖P.coord i z‖ ≤ 2
  · obtain ⟨i, hi⟩ := h
    have hi3 : ‖P.coord i z‖ < 3 := by linarith
    have hzC : (shrink (P.coord i z), t) ∈ C i := by
      rw [← P.hole_mem_surface_iff hC hC' i hi3.le, hole_coord]
      exact hz
    obtain ⟨U, g, hU, hzU, hg, hgv, hCU⟩ := hn i _ hzC
    have hc := P.contDiff_coord i
    have hf : ContDiff ℝ ∞ fun q : ℂ × ℝ => (shrink (P.coord i q.1), q.2) :=
      (contDiff_shrink.comp (hc.comp contDiff_fst)).prodMk contDiff_snd
    refine ⟨{q | ‖P.coord i q.1‖ < 3 ∧ (shrink (P.coord i q.1), q.2) ∈ U},
      fun q => g (shrink (P.coord i q.1), q.2),
      (isOpen_lt (hc.continuous.comp continuous_fst).norm continuous_const).inter
        (hU.preimage hf.continuous), ⟨hi3, hzU⟩, hg.comp hf, fun q hq => ?_, ?_⟩
    · obtain ⟨v, hv, hv0⟩ := hgv _ hq.2
      obtain ⟨w, hw⟩ := exists_fderiv_shrink_eq hv.1
      have hq1 := P.norm_hole_lt_one i hq.1.le
      rw [hole_coord] at hq1
      refine ⟨(P.axis i * w, v.2), ⟨fun h => absurd h hq1.ne, hv.2⟩, ?_⟩
      have hd : HasFDerivAt (P.coord i)
          ((P.axis i)⁻¹ • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) q.1 := by
        have := ((hasFDerivAt_id (𝕜 := ℝ) q.1).sub_const (P.center i)).const_smul (P.axis i)⁻¹
        refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
        simp only [coord, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul, id]
      have hd1 := ((((contDiff_shrink.differentiable (by simp)) (P.coord i q.1)).hasFDerivAt.comp
        q.1 hd).comp q (hasFDerivAt_fst (𝕜 := ℝ))).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
      have hd' := (hg.differentiable (by simp) (shrink (P.coord i q.1), q.2)).hasFDerivAt.comp q hd1
      have e : fderiv ℝ (fun q => g (shrink (P.coord i q.1), q.2)) q = _ := hd'.fderiv
      rw [e]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
      rwa [inv_mul_cancel_left₀ (P.axis_ne_zero i), hw]
    · ext q
      have hq : ‖P.coord i q.1‖ < 3 →
          (q ∈ P.surface C ↔ (shrink (P.coord i q.1), q.2) ∈ C i) := fun h => by
        rw [← P.hole_mem_surface_iff hC hC' i h.le, hole_coord]
      have hCU' := Set.ext_iff.1 hCU (shrink (P.coord i q.1), q.2)
      constructor
      · rintro ⟨hqC, hq3, hqU⟩
        exact ⟨⟨hq3, hqU⟩, P.surface_subset hC hqC, (hCU'.1 ⟨(hq hq3).1 hqC, hqU⟩).2.2⟩
      · rintro ⟨⟨hq3, hqU⟩, hqc, hq0⟩
        exact ⟨(hq hq3).2 (hCU'.2 ⟨hqU, ⟨mem_closedBall_zero_iff.2 (norm_shrink_le _), hqc.2⟩,
          hq0⟩).1, hq3, hqU⟩
  · push Not at h
    have hV : IsClosed (⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖)) :=
      isClosed_iUnion_of_finite fun i => isClosed_closedBall
    have hq : ∀ q : ℂ × ℝ, q.1 ∉ ⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖) →
        (q ∈ P.surface C ↔ q ∈ (P.strands \ ⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖)) ×ˢ
          Icc (0 : ℝ) 1) := fun q h => by
      rw [← Prod.mk.eta (p := q), P.mem_surface_iff hC, P.mem_curve_iff_of_notMem fun i => ?_]
      · exact ⟨fun h' => ⟨⟨h'.2, h⟩, h'.1⟩, fun h' => ⟨h'.2, h'.1.1⟩⟩
      · by_contra hi
        exact h (P.mem_iUnion_closedBall_iff.2 ⟨i, not_lt.1 hi⟩)
    have hz1 : z ∉ ⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖) := fun h' => by
      obtain ⟨i, hi⟩ := P.mem_iUnion_closedBall_iff.1 h'
      exact (h i).not_ge hi
    have hz2 := (hq (z, t) hz1).1 hz
    obtain ⟨U, g, hU, hzU, hg, hgv, hCU⟩ := exists_chart_of_isNeatCurve P.isNeatCurve
      (p := (z, t)) hz2.1 (a := t - 1) (b := t + 1) ⟨by simp, by simp⟩ (C := curtain _)
      fun q _ => Iff.rfl
    refine ⟨U ∩ Prod.fst ⁻¹' (⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖))ᶜ, g,
      hU.inter (hV.isOpen_compl.preimage continuous_fst), ⟨hzU, hz1⟩, hg, fun q hq => hgv q hq.1,
      ?_⟩
    ext q
    have hCU' := Set.ext_iff.1 hCU q
    constructor
    · rintro ⟨hqC, hqU, hq'⟩
      exact ⟨⟨hqU, hq'⟩, (hCU'.1 ⟨(hq q hq').1 hqC, hqU⟩).2⟩
    · rintro ⟨⟨hqU, hq'⟩, h⟩
      exact ⟨(hq q hq').2 (hCU'.2 ⟨hqU, h⟩).1, hqU, hq'⟩

/-- **Cobordisms in the holes** of a picture give a cobordism. -/
theorem isCobordism_surface {S S' : Fin d → Set ℂ}
    (hC : ∀ i, IsCobordism (range (markedPoint (ks i))) (S' i) (S i) (C i)) :
    IsCobordism (range p) (P.curve S') (P.curve S) (P.surface C) := by
  have hsub := fun i => (hC i).2.2.2.1
  refine ⟨P.isSmoothing_curve fun i => (hC i).1, P.isSmoothing_curve fun i => (hC i).2.1,
    P.isCompact_surface hsub fun i => (hC i).2.2.1.isClosed, P.surface_subset hsub,
    P.isNeatSurface_surface hsub (fun i => (hC i).2.2.2.2.1) fun i => (hC i).2.2.2.2.2.2.2,
    fun z => ?_, fun z => ?_, fun z t hz => ?_⟩
  · have h : (fun i => {w | (w, (0 : ℝ)) ∈ C i}) = S' :=
      funext fun i => Set.ext (hC i).2.2.2.2.2.1
    rw [P.mem_surface_iff hsub, h]
    simp
  · have h : (fun i => {w | (w, (1 : ℝ)) ∈ C i}) = S :=
      funext fun i => Set.ext (hC i).2.2.2.2.2.2.1
    rw [P.mem_surface_iff hsub, h]
    simp
  · rw [P.mem_surface_iff hsub, and_comm, ← P.curve_inter_sphere (T := fun i => {w | (w, t) ∈ C i})]
    exact and_congr_left fun _ => ⟨fun h => ⟨h, mem_sphere_zero_iff_norm.2 hz⟩, fun h => h.1⟩

end Surface

end ArcPicture

end RefinedNotions
