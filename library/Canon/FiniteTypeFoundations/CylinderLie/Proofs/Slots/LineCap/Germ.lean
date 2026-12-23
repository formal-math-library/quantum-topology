/-
A germ which moves thin tubes round the lines onto the strands of a braid.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.BraidTangle
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineGerm
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The germ of a braid

A box contains all moving parts of the strands of a pure word.  The germ is defined off the box
and in open tubes round the lines; at each height it translates each tube onto the strand, and it
fixes what lies off the box.

## Main definitions

* `FiniteTypeFoundations.LineCap.moveBox`, `germDomain`, `strandGerm`.

## Main results

* `FiniteTypeFoundations.LineCap.exists_strand_radius`: thin tubes stay apart.
* `FiniteTypeFoundations.LineCap.isLineGerm_strandGerm`.
-/

open Set Filter Topology
open Canon (BraidWord)
open Canon.BraidGroup (ofWord toPerm)
open Canon.BraidWord (strandX strandY)
open Canon.SlabTangle (straight braidTangle midDepth)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {m : ℕ}

/-- The determinant of an operator of three-space by its entries. -/
theorem det_eq_entries (L : Space →L[ℝ] Space) :
    L.det = (Matrix.of fun i j : Fin 3 => L (EuclideanSpace.single j 1) i).det := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- The box about the moving parts of the strands. -/
def moveBox (m : ℕ) : Set Space :=
  {u | u 0 ∈ Icc (1 / 2 : ℝ) ((m : ℝ) + 1 / 2) ∧ u 1 ∈ Icc (-(5 / 4) : ℝ) (5 / 4) ∧
    u 2 ∈ Icc (1 / 4 : ℝ) (3 / 4)}

/-- The open tubes of radius `r` round the lines and what lies off the box. -/
def germDomain (m : ℕ) (r : ℝ) : Set Space :=
  (moveBox m)ᶜ ∪ ⋃ p : Fin m, {u | ‖lineCoord p u‖ < r}

/-- How far a strand is off its line at a height. -/
def strandShift (w : BraidWord m) (p : Fin m) (z : ℝ) : Space :=
  !₂[strandX w p (midDepth w z) - ((p : ℝ) + 1), strandY w p (midDepth w z), 0]

open Classical in
/-- Each tube is translated at each height onto the strand. -/
def strandGerm (w : BraidWord m) (r : ℝ) (u : Space) : Space :=
  if h : ∃ p : Fin m, ‖lineCoord p u‖ < r then u + strandShift w h.choose (u 2) else u

variable {w : BraidWord m} {r : ℝ}

theorem isClosed_moveBox : IsClosed (moveBox m) := by
  simp only [moveBox, ofPred_and]
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (0 : Fin 3))).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (1 : Fin 3))).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (2 : Fin 3))))

theorem isCompact_moveBox : IsCompact (moveBox m) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_moveBox
    ((Metric.isBounded_closedBall (x := (0 : Space)) (r := (m : ℝ) + 3)).subset fun u hu => ?_)
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := hu
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem isOpen_lineTube (p : Fin m) (r : ℝ) : IsOpen {u : Space | ‖lineCoord p u‖ < r} :=
  isOpen_lt (continuous_lineCoord p).norm continuous_const

theorem abs_le_of_lineCoord {p : Fin m} {u : Space} (h : ‖lineCoord p u‖ < r) :
    |u 0 - ((p : ℝ) + 1)| < r ∧ |u 1| < r :=
  ⟨(Complex.abs_re_le_norm (lineCoord p u)).trans_lt h,
    (Complex.abs_im_le_norm (lineCoord p u)).trans_lt h⟩

/-- Thin tubes round different lines are apart. -/
theorem eq_of_lineCoord_lt (hr : r ≤ 1 / 2) {p q : Fin m} {u : Space}
    (hp : ‖lineCoord p u‖ < r) (hq : ‖lineCoord q u‖ < r) : p = q := by
  have hp' := abs_lt.1 (abs_le_of_lineCoord hp).1
  have hq' := abs_lt.1 (abs_le_of_lineCoord hq).1
  refine Fin.ext ?_
  have k1 : ((p : ℕ) : ℝ) < (q : ℕ) + 1 := by linarith
  have k2 : ((q : ℕ) : ℝ) < (p : ℕ) + 1 := by linarith
  norm_cast at k1 k2
  omega

theorem strandGerm_of_lt (hr : r ≤ 1 / 2) {p : Fin m} {u : Space}
    (h : ‖lineCoord p u‖ < r) : strandGerm w r u = u + strandShift w p (u 2) := by
  have he : ∃ p : Fin m, ‖lineCoord p u‖ < r := ⟨p, h⟩
  rw [strandGerm, dif_pos he, eq_of_lineCoord_lt hr he.choose_spec h]

theorem strandShift_two (p : Fin m) (z : ℝ) : strandShift w p z 2 = 0 := rfl

theorem strandGerm_two (u : Space) : strandGerm w r u 2 = u 2 := by
  unfold strandGerm
  split_ifs <;> simp [strandShift_two]

theorem contDiff_strandShift (p : Fin m) : ContDiff ℝ ∞ (strandShift w p) :=
  contDiff_euclidean.2 fun j => by
    have h := Canon.SlabTangle.contDiff_strandXY w p
    have hm := (Canon.SlabTangle.isDepth_midDepth w).1
    fin_cases j <;> simp [strandShift]
    exacts [(h.1.comp hm).sub contDiff_const, h.2.comp hm, contDiff_const]

section pure

variable (hw : toPerm (ofWord w) = 1)

include hw

theorem braidTangle_eq_straight_add (p : Fin m) (z : ℝ) :
    (braidTangle w hw).toFun p z = (straight m 0).toFun p z + strandShift w p z := by
  rw [braidTangle, Canon.SlabTangle.trackTangle_toFun, Canon.SlabTangle.straight_toFun]
  ext j
  fin_cases j <;> simp [strandShift]

/-- Outside the middle half nothing moves. -/
theorem strandShift_of_notMem (p : Fin m) {z : ℝ} (hz : z ≤ 1 / 4 ∨ 3 / 4 ≤ z) :
    strandShift w p z = 0 := by
  obtain ⟨hx, hy⟩ := Canon.SlabTangle.strandXY_of_outside hw p (u := midDepth w z)
    (hz.imp (fun h => (Canon.SlabTangle.midDepth_of_le w h).ge)
      fun h => (Canon.SlabTangle.midDepth_of_ge w h).le)
  ext j
  fin_cases j <;> simp [strandShift, hx, hy]

/-- **Thin tubes round the strands stay apart.** -/
theorem exists_strand_radius : ∃ r ∈ Ioc (0 : ℝ) (1 / 8), ∀ z ∈ Icc (1 / 4 : ℝ) (3 / 4),
    ∀ p q : Fin m, ‖(straight m 0).toFun p z + strandShift w p z -
      ((straight m 0).toFun q z + strandShift w q z)‖ < 6 * r → p = q := by
  have hpos : ∀ p q : Fin m, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (1 / 4 : ℝ) (3 / 4),
      ‖(braidTangle w hw).toFun p z - (braidTangle w hw).toFun q z‖ < 6 * r → p = q := by
    intro p q
    rcases eq_or_ne p q with rfl | hne
    · exact Eventually.of_forall fun r z _ _ => rfl
    obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).exists_isMinOn
      (nonempty_Icc.2 (by norm_num))
      (f := fun z => ‖(braidTangle w hw).toFun p z - (braidTangle w hw).toFun q z‖)
      (((braidTangle w hw).smooth p).continuous.sub
        ((braidTangle w hw).smooth q).continuous).norm.continuousOn
    have h0 : 0 < ‖(braidTangle w hw).toFun p z₀ - (braidTangle w hw).toFun q z₀‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      exact fun e => hne ((braidTangle w hw).eq_of_toFun_eq e).1
    filter_upwards [Ioo_mem_nhdsGT (div_pos h0 (show (0 : ℝ) < 6 by norm_num))] with r hr z hz hlt
    have h1 : _ ≤ _ := (isMinOn_iff.1 hmin) z hz
    have h2 := (lt_div_iff₀ (show (0 : ℝ) < 6 by norm_num)).1 hr.2
    linarith
  have h8 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) (1 / 8) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨r, hr, hall⟩ :=
    (h8.and (eventually_all.2 fun p => eventually_all.2 (hpos p))).exists
  exact ⟨r, ⟨hr.1, hr.2.le⟩, fun z hz p q h => hall p q z hz
    (by rwa [braidTangle_eq_straight_add hw, braidTangle_eq_straight_add hw])⟩

omit hw in
/-- In a tube the germ stays in the box at the heights of the box. -/
theorem strandGerm_mem_moveBox (hr : r ≤ 1 / 2) {p : Fin m} {u : Space}
    (h : ‖lineCoord p u‖ < r) (hz : u 2 ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    strandGerm w r u ∈ moveBox m := by
  obtain ⟨h0, h1⟩ := abs_le_of_lineCoord h
  obtain ⟨h0, h0'⟩ := abs_lt.1 h0
  obtain ⟨h1, h1'⟩ := abs_lt.1 h1
  obtain ⟨⟨hX, hX'⟩, hY⟩ := Canon.BraidWord.strand_mem_box w p (midDepth w (u 2))
  obtain ⟨hY, hY'⟩ := abs_le.1 hY
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by rwa [strandGerm_two]⟩ <;> rw [strandGerm_of_lt hr h] <;>
    simp [strandShift] <;> linarith

/-- **The germ fixes what lies off the box.** -/
theorem strandGerm_of_notMem (hr : r ≤ 1 / 2) {u : Space} (hu : u ∉ moveBox m) :
    strandGerm w r u = u := by
  by_cases he : ∃ p : Fin m, ‖lineCoord p u‖ < r
  · obtain ⟨p, hp⟩ := he
    rw [strandGerm_of_lt hr hp, add_eq_left]
    refine strandShift_of_notMem hw p (not_and_or.1 (fun hz => hu ?_) |>.imp not_lt.1 not_lt.1)
    obtain ⟨h0, h1⟩ := abs_le_of_lineCoord hp
    obtain ⟨h0, h0'⟩ := abs_lt.1 h0
    obtain ⟨h1, h1'⟩ := abs_lt.1 h1
    have hp' : ((p : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
    have hp0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hz.1.le, hz.2.le⟩
  · rw [strandGerm, dif_neg he]

omit hw in
theorem mem_tube_of_mem_germDomain {u : Space} (hu : u ∈ germDomain m r) (hC : u ∈ moveBox m) :
    ∃ p : Fin m, ‖lineCoord p u‖ < r :=
  hu.elim (fun h => absurd hC h) fun h => by simpa using h

omit hw in
/-- The germ near a point of a tube. -/
theorem hasFDerivAt_strandGerm (hr : r ≤ 1 / 2) {p : Fin m} {u : Space}
    (h : ‖lineCoord p u‖ < r) :
    HasFDerivAt (strandGerm w r) (ContinuousLinearMap.id ℝ Space +
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
        (deriv (strandShift w p) (u 2))) u := by
  have hd : HasFDerivAt (fun v : Space => strandShift w p (v 2))
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
        (deriv (strandShift w p) (u 2))) u := by
    have := (((contDiff_strandShift (w := w) p).differentiable (by simp)) (u 2)).hasDerivAt
      |>.hasFDerivAt.comp u ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt)
    refine this.congr_fderiv ?_
    ext v
    simp
  refine ((hasFDerivAt_id u).add hd).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lineTube p r).mem_nhds h] with v hv
  exact strandGerm_of_lt hr hv

/-- The germ is smooth with determinant one. -/
theorem strandGerm_smooth_at (hr : r ≤ 1 / 2) {u : Space} (hu : u ∈ germDomain m r) :
    ContDiffAt ℝ ∞ (strandGerm w r) u ∧ (fderiv ℝ (strandGerm w r) u).det = 1 := by
  by_cases hC : u ∈ moveBox m
  · obtain ⟨p, hp⟩ := mem_tube_of_mem_germDomain hu hC
    refine ⟨(contDiffAt_id.add ((contDiff_strandShift (w := w) p).contDiffAt.comp u
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lineTube p r).mem_nhds hp) fun v hv =>
          strandGerm_of_lt hr hv), ?_⟩
    have hz : deriv (strandShift w p) (u 2) 2 = 0 := by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (u 2)
        (((contDiff_strandShift (w := w) p).differentiable (by simp)) (u 2)).hasDerivAt)
      exact (hasDerivAt_const (u 2) (0 : ℝ)).unique this |>.symm
    rw [(hasFDerivAt_strandGerm hr hp).fderiv, det_eq_entries, Matrix.det_fin_three]
    simp [hz]
  · have he : strandGerm w r =ᶠ[𝓝 u] id :=
      Filter.eventually_of_mem (isClosed_moveBox.isOpen_compl.mem_nhds hC) fun v hv =>
        strandGerm_of_notMem hw hr hv
    refine ⟨contDiffAt_id.congr_of_eventuallyEq he, ?_⟩
    rw [he.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]

/-- **The germ of a pure word.** -/
theorem isLineGerm_strandGerm (hr₀ : 0 < r) (hr : r ≤ 1 / 8)
    (hsep : ∀ z ∈ Icc (1 / 4 : ℝ) (3 / 4), ∀ p q : Fin m,
      ‖(straight m 0).toFun p z + strandShift w p z -
        ((straight m 0).toFun q z + strandShift w q z)‖ < 6 * r → p = q) :
    Slots.IsLineGerm (braidTangle w hw) (strandGerm w r) (germDomain m r) where
  isOpen := isClosed_moveBox.isOpen_compl.union (isOpen_iUnion fun p => isOpen_lineTube p r)
  lines_subset := fun u ⟨p, hp⟩ => .inr (mem_iUnion.2 ⟨p, lt_of_le_of_lt hp hr₀⟩)
  contDiffOn u hu := (strandGerm_smooth_at hw (by linarith) hu).1.contDiffWithinAt
  det_pos u hu := by rw [(strandGerm_smooth_at hw (by linarith) hu).2]; exact one_pos
  injOn := by
    have hr2 : r ≤ 1 / 2 := by linarith
    intro u hu v hv e
    have ez : u 2 = v 2 := by rw [← strandGerm_two (w := w) (r := r) u, e, strandGerm_two]
    by_cases hz : u 2 ∈ Icc (1 / 4 : ℝ) (3 / 4)
    swap
    · rwa [strandGerm_of_notMem hw hr2 (fun h => hz h.2.2),
        strandGerm_of_notMem hw hr2 (fun h => hz (ez ▸ h.2.2))] at e
    by_cases hCu : u ∈ moveBox m <;> by_cases hCv : v ∈ moveBox m
    · obtain ⟨p, hp⟩ := mem_tube_of_mem_germDomain hu hCu
      obtain ⟨q, hq⟩ := mem_tube_of_mem_germDomain hv hCv
      have hu' := strandGerm_of_lt (w := w) hr2 hp
      have hv' := strandGerm_of_lt (w := w) hr2 hq
      have hn : ∀ {a : Fin m} {x : Space}, ‖lineCoord a x‖ < r →
          ‖x - (straight m 0).toFun a (x 2)‖ < 2 * r := fun {a x} hx => by
        obtain ⟨h0, h1⟩ := abs_le_of_lineCoord hx
        rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by linarith), Fin.sum_univ_three]
        simp [Canon.SlabTangle.straight_toFun, sq_abs]
        nlinarith [abs_nonneg (x 0 - ((a : ℝ) + 1)), abs_nonneg (x 1),
          sq_abs (x 0 - ((a : ℝ) + 1)), sq_abs (x 1)]
      obtain rfl := hsep (u 2) hz p q (by
        have key : (straight m 0).toFun p (u 2) + strandShift w p (u 2) -
            ((straight m 0).toFun q (u 2) + strandShift w q (u 2)) =
            (v - (straight m 0).toFun q (v 2)) - (u - (straight m 0).toFun p (u 2)) +
              (strandGerm w r u - strandGerm w r v) := by
          rw [hu', hv', ← ez]; abel
        rw [key, e, sub_self, add_zero]
        linarith [norm_sub_le (v - (straight m 0).toFun q (v 2))
          (u - (straight m 0).toFun p (u 2)), hn hp, hn hq])
      rw [hu', hv', ← ez, add_left_inj] at e
      exact e
    · obtain ⟨p, hp⟩ := mem_tube_of_mem_germDomain hu hCu
      rw [strandGerm_of_notMem hw hr2 hCv] at e
      exact absurd (e ▸ strandGerm_mem_moveBox hr2 hp hz) hCv
    · obtain ⟨q, hq⟩ := mem_tube_of_mem_germDomain hv hCv
      rw [strandGerm_of_notMem hw hr2 hCu] at e
      exact absurd (e ▸ strandGerm_mem_moveBox hr2 hq (ez ▸ hz)) hCu
    · rwa [strandGerm_of_notMem hw hr2 hCu, strandGerm_of_notMem hw hr2 hCv] at e
  eventually_id := ⟨moveBox m, isCompact_moveBox, subset_union_left,
    fun _ hu => strandGerm_of_notMem hw (by linarith) hu⟩
  image_line i := by
    rw [← range_comp]
    refine congrArg range (funext fun t => ?_)
    rw [Function.comp_apply, braidTangle_eq_straight_add hw,
      strandGerm_of_lt (p := i) (by linarith) (by simp [lineCoord, hr₀,
        Canon.SlabTangle.straight_toFun, show (⟨0, 0⟩ : ℂ) = 0 from rfl])]
    simp

/-- Near the lines the germ is the translation onto the strands. -/
theorem eventually_strandGerm (hr₀ : 0 < r) (hr : r ≤ 1 / 2) (i : Fin m) (t : ℝ) :
    ∀ᶠ u in 𝓝 ((straight m 0).toFun i t), strandGerm w r u =
      u + ((braidTangle w hw).toFun i (u 2) - (straight m 0).toFun i (u 2)) := by
  filter_upwards [(isOpen_lineTube i r).mem_nhds
    (show ‖lineCoord i ((straight m 0).toFun i t)‖ < r by
      simp [lineCoord, Canon.SlabTangle.straight_toFun, show (⟨0, 0⟩ : ℂ) = 0 from rfl, hr₀])]
    with u hu
  rw [strandGerm_of_lt hr hu, braidTangle_eq_straight_add hw, add_sub_cancel_left]

end pure

end FiniteTypeFoundations.LineCap

end
