/-
The bigon of the lens, for the examples of loops of chains and of gons.
-/
import Canon.Skein.Diagram.KChain
import Canon.Lemmas.CurveDiagram.GonExamples
import Canon.Lemmas.CurveDiagram.LensSegments

/-!
# The bigon of the lens

The lens `CurveDiagram.lensArcs` is made of the segment of the real axis from `-3` to `3` and of
the arc of the parabola `y = 1 - x ^ 2` from `-3 - 8i` to `3 - 8i`, which cross at `-1` and at
`1`.  The segment from `-1` to `1` and the parabola from `1` back to `-1` form a `2`-chain, with
its two corners at the crossings, where no turn is to be chosen.  Each corner is rounded along a
vertical chord, and the loop that results runs once round the frontier of a convex region away
from the marked points.

* `CurveDiagram.lensChain`: the `2`-chain, made of the two segments `CurveDiagram.lensBase`
  and `CurveDiagram.lensCap` of `Canon.Lemmas.CurveDiagram.LensSegments`.
* `CurveDiagram.lensArc`: the arcs at the two corners, along the chords `re z = 1 / 2` and
  `re z = -1 / 2`, inside discs that contain no marked point and no second crossing; they round
  the corners in the order of the chain (`CurveDiagram.snd_lensArc_mem`) and without double
  point (`CurveDiagram.exists_injective_corner_lensArc`).
* `CurveDiagram.lensLoop`: the loop; it is simple (`CurveDiagram.lensLoop_simple`) and runs
  round the frontier of the compact convex region `CurveDiagram.lensBody`
  (`CurveDiagram.range_lensLoop`), which contains no marked point
  (`CurveDiagram.notMem_marks_of_mem_lensBody`).
-/

open Set Topology
open scoped Manifold

namespace CurveDiagram

/-! ### The arcs of the lens near the crossings -/

/-- Over the points of the real axis at a distance between `1 / 2` and `1` from the origin, the
arcs of the lens are at most `3 / 4` above the real axis, and not below it. -/
theorem lensHeight_mem (j : Fin 2) {x : ℝ} (h1 : 1 / 4 ≤ x ^ 2) (h2 : x ^ 2 ≤ 1) :
    lensHeight j x ∈ Icc (0 : ℝ) (3 / 4) := by
  fin_cases j
  · change (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 4)
    exact ⟨le_rfl, by norm_num⟩
  · change 1 - x ^ 2 ∈ Icc (0 : ℝ) (3 / 4)
    exact ⟨by linarith, by linarith⟩

/-- A complex number whose real part is at most `1 / 2` and whose imaginary part is at most
`3 / 4` in absolute value has norm at most `1`. -/
theorem norm_le_one_of_abs_le {w : ℂ} (h1 : |w.re| ≤ 1 / 2) (h2 : |w.im| ≤ 3 / 4) : ‖w‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg w), Complex.sq_norm, Complex.normSq_apply]
  nlinarith [abs_le.1 h1, abs_le.1 h2]

/-- Near a crossing the arcs of the lens stay in the closed disc of radius `1` round it: from
the time `1 / 3` to the time `5 / 12` for the crossing `-1`, and from the time `7 / 12` to the
time `2 / 3` for the crossing `1`. -/
theorem curve_lensArcs_mem_closedBall (j : Fin 2) {p : ℂ} {s : ℝ}
    (hs : s ∈ Icc (1 / 3 : ℝ) (5 / 12) ∧ p = -1 ∨ s ∈ Icc (7 / 12 : ℝ) (2 / 3) ∧ p = 1) :
    lensArcs.curve (.inl j) s ∈ Metric.closedBall p 1 := by
  have h01 : s ∈ Icc (0 : ℝ) 1 := by
    rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> constructor <;> linarith [h.1, h.2]
  have hx1 : 1 / 4 ≤ (6 * s - 3) ^ 2 := by
    rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> nlinarith [h.1, h.2]
  have hx2 : (6 * s - 3) ^ 2 ≤ 1 := by
    rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> nlinarith [h.1, h.2]
  have hh := lensHeight_mem j hx1 hx2
  rw [mem_closedBall_iff_norm]
  apply norm_le_one_of_abs_le
  · rw [Complex.sub_re, re_curve_lensArcs j h01, abs_le]
    rcases hs with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> constructor <;> norm_num <;> linarith [h.1, h.2]
  · rw [Complex.sub_im, im_curve_lensArcs j h01, abs_le]
    rcases hs with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> constructor <;> norm_num <;> linarith [hh.1, hh.2]

/-! ### The arcs at the two corners -/

/-- The times at which the arcs of the lens are at the two corners of the bigon. -/
noncomputable def lensCornerTime : Fin 2 → ℝ := ![2 / 3, 1 / 3]

/-- The times at which the arcs of the lens meet the chords that round the two corners of the
bigon: `7 / 12`, above the point `1 / 2` of the real axis, and `5 / 12`, above `-1 / 2`. -/
noncomputable def lensTime : Fin 2 → ℝ := ![7 / 12, 5 / 12]

/-- Between the chord of a corner and the corner, the arcs of the lens stay in the closed disc
of radius `1` round the corner. -/
theorem curve_lensArcs_mem_closedBall_lensCorner (i j : Fin 2) {s : ℝ}
    (hs : s ∈ uIcc (lensTime i) (lensCornerTime i)) :
    lensArcs.curve (.inl j) s ∈ Metric.closedBall (lensCorner i) 1 := by
  fin_cases i
  · refine curve_lensArcs_mem_closedBall j (.inr ⟨?_, rfl⟩)
    change s ∈ uIcc (7 / 12 : ℝ) (2 / 3) at hs
    rwa [uIcc_of_le (by norm_num)] at hs
  · refine curve_lensArcs_mem_closedBall j (.inl ⟨?_, rfl⟩)
    change s ∈ uIcc (5 / 12 : ℝ) (1 / 3) at hs
    rwa [uIcc_of_ge (by norm_num)] at hs

/-- The chord of a corner leaves the segment of the bigon of the lens that ends there at a point
of this segment other than its end. -/
theorem lensTime_mem_fst (i : Fin 2) :
    lensTime i ∈ uIcc (lensSeg i).src (lensSeg i).tgt \ {(lensSeg i).tgt} := by
  fin_cases i
  · change (7 / 12 : ℝ) ∈ uIcc (1 / 3 : ℝ) (2 / 3) \ {2 / 3}
    rw [uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · change (5 / 12 : ℝ) ∈ uIcc (2 / 3 : ℝ) (1 / 3) \ {1 / 3}
    rw [uIcc_of_ge (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The chord of a corner reaches the segment of the bigon of the lens that starts there at a
point of this segment other than its start. -/
theorem lensTime_mem_snd (i : Fin 2) :
    lensTime i ∈ uIcc (lensSeg (finRotate 2 i)).src (lensSeg (finRotate 2 i)).tgt \
      {(lensSeg (finRotate 2 i)).src} := by
  fin_cases i
  · change (7 / 12 : ℝ) ∈ uIcc (2 / 3 : ℝ) (1 / 3) \ {2 / 3}
    rw [uIcc_of_ge (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · change (5 / 12 : ℝ) ∈ uIcc (1 / 3 : ℝ) (2 / 3) \ {1 / 3}
    rw [uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The arcs that round the two corners of the bigon of the lens, inside the closed discs of
radius `1` round the crossings: the vertical chord above the point `1 / 2` of the real axis,
from the base up to the cap, and the vertical chord above the point `-1 / 2`, from the cap down
to the base. -/
noncomputable def lensArc (i : Fin 2) :
    (lensSeg i).TurnArc (lensSeg (finRotate 2 i)) true false :=
  .mk (Metric.closedBall (lensCorner i) 1) (lensTime i) (lensTime i) (linePath _ _)
    ⟨isClosedDisc_closedBall _ (by norm_num), by
      rw [show lensArcs.curve (lensSeg i).comp ((lensSeg i).endpoint true) = lensCorner i from
        curve_lensSeg_tgt i]
      exact Metric.closedBall_mem_nhds _ (by norm_num),
      fun z hz ↦ absurd hz.1 (notMem_marks_of_mem_closedBall (lensCorner_eq i) hz.2),
      (curve_lensSeg_src i).trans (curve_lensSeg_tgt i).symm, lensTime_mem_fst i,
      lensTime_mem_snd i, image_subset_iff.2 fun s hs ↦ by
        have hc : (lensSeg i).endpoint true = lensCornerTime i := by fin_cases i <;> rfl
        have hj : ∃ j : Fin 2, (lensSeg i).comp = .inl j := by fin_cases i <;> exact ⟨_, rfl⟩
        obtain ⟨j, hj⟩ := hj
        rw [hc] at hs
        rw [mem_preimage, hj]
        exact curve_lensArcs_mem_closedBall_lensCorner i j hs,
      image_subset_iff.2 fun s hs ↦ by
        have hc : (lensSeg (finRotate 2 i)).endpoint false = lensCornerTime i := by
          fin_cases i <;> rfl
        have hj : ∃ j : Fin 2, (lensSeg (finRotate 2 i)).comp = .inl j := by
          fin_cases i <;> exact ⟨_, rfl⟩
        obtain ⟨j, hj⟩ := hj
        rw [hc, uIcc_comm] at hs
        rw [mem_preimage, hj]
        exact curve_lensArcs_mem_closedBall_lensCorner i j hs, by
      rintro _ ⟨t, rfl⟩
      have hσ : lensArcs.curve (lensSeg i).comp (lensTime i) ∈
          Metric.closedBall (lensCorner i) 1 := by
        have hj : ∃ j : Fin 2, (lensSeg i).comp = .inl j := by fin_cases i <;> exact ⟨_, rfl⟩
        obtain ⟨j, hj⟩ := hj
        rw [hj]
        exact curve_lensArcs_mem_closedBall_lensCorner i j left_mem_uIcc
      have hτ : lensArcs.curve (lensSeg (finRotate 2 i)).comp (lensTime i) ∈
          Metric.closedBall (lensCorner i) 1 := by
        have hj : ∃ j : Fin 2, (lensSeg (finRotate 2 i)).comp = .inl j := by
          fin_cases i <;> exact ⟨_, rfl⟩
        obtain ⟨j, hj⟩ := hj
        rw [hj]
        exact curve_lensArcs_mem_closedBall_lensCorner i j left_mem_uIcc
      have h := linePath_mem (convex_closedBall (lensCorner i) 1) hσ hτ t
      exact ⟨h, notMem_marks_of_mem_closedBall (lensCorner_eq i) h⟩⟩

/-- The disc of each arc of the bigon of the lens contains no crossing of the lens other than
the corner that the arc rounds. -/
theorem cross_inter_nhd_lensArc (i : Fin 2) :
    lensArcs.cross ∩ (lensArc i).nhd ⊆ {lensArcs.curve (lensSeg i).comp (lensSeg i).tgt} := by
  rw [cross_lensArcs, curve_lensSeg_tgt]
  rintro z ⟨hz, hz'⟩
  have h1 : ‖z - lensCorner i‖ ≤ 1 := mem_closedBall_iff_norm.1 hz'
  fin_cases i
  · rcases hz with rfl | rfl
    · rfl
    · change ‖(-1 : ℂ) - 1‖ ≤ 1 at h1
      norm_num at h1
  · rcases hz with rfl | rfl
    · change ‖(1 : ℂ) - -1‖ ≤ 1 at h1
      norm_num at h1
    · rfl

/-- The bigon of the lens: the base of the lens and then its cap, as a `2`-chain.  Its two
corners lie at the crossings, which are not marked, so that there is no turn to choose. -/
noncomputable def lensChain : lensArcs.KChain 2 where
  seg := lensSeg
  loop h := absurd h two_ne_zero
  junction i := (curve_lensSeg_tgt i).trans (curve_lensSeg_src i).symm
  turn i h := absurd h (curve_lensSeg_tgt_notMem i)
  isSegment i := Or.inl (by fin_cases i <;> rfl)
  disjoint i j hij := Or.inl fun h ↦ hij (by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide))

/-! ### The corners are rounded without double point -/

/-- Along each segment of the bigon of the lens, the chord of the previous corner arrives
before the point where the chord of the next corner leaves. -/
theorem snd_lensArc_mem (i : Fin 2) :
    (lensArc ((finRotate 2).symm i)).snd ∈
      uIcc (lensSeg i).src (lensArc i).fst \ {(lensArc i).fst} := by
  fin_cases i
  · change (5 / 12 : ℝ) ∈ uIcc (1 / 3 : ℝ) (7 / 12) \ {7 / 12}
    rw [uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · change (7 / 12 : ℝ) ∈ uIcc (2 / 3 : ℝ) (5 / 12) \ {5 / 12}
    rw [uIcc_of_ge (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Strictly between the two crossings the two arcs of the lens are at different heights. -/
theorem lensHeight_ne {i j : Fin 2} (hij : i ≠ j) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    lensHeight i x ≠ lensHeight j x := by
  have h : (0 : ℝ) < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h.ne
  · exact h.ne'
  · exact absurd rfl hij

/-- The real part of a point of a stretch of an arc of the lens. -/
theorem re_strandPath_lensArcs (j : Fin 2) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (u : unitInterval) :
    (lensArcs.strandPath (.inl j) a b u).re = 6 * (a + u * (b - a)) - 3 :=
  re_curve_lensArcs j (strandParam_mem (convex_Icc 0 1) ha hb u)

/-- The imaginary part of a point of a stretch of an arc of the lens. -/
theorem im_strandPath_lensArcs (j : Fin 2) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (u : unitInterval) :
    (lensArcs.strandPath (.inl j) a b u).im = lensHeight j (6 * (a + u * (b - a)) - 3) :=
  im_curve_lensArcs j (strandParam_mem (convex_Icc 0 1) ha hb u)

/-- A stretch of an arc of the lens between two different times is an injective path. -/
theorem injective_strandPath_lensArcs (j : Fin 2) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≠ b) :
    Function.Injective (lensArcs.strandPath (.inl j) a b) := by
  intro s t hst
  have h := congrArg Complex.re hst
  rw [re_strandPath_lensArcs j ha hb, re_strandPath_lensArcs j ha hb] at h
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hab.symm) (by linarith))

/-- The imaginary part of a point of a straight path. -/
theorem im_linePath (a b : ℂ) (t : unitInterval) :
    (linePath a b t).im = a.im + t * (b.im - a.im) := by
  change (a + (t : ℝ) • (b - a)).im = _
  simp

/-- A corner of the lens rounded along a vertical chord has no double point: a stretch of one
arc of the lens up to the time `a`, the vertical chord from the point of this arc to the point
of the other arc at this time, and a stretch of the other arc from the time `a` on, all of
them strictly between the two crossings. -/
theorem injective_corner_lensArcs {i j : Fin 2} (hij : i ≠ j) {a a₀ b₀ : ℝ}
    (ha : a ∈ Ioo (1 / 3 : ℝ) (2 / 3)) (ha₀ : a₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3))
    (hb₀ : b₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3)) (hne : a₀ ≠ a) (hne' : a ≠ b₀) :
    Function.Injective ((lensArcs.strandPath (.inl i) a₀ a).trans
      ((linePath (lensArcs.curve (.inl i) a) (lensArcs.curve (.inl j) a)).trans
        (lensArcs.strandPath (.inl j) a b₀))) := by
  have hI : Ioo (1 / 3 : ℝ) (2 / 3) ⊆ Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx : ∀ {u : ℝ}, u ∈ Ioo (1 / 3 : ℝ) (2 / 3) → 6 * u - 3 ∈ Ioo (-1 : ℝ) 1 := fun hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hab : lensArcs.curve (.inl i) a ≠ lensArcs.curve (.inl j) a := fun h ↦ by
    have h1 := congrArg Complex.im h
    rw [im_curve_lensArcs i (hI ha), im_curve_lensArcs j (hI ha)] at h1
    exact lensHeight_ne hij (hx ha) h1
  have hL := injective_linePath hab
  have hre : ∀ t, (linePath (lensArcs.curve (.inl i) a) (lensArcs.curve (.inl j) a) t).re =
      6 * a - 3 := fun t ↦ by
    rw [re_linePath, re_curve_lensArcs i (hI ha), re_curve_lensArcs j (hI ha), sub_self,
      mul_zero, add_zero]
  have hzero : ∀ t : unitInterval, 6 * (a + t * (b₀ - a)) - 3 = 6 * a - 3 → t = 0 := fun t h ↦
    Subtype.ext ((mul_eq_zero.1 (by linarith : (t : ℝ) * (b₀ - a) = 0)).resolve_right
      (sub_ne_zero.2 hne'.symm))
  have hone : ∀ s : unitInterval, 6 * (a₀ + s * (a - a₀)) - 3 = 6 * a - 3 → s = 1 := fun s h ↦
    Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 (by
      change ((s : ℝ) - 1) * (a - a₀) = 0
      linarith)).resolve_right (sub_ne_zero.2 hne.symm)))
  refine injective_trans _ _ (injective_strandPath_lensArcs i (hI ha₀) (hI ha) hne)
    (injective_trans _ _ hL (injective_strandPath_lensArcs j (hI ha) (hI hb₀) hne')
      fun s t h ↦ ?_) fun s t h ↦ ?_
  · have h1 := congrArg Complex.re h
    rw [hre, re_strandPath_lensArcs j (hI ha) (hI hb₀)] at h1
    have ht := hzero t h1.symm
    refine ⟨hL (h.trans ?_), ht⟩
    rw [ht, Path.source, Path.target]
  · rw [Path.trans_apply] at h
    split_ifs at h with ht
    · have h1 := congrArg Complex.re h
      rw [hre, re_strandPath_lensArcs i (hI ha₀) (hI ha)] at h1
      have hs := hone s h1
      have h2 := congrArg Subtype.val (hL (h.symm.trans (by rw [hs, Path.target, Path.source])))
      exact ⟨hs, Subtype.ext (by
        change 2 * (t : ℝ) = 0 at h2
        change (t : ℝ) = 0
        linarith)⟩
    · have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      rw [re_strandPath_lensArcs i (hI ha₀) (hI ha), re_strandPath_lensArcs j (hI ha) (hI hb₀)]
        at h1
      rw [im_strandPath_lensArcs i (hI ha₀) (hI ha), im_strandPath_lensArcs j (hI ha) (hI hb₀),
        ← h1] at h2
      exact absurd h2 (lensHeight_ne hij (hx (strandParam_mem (convex_Ioo _ _) ha₀ ha s)))

/-- The two corners of the bigon of the lens are rounded along their chords without double
point. -/
theorem exists_injective_corner_lensArc (i : Fin 2) :
    ∃ c ∈ uIcc (lensArc ((finRotate 2).symm i)).snd (lensArc i).fst \ {(lensArc i).fst},
      ∃ d ∈ uIcc (lensArc i).snd (lensArc (finRotate 2 i)).fst \ {(lensArc i).snd},
        Function.Injective ((lensArcs.strandPath (lensSeg i).comp c (lensArc i).fst).trans
          ((lensArc i).arc.trans
            (lensArcs.strandPath (lensSeg (finRotate 2 i)).comp (lensArc i).snd d))) := by
  fin_cases i
  · refine ⟨5 / 12, ?_, 5 / 12, ?_, injective_corner_lensArcs (i := 0) (j := 1) (by decide)
      (a := 7 / 12) (a₀ := 5 / 12) (b₀ := 5 / 12) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)⟩
    · change (5 / 12 : ℝ) ∈ uIcc (5 / 12 : ℝ) (7 / 12) \ {7 / 12}
      exact ⟨left_mem_uIcc, by norm_num⟩
    · change (5 / 12 : ℝ) ∈ uIcc (7 / 12 : ℝ) (5 / 12) \ {7 / 12}
      exact ⟨right_mem_uIcc, by norm_num⟩
  · refine ⟨7 / 12, ?_, 7 / 12, ?_, injective_corner_lensArcs (i := 1) (j := 0) (by decide)
      (a := 5 / 12) (a₀ := 7 / 12) (b₀ := 7 / 12) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)⟩
    · change (7 / 12 : ℝ) ∈ uIcc (7 / 12 : ℝ) (5 / 12) \ {5 / 12}
      exact ⟨left_mem_uIcc, by norm_num⟩
    · change (7 / 12 : ℝ) ∈ uIcc (5 / 12 : ℝ) (7 / 12) \ {5 / 12}
      exact ⟨right_mem_uIcc, by norm_num⟩

/-! ### The loop -/

/-- A point of a concatenation of two paths is a point of the first path, reached in the first
half of the time, or a point of the second path, reached in the second half. -/
theorem exists_trans_eq {X : Type*} [TopologicalSpace X] {x y z : X} (p : Path x y)
    (q : Path y z) (s : unitInterval) :
    (∃ u : unitInterval, (s : ℝ) = u / 2 ∧ (p.trans q) s = p u) ∨
      ∃ u : unitInterval, (s : ℝ) = (1 + u) / 2 ∧ (p.trans q) s = q u := by
  rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
  · have hu : (2 * s : ℝ) ∈ unitInterval := ⟨by linarith [s.2.1], by linarith⟩
    exact .inl ⟨⟨_, hu⟩, by simp, trans_half_left p q ⟨_, hu⟩ s (by simp)⟩
  · have hu : (2 * s - 1 : ℝ) ∈ unitInterval := ⟨by linarith, by linarith [s.2.2]⟩
    exact .inr ⟨⟨_, hu⟩, by simp, trans_half_right p q ⟨_, hu⟩ s (by simp)⟩

/-- The loop of the bigon of the lens: along the real axis from `-1 / 2` to `1 / 2`, up the
vertical chord to the parabola, back along the parabola to the point above `-1 / 2`, and down
the vertical chord to `-1 / 2`. -/
noncomputable def lensLoop :
    Path (lensArcs.curve (lensSeg 0).comp (lensArc 1).snd)
      (lensArcs.curve (lensSeg 0).comp (lensArc 1).snd) :=
  ((lensArcs.strandPath (lensSeg 0).comp (lensArc 1).snd (lensArc 0).fst).trans
    (lensArc 0).arc).trans
      (((lensArcs.strandPath (lensSeg 1).comp (lensArc 0).snd (lensArc 1).fst).trans
        (lensArc 1).arc).cast rfl rfl)

/-- The first piece of the loop of the bigon of the lens runs along the real axis from `-1 / 2`
to `1 / 2`. -/
theorem lensLoop_base (u : unitInterval) :
    (lensArcs.strandPath (lensSeg 0).comp (lensArc 1).snd (lensArc 0).fst u).re = u - 1 / 2 ∧
      (lensArcs.strandPath (lensSeg 0).comp (lensArc 1).snd (lensArc 0).fst u).im = 0 := by
  have h1 : (5 / 12 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h2 : (7 / 12 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · refine (re_strandPath_lensArcs 0 h1 h2 u).trans ?_
    ring
  · exact im_strandPath_lensArcs 0 h1 h2 u

/-- The second piece of the loop of the bigon of the lens runs up the line `re z = 1 / 2` from
the real axis to the height `3 / 4`. -/
theorem lensLoop_right (u : unitInterval) :
    ((lensArc 0).arc u).re = 1 / 2 ∧ ((lensArc 0).arc u).im = 3 / 4 * u := by
  have h : (7 / 12 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e : (lensArc 0).arc u = linePath (lensArcs.curve (.inl (0 : Fin 2)) (7 / 12))
      (lensArcs.curve (.inl (1 : Fin 2)) (7 / 12)) u := rfl
  rw [e, re_linePath, im_linePath, re_curve_lensArcs 0 h, re_curve_lensArcs 1 h,
    im_curve_lensArcs 0 h, im_curve_lensArcs 1 h]
  constructor
  · ring
  · change (0 : ℝ) + u * (1 - (6 * (7 / 12) - 3) ^ 2 - 0) = _
    ring

/-- The third piece of the loop of the bigon of the lens runs back along the parabola from the
point above `1 / 2` to the point above `-1 / 2`. -/
theorem lensLoop_cap (u : unitInterval) :
    (lensArcs.strandPath (lensSeg 1).comp (lensArc 0).snd (lensArc 1).fst u).re = 1 / 2 - u ∧
      (lensArcs.strandPath (lensSeg 1).comp (lensArc 0).snd (lensArc 1).fst u).im =
        1 - (1 / 2 - u) ^ 2 := by
  have h1 : (7 / 12 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h2 : (5 / 12 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · refine (re_strandPath_lensArcs 1 h1 h2 u).trans ?_
    ring
  · refine (im_strandPath_lensArcs 1 h1 h2 u).trans ?_
    change 1 - (6 * (7 / 12 + (u : ℝ) * (5 / 12 - 7 / 12)) - 3) ^ 2 = _
    ring

/-- The fourth piece of the loop of the bigon of the lens runs down the line `re z = -1 / 2`
from the height `3 / 4` to the real axis. -/
theorem lensLoop_left (u : unitInterval) :
    ((lensArc 1).arc u).re = -1 / 2 ∧ ((lensArc 1).arc u).im = 3 / 4 * (1 - u) := by
  have h : (5 / 12 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e : (lensArc 1).arc u = linePath (lensArcs.curve (.inl (1 : Fin 2)) (5 / 12))
      (lensArcs.curve (.inl (0 : Fin 2)) (5 / 12)) u := rfl
  rw [e, re_linePath, im_linePath, re_curve_lensArcs 1 h, re_curve_lensArcs 0 h,
    im_curve_lensArcs 1 h, im_curve_lensArcs 0 h]
  constructor
  · ring
  · change 1 - (6 * (5 / 12) - 3) ^ 2 + (u : ℝ) * (0 - (1 - (6 * (5 / 12) - 3) ^ 2)) = _
    ring

/-- The loop of the bigon of the lens has no double point, except that it ends where it
starts. -/
theorem lensLoop_simple {s t : unitInterval} (h : lensLoop s = lensLoop t) :
    s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  have hval : ∀ {u v : unitInterval}, (u : ℝ) = v → u = v := fun h ↦ Subtype.ext h
  have hp : Function.Injective ((lensArcs.strandPath (lensSeg 0).comp (lensArc 1).snd
      (lensArc 0).fst).trans (lensArc 0).arc) := by
    refine injective_trans _ _ (fun u v huv ↦ hval ?_) (fun u v huv ↦ hval ?_) fun u v huv ↦ ?_
    · have h1 := congrArg Complex.re huv
      rw [(lensLoop_base u).1, (lensLoop_base v).1] at h1
      linarith
    · have h1 := congrArg Complex.im huv
      rw [(lensLoop_right u).2, (lensLoop_right v).2] at h1
      linarith
    · have h1 := congrArg Complex.re huv
      have h2 := congrArg Complex.im huv
      rw [(lensLoop_base u).1, (lensLoop_right v).1] at h1
      rw [(lensLoop_base u).2, (lensLoop_right v).2] at h2
      exact ⟨hval (by rw [Set.Icc.coe_one]; linarith), hval (by rw [Set.Icc.coe_zero]; linarith)⟩
  have hq : Function.Injective ((lensArcs.strandPath (lensSeg 1).comp (lensArc 0).snd
      (lensArc 1).fst).trans (lensArc 1).arc) := by
    refine injective_trans _ _ (fun u v huv ↦ hval ?_) (fun u v huv ↦ hval ?_) fun u v huv ↦ ?_
    · have h1 := congrArg Complex.re huv
      rw [(lensLoop_cap u).1, (lensLoop_cap v).1] at h1
      linarith
    · have h1 := congrArg Complex.im huv
      rw [(lensLoop_left u).2, (lensLoop_left v).2] at h1
      linarith
    · have h1 := congrArg Complex.re huv
      have h2 := congrArg Complex.im huv
      rw [(lensLoop_cap u).1, (lensLoop_left v).1] at h1
      rw [(lensLoop_cap u).2, (lensLoop_left v).2] at h2
      have hu : (u : ℝ) = 1 := by linarith
      rw [hu] at h2
      exact ⟨hval (by rw [Set.Icc.coe_one]; exact hu),
        hval (by rw [Set.Icc.coe_zero]; linarith)⟩
  refine trans_simple _ _ hp hq (fun a b hab ↦ ?_) h
  rcases exists_trans_eq (lensArcs.strandPath (lensSeg 0).comp (lensArc 1).snd (lensArc 0).fst)
      (lensArc 0).arc a with ⟨u, hu, ea⟩ | ⟨u, hu, ea⟩ <;>
    rcases exists_trans_eq (lensArcs.strandPath (lensSeg 1).comp (lensArc 0).snd
      (lensArc 1).fst) (lensArc 1).arc b with ⟨v, hv, eb⟩ | ⟨v, hv, eb⟩ <;>
    replace hab := ea.symm.trans (hab.trans eb)
  · have h2 := congrArg Complex.im hab
    rw [(lensLoop_base u).2, (lensLoop_cap v).2] at h2
    nlinarith [v.2.1, v.2.2]
  · have h1 := congrArg Complex.re hab
    have h2 := congrArg Complex.im hab
    rw [(lensLoop_base u).1, (lensLoop_left v).1] at h1
    rw [(lensLoop_base u).2, (lensLoop_left v).2] at h2
    exact .inr ⟨hval (by rw [Set.Icc.coe_zero]; linarith),
      hval (by rw [Set.Icc.coe_one]; linarith)⟩
  · have h1 := congrArg Complex.re hab
    have h2 := congrArg Complex.im hab
    rw [(lensLoop_right u).1, (lensLoop_cap v).1] at h1
    rw [(lensLoop_right u).2, (lensLoop_cap v).2] at h2
    have hv0 : (v : ℝ) = 0 := by linarith
    rw [hv0] at h2
    exact .inl ⟨hval (by rw [Set.Icc.coe_one]; linarith),
      hval (by rw [Set.Icc.coe_zero]; linarith)⟩
  · have h1 := congrArg Complex.re hab
    rw [(lensLoop_right u).1, (lensLoop_left v).1] at h1
    norm_num at h1

/-! ### The region bounded by the loop -/

/-- The part of the lens between the lines `re z = -1 / 2` and `re z = 1 / 2`: the points above
the real axis and below the parabola `y = 1 - x ^ 2` between these two lines. -/
def lensBody : Set ℂ := {z | |z.re| ≤ 1 / 2 ∧ 0 ≤ z.im ∧ z.im ≤ 1 - z.re ^ 2}

/-- The region `CurveDiagram.lensBody` is convex. -/
theorem convex_lensBody : Convex ℝ lensBody := by
  intro z hz w hw a b ha hb hab
  obtain ⟨hz1, hz2, hz3⟩ := hz
  obtain ⟨hw1, hw2, hw3⟩ := hw
  obtain rfl : b = 1 - a := by linarith
  have hre : (a • z + (1 - a) • w).re = a * z.re + (1 - a) * w.re := by simp
  have him : (a • z + (1 - a) • w).im = a * z.im + (1 - a) * w.im := by simp
  have h1 := mul_le_mul_of_nonneg_left hz3 ha
  have h2 := mul_le_mul_of_nonneg_left hw3 hb
  have h3 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (z.re - w.re))
  rw [abs_le] at hz1 hw1
  refine ⟨?_, ?_, ?_⟩
  · rw [hre, abs_le]
    constructor <;> nlinarith [hz1.1, hz1.2, hw1.1, hw1.2]
  · rw [him]
    exact add_nonneg (mul_nonneg ha hz2) (mul_nonneg hb hw2)
  · rw [hre, him]
    nlinarith [h1, h2, h3]

/-- The region `CurveDiagram.lensBody` is compact. -/
theorem isCompact_lensBody : IsCompact lensBody := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz ↦ ?_)
  · have h1 : IsClosed {z : ℂ | |z.re| ≤ 1 / 2} :=
      isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const
    have h2 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h3 : IsClosed {z : ℂ | z.im ≤ 1 - z.re ^ 2} :=
      isClosed_le Complex.continuous_im (continuous_const.sub (Complex.continuous_re.pow 2))
    exact h1.inter (h2.inter h3)
  · rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    have h3 : z.im ≤ 1 := hz.2.2.trans (by nlinarith [sq_nonneg z.re])
    rw [abs_of_nonneg hz.2.1]
    linarith [hz.1]

/-- The interior of the region `CurveDiagram.lensBody`. -/
theorem interior_lensBody :
    interior lensBody = {z | |z.re| < 1 / 2 ∧ 0 < z.im ∧ z.im < 1 - z.re ^ 2} := by
  have hopen : IsOpen {z : ℂ | |z.re| < 1 / 2 ∧ 0 < z.im ∧ z.im < 1 - z.re ^ 2} := by
    have h1 : IsOpen {z : ℂ | |z.re| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
    have h2 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h3 : IsOpen {z : ℂ | z.im < 1 - z.re ^ 2} :=
      isOpen_lt Complex.continuous_im (continuous_const.sub (Complex.continuous_re.pow 2))
    exact h1.inter (h2.inter h3)
  refine Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal (fun z hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hopen)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  have key : ∀ w : ℂ, ‖w‖ = ε / 2 → z + w ∈ lensBody := fun w hw ↦ hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hw]
    linarith)
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h1 := (key _ hn).1
  have h2 := (key _ ((norm_neg _).trans hn)).1
  have h3 := (key (((ε / 2 : ℝ) : ℂ) * Complex.I) (by
    rw [norm_mul, Complex.norm_I, mul_one, hn])).2.2
  have h4 := (key (-(((ε / 2 : ℝ) : ℂ) * Complex.I)) (by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, hn])).2.1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_im, mul_zero,
    mul_one, add_zero, sub_self] at h1 h2 h3 h4
  rw [abs_le] at h1 h2
  refine ⟨abs_lt.2 ⟨by linarith [h2.1], by linarith [h1.2]⟩, by linarith, by linarith⟩

/-- The region `CurveDiagram.lensBody` has interior points. -/
theorem nonempty_interior_lensBody : (interior lensBody).Nonempty := by
  refine ⟨Complex.I / 2, ?_⟩
  rw [interior_lensBody]
  have hre : (Complex.I / 2).re = 0 := by simp
  have him : (Complex.I / 2).im = 1 / 2 := by simp
  change |(Complex.I / 2).re| < 1 / 2 ∧ 0 < (Complex.I / 2).im ∧
    (Complex.I / 2).im < 1 - (Complex.I / 2).re ^ 2
  rw [hre, him]
  norm_num

/-- The frontier of the region `CurveDiagram.lensBody`: a piece of the real axis, two vertical
segments and a piece of the parabola. -/
theorem frontier_lensBody :
    frontier lensBody =
      {z | z ∈ lensBody ∧ (|z.re| = 1 / 2 ∨ z.im = 0 ∨ z.im = 1 - z.re ^ 2)} := by
  rw [frontier, isCompact_lensBody.isClosed.closure_eq, interior_lensBody]
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz, ?_⟩
    by_contra hc
    rw [not_or, not_or] at hc
    exact hn ⟨lt_of_le_of_ne hz.1 hc.1, lt_of_le_of_ne hz.2.1 (Ne.symm hc.2.1),
      lt_of_le_of_ne hz.2.2 hc.2.2⟩
  · rintro ⟨hz, h | h | h⟩
    · exact ⟨hz, fun hn ↦ hn.1.ne h⟩
    · exact ⟨hz, fun hn ↦ hn.2.1.ne' h⟩
    · exact ⟨hz, fun hn ↦ hn.2.2.ne h⟩

/-- The region `CurveDiagram.lensBody` contains no marked point of the lens. -/
theorem notMem_marks_of_mem_lensBody {z : ℂ} (hz : z ∈ lensBody) :
    z ∉ ({3, -3, 3 - 8 * Complex.I, -3 - 8 * Complex.I} : Finset ℂ) := by
  intro hP
  have hre : z.re = 3 ∨ z.re = -3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with e | e | e | e <;> rw [e] <;> simp
  have h1 := abs_le.1 hz.1
  rcases hre with e | e <;> rw [e] at h1 <;> norm_num at h1

/-- The loop of the bigon of the lens is made of its four pieces. -/
theorem range_lensLoop_eq :
    range lensLoop =
      (range (lensArcs.strandPath (lensSeg 0).comp (lensArc 1).snd (lensArc 0).fst) ∪
        range (lensArc 0).arc) ∪
      (range (lensArcs.strandPath (lensSeg 1).comp (lensArc 0).snd (lensArc 1).fst) ∪
        range (lensArc 1).arc) := by
  rw [← Path.trans_range, ← Path.trans_range]
  exact Path.trans_range _ _

/-- The loop of the bigon of the lens runs round the frontier of the region
`CurveDiagram.lensBody`. -/
theorem range_lensLoop : range lensLoop = frontier lensBody := by
  rw [range_lensLoop_eq, frontier_lensBody]
  ext z
  constructor
  · rintro ((⟨u, rfl⟩ | ⟨u, rfl⟩) | (⟨u, rfl⟩ | ⟨u, rfl⟩))
    · obtain ⟨h1, h2⟩ := lensLoop_base u
      refine ⟨⟨?_, ?_, ?_⟩, .inr (.inl h2)⟩
      · rw [h1, abs_le]
        constructor <;> linarith [u.2.1, u.2.2]
      · rw [h2]
      · rw [h1, h2]
        nlinarith [u.2.1, u.2.2]
    · obtain ⟨h1, h2⟩ := lensLoop_right u
      refine ⟨⟨?_, ?_, ?_⟩, .inl ?_⟩
      · rw [h1, abs_of_pos (by norm_num)]
      · rw [h2]
        linarith [u.2.1]
      · rw [h1, h2]
        linarith [u.2.2]
      · rw [h1, abs_of_pos (by norm_num)]
    · obtain ⟨h1, h2⟩ := lensLoop_cap u
      refine ⟨⟨?_, ?_, ?_⟩, .inr (.inr ?_)⟩
      · rw [h1, abs_le]
        constructor <;> linarith [u.2.1, u.2.2]
      · rw [h2]
        nlinarith [u.2.1, u.2.2]
      · rw [h1, h2]
      · rw [h1, h2]
    · obtain ⟨h1, h2⟩ := lensLoop_left u
      refine ⟨⟨?_, ?_, ?_⟩, .inl ?_⟩
      · rw [h1]
        norm_num [abs_of_neg]
      · rw [h2]
        linarith [u.2.2]
      · rw [h1, h2]
        linarith [u.2.1]
      · rw [h1]
        norm_num [abs_of_neg]
  · rintro ⟨⟨h1, h2, h3⟩, h | h | h⟩
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 h with e | e
      · rw [e] at h3
        refine .inl (.inr ⟨⟨4 / 3 * z.im, by linarith, by linarith⟩, ?_⟩)
        obtain ⟨e1, e2⟩ := lensLoop_right ⟨4 / 3 * z.im, by linarith, by linarith⟩
        exact Complex.ext (e1.trans e.symm) (e2.trans (by
          change 3 / 4 * (4 / 3 * z.im) = z.im
          ring))
      · rw [e] at h3
        refine .inr (.inr ⟨⟨1 - 4 / 3 * z.im, by linarith, by linarith⟩, ?_⟩)
        obtain ⟨e1, e2⟩ := lensLoop_left ⟨1 - 4 / 3 * z.im, by linarith, by linarith⟩
        exact Complex.ext (e1.trans (by rw [e]; norm_num)) (e2.trans (by
          change 3 / 4 * (1 - (1 - 4 / 3 * z.im)) = z.im
          ring))
    · rw [abs_le] at h1
      refine .inl (.inl ⟨⟨z.re + 1 / 2, by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩)
      obtain ⟨e1, e2⟩ := lensLoop_base ⟨z.re + 1 / 2, by linarith [h1.1], by linarith [h1.2]⟩
      exact Complex.ext (e1.trans (by
        change z.re + 1 / 2 - 1 / 2 = z.re
        ring)) (e2.trans h.symm)
    · rw [abs_le] at h1
      refine .inr (.inl ⟨⟨1 / 2 - z.re, by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩)
      obtain ⟨e1, e2⟩ := lensLoop_cap ⟨1 / 2 - z.re, by linarith [h1.2], by linarith [h1.1]⟩
      exact Complex.ext (e1.trans (by
        change 1 / 2 - (1 / 2 - z.re) = z.re
        ring)) (e2.trans (by
        change 1 - (1 / 2 - (1 / 2 - z.re)) ^ 2 = z.im
        rw [h]
        ring))

end CurveDiagram
