/-
The lens with a marked point inside, for the examples of chains that are not gons.
-/
import Canon.Lemmas.CurveDiagram.LensBigon
import Canon.Lemmas.CurveDiagram.Winding

/-!
# The punctured lens

The punctured lens is the lens `CurveDiagram.lensArcs` with one more marked point, `i / 2`,
which lies inside the lens, between its base and its cap.  The curves are those of the lens, so
that its segments, its `2`-chain, the chords that round the two corners and the loop of its
bigon serve again.  But the loop now runs once round a marked point: it is not null-homotopic in
the plane with the marked points taken out.

* `CurveDiagram.puncturedLens`: the diagram.
* `CurveDiagram.puncturedSeg`, `CurveDiagram.puncturedChain`, `CurveDiagram.puncturedArc`: the
  two segments, the `2`-chain and the arcs at its corners, those of the lens.
* `CurveDiagram.windAt_lensLoop`: the loop of the bigon of the lens winds once round `i / 2`.
* `CurveDiagram.not_exists_homotopy_lensLoop`: no homotopy from this loop to a constant loop
  avoids `i / 2`.
-/

open Set Topology Complex
open scoped Manifold

namespace CurveDiagram

/-- The real part of `i / 2`. -/
theorem re_I_div_two : (I / 2 : ℂ).re = 0 := by simp

/-- The imaginary part of `i / 2`. -/
theorem im_I_div_two : (I / 2 : ℂ).im = 1 / 2 := by simp

/-- The arcs of the lens do not pass through `i / 2`. -/
theorem lensPath_ne (c : Fin 2 ⊕ Fin 0) (s : ℝ) : lensPath c s ≠ I / 2 := by
  rcases c with j | j
  swap
  · exact j.elim0
  intro h
  have hre := congrArg re h
  have him := congrArg im h
  rw [re_lensPath, re_I_div_two] at hre
  rw [im_lensPath, hre, im_I_div_two] at him
  fin_cases j
  · change (0 : ℝ) = 1 / 2 at him
    norm_num at him
  · change (1 : ℝ) - 0 ^ 2 = 1 / 2 at him
    norm_num at him

/-- The point `i / 2` lies in neither of the closed discs of radius `1` round the crossings of
the lens. -/
theorem I_div_two_notMem_closedBall {p : ℂ} (hp : p = 1 ∨ p = -1) :
    I / 2 ∉ Metric.closedBall p 1 := by
  intro h
  have h1 : ‖I / 2 - p‖ ^ 2 ≤ 1 := by
    rw [sq_le_one_iff₀ (norm_nonneg _)]
    exact mem_closedBall_iff_norm.1 h
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  rcases hp with rfl | rfl <;> norm_num at h1

/-- The lens with a fifth marked point, `i / 2`, which lies inside the lens: the curve diagram
`CurveDiagram.lensArcs` on the plane with the four ends of its arcs and the point `i / 2`
marked. -/
noncomputable def puncturedLens :
    CurveDiagram 𝓘(ℝ, ℂ) ℂ ({I / 2, 3, -3, 3 - 8 * I, -3 - 8 * I} : Finset ℂ) :=
  { lensArcs with
    end_mem := fun i ↦ ⟨Finset.mem_insert_of_mem (lensArcs.end_mem i).1,
      Finset.mem_insert_of_mem (lensArcs.end_mem i).2⟩
    notMem := fun c s hs h ↦ by
      rw [Finset.coe_insert, ← union_singleton, ← union_assoc] at h
      rcases h with h | h
      · exact lensArcs.notMem c s hs h
      · exact lensPath_ne c s h }

/-- The two segments of the bigon of the punctured lens: the base and the cap of the lens. -/
noncomputable def puncturedSeg (i : Fin 2) : puncturedLens.WeakSegment :=
  ⟨(lensSeg i).comp, (lensSeg i).src, (lensSeg i).tgt, (lensSeg i).src_mem, (lensSeg i).tgt_mem,
    (lensSeg i).src_ne_tgt, (lensSeg i).isSegmentEnd_src, (lensSeg i).isSegmentEnd_tgt⟩

/-- No marked point of the punctured lens lies in the closed discs of radius `1` round the
crossings. -/
theorem notMem_puncturedMarks_of_mem_closedBall (i : Fin 2) {z : ℂ}
    (hz : z ∈ Metric.closedBall (lensCorner i) 1) :
    z ∉ ({I / 2, 3, -3, 3 - 8 * I, -3 - 8 * I} : Finset ℂ) := fun h ↦ by
  rcases Finset.mem_insert.1 h with e | e
  · exact I_div_two_notMem_closedBall (lensCorner_eq i) (e ▸ hz)
  · exact notMem_marks_of_mem_closedBall (lensCorner_eq i) hz e

/-- The corners of the bigon of the punctured lens, the crossings `1` and `-1`, are not
marked. -/
theorem curve_puncturedSeg_tgt_notMem (i : Fin 2) :
    puncturedLens.curve (puncturedSeg i).comp (puncturedSeg i).tgt ∉
      ({I / 2, 3, -3, 3 - 8 * I, -3 - 8 * I} : Finset ℂ) := by
  have h : puncturedLens.curve (puncturedSeg i).comp (puncturedSeg i).tgt = lensCorner i := by
    fin_cases i
    · exact curve_lensSeg_tgt 0
    · exact curve_lensSeg_tgt 1
  rw [h]
  exact notMem_puncturedMarks_of_mem_closedBall i (Metric.mem_closedBall_self zero_le_one)

/-- The bigon of the punctured lens: the base of the lens and then its cap, as a `2`-chain of
the punctured lens.  Its two corners lie at the crossings, which are not marked, so that there
is no turn to choose. -/
noncomputable def puncturedChain : puncturedLens.KChain 2 where
  seg := puncturedSeg
  loop h := absurd h two_ne_zero
  junction i := by
    fin_cases i
    · exact lensChain.junction 0
    · exact lensChain.junction 1
  turn i h := absurd h (curve_puncturedSeg_tgt_notMem i)
  isSegment := lensChain.isSegment
  disjoint := lensChain.disjoint

/-- The chords of the lens stay away from the marked points of the punctured lens. -/
theorem range_lensArc_subset (i : Fin 2) :
    range (lensArc i).arc ⊆
      (lensArc i).nhd \ ↑({I / 2, 3, -3, 3 - 8 * I, -3 - 8 * I} : Finset ℂ) := fun _ hz ↦
  ⟨((lensArc i).range_arc hz).1,
    notMem_puncturedMarks_of_mem_closedBall i ((lensArc i).range_arc hz).1⟩

/-- The discs of the chords of the lens contain no marked point of the punctured lens. -/
theorem puncturedMarks_inter_nhd_lensArc (i : Fin 2) (w : ℂ) :
    ↑({I / 2, 3, -3, 3 - 8 * I, -3 - 8 * I} : Finset ℂ) ∩ (lensArc i).nhd ⊆ {w} := fun _ hz ↦
  absurd hz.1 (notMem_puncturedMarks_of_mem_closedBall i hz.2)

/-- The arcs that round the two corners of the bigon of the punctured lens: the vertical chords
`CurveDiagram.lensArc` of the lens, whose discs, of radius `1` round the crossings, do not
contain the point `i / 2`. -/
noncomputable def puncturedArc :
    ∀ i : Fin 2, (puncturedSeg i).TurnArc (puncturedSeg (finRotate 2 i)) true false
  | 0 => .mk (lensArc 0).nhd (lensArc 0).fst (lensArc 0).snd (lensArc 0).arc
      ⟨(lensArc 0).isClosedDisc, (lensArc 0).mem_nhds, puncturedMarks_inter_nhd_lensArc 0 _,
        (lensArc 0).endpoint_eq, (lensArc 0).fst_mem, (lensArc 0).snd_mem, (lensArc 0).tail_fst,
        (lensArc 0).tail_snd, range_lensArc_subset 0⟩
  | 1 => .mk (lensArc 1).nhd (lensArc 1).fst (lensArc 1).snd (lensArc 1).arc
      ⟨(lensArc 1).isClosedDisc, (lensArc 1).mem_nhds, puncturedMarks_inter_nhd_lensArc 1 _,
        (lensArc 1).endpoint_eq, (lensArc 1).fst_mem, (lensArc 1).snd_mem, (lensArc 1).tail_fst,
        (lensArc 1).tail_snd, range_lensArc_subset 1⟩

/-! ### The loop winds round the marked point -/

/-- A concatenation of two paths that avoid a point avoids it. -/
theorem trans_ne {X : Type*} [TopologicalSpace X] {x y z w : X} {p : Path x y} {q : Path y z}
    (hp : ∀ t, p t ≠ w) (hq : ∀ t, q t ≠ w) (t : unitInterval) : (p.trans q) t ≠ w := by
  rcases exists_trans_eq p q t with ⟨u, -, e⟩ | ⟨u, -, e⟩ <;> rw [e]
  · exact hp u
  · exact hq u

/-- The base of the loop of the bigon of the lens lies below `i / 2`. -/
theorem im_lensLoop_base_lt (u : unitInterval) :
    (lensArcs.strandPath (lensSeg 0).comp (lensArc 1).snd (lensArc 0).fst u).im <
      (I / 2 : ℂ).im := by
  rw [(lensLoop_base u).2, im_I_div_two]
  norm_num

/-- The right chord of the loop of the bigon of the lens lies to the right of `i / 2`. -/
theorem re_lensLoop_right_gt (u : unitInterval) :
    (I / 2 : ℂ).re < ((lensArc 0).arc u).re := by
  rw [(lensLoop_right u).1, re_I_div_two]
  norm_num

/-- The cap of the loop of the bigon of the lens lies above `i / 2`. -/
theorem im_lensLoop_cap_gt (u : unitInterval) :
    (I / 2 : ℂ).im <
      (lensArcs.strandPath (lensSeg 1).comp (lensArc 0).snd (lensArc 1).fst u).im := by
  rw [(lensLoop_cap u).2, im_I_div_two]
  nlinarith [u.2.1, u.2.2]

/-- The left chord of the loop of the bigon of the lens lies to the left of `i / 2`. -/
theorem re_lensLoop_left_lt (u : unitInterval) :
    ((lensArc 1).arc u).re < (I / 2 : ℂ).re := by
  rw [(lensLoop_left u).1, re_I_div_two]
  norm_num

/-- The loop of the bigon of the lens does not pass through `i / 2`. -/
theorem lensLoop_ne (t : unitInterval) : lensLoop t ≠ I / 2 :=
  trans_ne (trans_ne (fun u h ↦ (im_lensLoop_base_lt u).ne (congrArg im h))
      fun u h ↦ (re_lensLoop_right_gt u).ne' (congrArg re h))
    (trans_ne (fun u h ↦ (im_lensLoop_cap_gt u).ne' (congrArg im h))
      fun u h ↦ (re_lensLoop_left_lt u).ne (congrArg re h)) t

/-- The loop of the bigon of the lens winds once round the point `i / 2`: its base, its cap
and its left chord do not meet the half-line from `i / 2` to the right, which its right chord
crosses upwards. -/
theorem windAt_lensLoop :
    Winding.windAt (I / 2) lensLoop lensLoop_ne = 2 * Real.pi * I := by
  have hA : ∀ u, lensArcs.strandPath (lensSeg 0).comp (lensArc 1).snd (lensArc 0).fst u ≠
      I / 2 := fun u h ↦ (im_lensLoop_base_lt u).ne (congrArg im h)
  have hB : ∀ u, (lensArc 0).arc u ≠ I / 2 := fun u h ↦
    (re_lensLoop_right_gt u).ne' (congrArg re h)
  have hC : ∀ u, lensArcs.strandPath (lensSeg 1).comp (lensArc 0).snd (lensArc 1).fst u ≠
      I / 2 := fun u h ↦ (im_lensLoop_cap_gt u).ne' (congrArg im h)
  have hD : ∀ u, (lensArc 1).arc u ≠ I / 2 := fun u h ↦
    (re_lensLoop_left_lt u).ne (congrArg re h)
  have h0 : ((lensArc 0).arc 0).im < (I / 2 : ℂ).im := by
    rw [(lensLoop_right 0).2, im_I_div_two]
    norm_num
  have h1 : (I / 2 : ℂ).im < ((lensArc 0).arc 1).im := by
    rw [(lensLoop_right 1).2, im_I_div_two]
    norm_num
  rw [Path.source] at h0
  rw [Path.target] at h1
  have e1 := Winding.windAt_trans (I / 2) _ _ hA hB (trans_ne hA hB)
  have e2 := Winding.windAt_trans (I / 2) _ _ hC hD (trans_ne hC hD)
  rw [Winding.windAt_eq_zero_of_im_lt _ _ _ im_lensLoop_base_lt,
    Winding.windAt_eq_of_re_gt _ _ _ re_lensLoop_right_gt h0 h1, zero_add] at e1
  rw [Winding.windAt_eq_zero_of_im_gt _ _ _ im_lensLoop_cap_gt,
    Winding.windAt_eq_zero_of_re_lt _ _ _ re_lensLoop_left_lt, add_zero] at e2
  refine (Winding.windAt_trans (I / 2) _ _ (trans_ne hA hB) (trans_ne hC hD) lensLoop_ne).trans ?_
  exact (congrArg₂ (· + ·) e1 e2).trans (add_zero _)

/-- The loop of the bigon of the lens cannot be contracted in the plane with the point `i / 2`
taken out: no homotopy from it to a constant loop avoids `i / 2`. -/
theorem not_exists_homotopy_lensLoop :
    ¬ ∃ F : Path.Homotopy lensLoop (Path.refl _), ∀ q, F q ≠ I / 2 := by
  rintro ⟨F, hF⟩
  have hx : (lensArcs.curve (lensSeg 0).comp (lensArc 1).snd).re < (I / 2 : ℂ).re := by
    have h := (lensLoop_base 0).1
    rw [Path.source] at h
    rw [h, re_I_div_two]
    norm_num
  have h := Winding.windAt_eq_of_homotopy (I / 2) F hF lensLoop_ne
    fun _ ↦ Winding.ne_of_re_lt hx
  rw [windAt_lensLoop, Winding.windAt_eq_zero_of_re_lt _ _ _ fun _ ↦ hx] at h
  simp [Real.pi_ne_zero] at h

end CurveDiagram
