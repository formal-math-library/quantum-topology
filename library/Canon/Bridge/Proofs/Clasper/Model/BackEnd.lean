/-
The map from the star chart of a leaf or disk-leaf back to its box model.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackNode

/-!
# From the star chart back to the box of a leaf or disk-leaf

The position across and the height over the plane of the hairpin are settled into `(-2, 2)`, the
position along the slot runs into the arm.  For a leaf the plane is first pushed away from the
vertical axis, so that the closed disc of radius `1/2` is left free.

## Main results

* `Clasper.ModelBridge.endBack_mem`, `leafBack_mem`, `injective_endBack`, `injOn_leafBack`
* `Clasper.ModelBridge.posDerivAt_endBack`, `posDerivAt_holePush`
* `Clasper.ModelBridge.endBack_axis`: the axis of a disk-leaf stays where it is.
* `Clasper.ModelBridge.halfBack_arm`, `endBack_arm`: the values on an arm.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent slab)
open Canon.ClaspModel (clamp clamp_props)

/-! ### Leaves and disk-leaves -/

/-- The position across and the height over the plane of the hairpin. -/
def endSolve (q : V) : V :=
  !₂[q 0, q 1 / breadth, (100 * q 2 - armRise .diskLeaf (q 0) (q 1 / breadth)) / 3]

/-- The coordinates of the box, with the position along the slot run into the arm. -/
def endSettle (p : V) : V :=
  !₂[axisRun (p 0) (p 0), settle (p 1 + slotStep (p 0) * p 2), settle (p 2)]

/-- The map back to the box of a disk-leaf, over a point `(u, v, h)`. -/
def endBack (q : V) : V := endSettle (endSolve q)

theorem exists_hasDerivAt_endRun (s : ℝ) : ∃ d, 0 < d ∧ HasDerivAt (fun s => axisRun s s) d s := by
  obtain ⟨a, ha, had⟩ := exists_hasDerivAt_settle s
  obtain ⟨b, hb, hbd⟩ := exists_hasDerivAt_armRun s
  exact exists_hasDerivAt_mix (f := settle) (g := armRun) (by norm_num : (79 / 50 : ℝ) < 17 / 10)
    had ha hbd hb fun h => ((abs_lt.1 (abs_settle_lt s)).2.le.trans (two_lt_armRun h.1.le).le)

theorem contDiff_endSolve : ContDiff ℝ ∞ endSolve := by
  have hy : ContDiff ℝ ∞ fun q : V => q 1 / breadth := (contDiff_coord 1).div_const _
  have hr : ContDiff ℝ ∞ fun q : V => armRise .diskLeaf (q 0) (q 1 / breadth) := by
    simpa only [Function.comp_def] using
      (contDiff_armRise .diskLeaf).comp ((contDiff_coord 0).prodMk hy)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_coord 0
  · exact hy
  · exact ((contDiff_const.mul (contDiff_coord 2)).sub hr).div_const 3

theorem contDiff_endSettle : ContDiff ℝ ∞ endSettle := by
  have ht : ContDiff ℝ ∞ fun p : V => slotStep (p 0) :=
    (contDiff_step : ContDiff ℝ ∞ slotStep).comp (contDiff_coord 0)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact ((contDiff_const.sub ht).mul (contDiff_settle.comp (contDiff_coord 0))).add
      (ht.mul (contDiff_armRun.comp (contDiff_coord 0)))
  · exact contDiff_settle.comp ((contDiff_coord 1).add (ht.mul (contDiff_coord 2)))
  · exact contDiff_settle.comp (contDiff_coord 2)

theorem contDiff_endBack : ContDiff ℝ ∞ endBack := contDiff_endSettle.comp contDiff_endSolve

theorem injective_endBack : Injective endBack := by
  have h1 : Injective endSolve := by
    intro p q h
    have h0 := congrArg (fun r : V => r 0) h
    have h1 := congrArg (fun r : V => r 1) h
    have h2 := congrArg (fun r : V => r 2) h
    simp [endSolve] at h0 h1 h2
    have e1 : p 1 = q 1 := (div_left_inj' (by norm_num [breadth])).1 h1
    rw [h0, e1, sub_left_inj] at h2
    ext i
    fin_cases i
    · exact h0
    · exact e1
    · exact mul_left_cancel₀ (by norm_num) h2
  have h2 : Injective endSettle := by
    intro p q h
    have h0 := congrArg (fun r : V => r 0) h
    have h1 := congrArg (fun r : V => r 1) h
    have h2 := congrArg (fun r : V => r 2) h
    simp [endSettle] at h0 h1 h2
    have e0 := (strictMono_of_exists_hasDerivAt exists_hasDerivAt_endRun).injective h0
    have e2 := strictMono_settle.injective h2
    have e1 := strictMono_settle.injective h1
    rw [e0, e2, add_left_inj] at e1
    ext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  exact h2.comp h1

theorem posDerivAt_endBack (q : V) : PosDerivAt endBack q := by
  refine PosDerivAt.comp (g := endSettle) (f := endSolve) ?_ ?_
  · generalize endSolve q = p
    refine .of_triangular (contDiff_endSettle.differentiable (by simp) p) (Equiv.swap 1 2)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j <;> simp [endSettle, Equiv.swap_apply_def] at hij ⊢
    · fin_cases i
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_endRun (p 0)
        exact ⟨d, hd, by simpa [endSettle] using
          HasDerivAt.comp_const_add (p 0) 0 (f := fun s => axisRun s s) (by rwa [add_zero])⟩
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_settle (p 1 + slotStep (p 0) * p 2)
        refine ⟨d, hd, ?_⟩
        have h' := HasDerivAt.comp_const_add (p 1 + slotStep (p 0) * p 2) 0 (f := settle)
          (f' := d) (by rwa [add_zero])
        refine h'.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp [endSettle]
        ring_nf
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_settle (p 2)
        refine ⟨d, hd, ?_⟩
        have h' := HasDerivAt.comp_const_add (p 2) 0 (f := settle) (f' := d) (by rwa [add_zero])
        simpa [endSettle] using h'
  · refine .of_triangular (contDiff_endSolve.differentiable (by simp) q) (Equiv.refl _)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j <;> simp [endSolve] at hij ⊢
    · fin_cases i
      · exact ⟨1, one_pos, by simpa [endSolve] using (hasDerivAt_id (0 : ℝ)).const_add (q 0)⟩
      · exact ⟨1 / breadth, by norm_num [breadth], by
          simpa [endSolve] using ((hasDerivAt_id (0 : ℝ)).const_add (q 1)).div_const breadth⟩
      · refine ⟨100 / 3, by norm_num, ?_⟩
        simpa [endSolve, mul_add, add_sub_right_comm] using
          ((((hasDerivAt_id (0 : ℝ)).const_add (q 2)).const_mul 100).sub_const
            (armRise .diskLeaf (q 0) (q 1 / breadth))).div_const 3

theorem endBack_bounds {q : V} (h : q 0 < 103 / 50) :
    -2 < endBack q 0 ∧ endBack q 0 < 6 ∧ |endBack q 1| < 2 ∧ |endBack q 2| < 2 := by
  refine ⟨?_, ?_, by simpa [endBack, endSettle] using abs_settle_lt _,
    by simpa [endBack, endSettle] using abs_settle_lt _⟩ <;>
    simp only [endBack, endSettle, endSolve]
  · simpa using (axisRun_bounds (u := q 0) (s := q 0)).2.2.1
  · simpa using (axisRun_bounds (u := q 0) (s := q 0)).2.2.2 h

theorem endBack_mem {q : V} (h : q 0 < 103 / 50) : endBack q ∈ slab := by
  obtain ⟨a, b, c, d⟩ := endBack_bounds h
  exact ⟨⟨by linarith, b.le⟩, abs_le.1 c.le, abs_le.1 d.le⟩

/-- Off the axis the first two coordinates do not both vanish. -/
theorem endBack_axis (q : V) : endBack q 0 = 0 ∧ endBack q 1 = 0 ↔ q 0 = 0 ∧ q 1 = 0 := by
  have hs : settle 0 = 0 := settle_eq_self (by norm_num)
  have hz : ∀ x, settle x = 0 → x = 0 := fun x h => strictMono_settle.injective (h.trans hs.symm)
  have e0 : endBack q 0 = axisRun (q 0) (q 0) := by simp [endBack, endSettle, endSolve]
  have r0 : axisRun 0 0 = 0 := by rw [axisRun_bounds.1 (by norm_num), hs]
  have i0 : endBack q 0 = 0 ↔ q 0 = 0 := by
    rw [e0]
    exact ⟨fun h => (strictMono_of_exists_hasDerivAt exists_hasDerivAt_endRun).injective
      (h.trans r0.symm), fun h => by rw [h, r0]⟩
  rw [i0]
  refine and_congr_right fun h0 => ?_
  have t0 : slotStep 0 = 0 := slotStep_eq_zero (by norm_num)
  simp [endBack, endSettle, endSolve, h0, t0]
  refine ⟨fun h => ?_, fun h => by simp [h, hs]⟩
  have := hz _ h
  simpa [breadth] using this

/-! ### The hole of a leaf -/

/-- The square of the distance from the axis of a leaf, across the slot in units of `breadth`. -/
def holeDist (q : V) : ℝ := q 0 ^ 2 + (q 1 / breadth) ^ 2

/-- The square of the new distance. -/
def holeLift : ℝ → ℝ := mix (11 / 20) (16 / 25) (fun s => 1 / 4 + s / 2) id

/-- The factor of the push. -/
def holeFactor (s : ℝ) : ℝ := √(holeLift s / s)

/-- The push of the plane away from the axis of a leaf. -/
def holePush (q : V) : V :=
  !₂[holeFactor (holeDist q) * q 0, holeFactor (holeDist q) * q 1, q 2]

theorem exists_hasDerivAt_holeLift (s : ℝ) : ∃ d, 0 < d ∧ HasDerivAt holeLift d s :=
  exists_hasDerivAt_mix (by norm_num) (((hasDerivAt_id s).div_const 2).const_add _) (by norm_num)
    (hasDerivAt_id s) one_pos fun h => by
      show 1 / 4 + s / 2 ≤ s
      linarith [h.1]

theorem quarter_lt_holeLift {s : ℝ} (h : 0 < s) : 1 / 4 < holeLift s := by
  have e : holeLift 0 = 1 / 4 := by rw [holeLift, mix_eq_left (by norm_num) (by norm_num)]; norm_num
  exact e ▸ strictMono_of_exists_hasDerivAt exists_hasDerivAt_holeLift h

theorem holeFactor_sq {s : ℝ} (h : 0 < s) : holeFactor s ^ 2 * s = holeLift s := by
  rw [holeFactor, Real.sq_sqrt (div_nonneg (by linarith [quarter_lt_holeLift h]) h.le),
    div_mul_cancel₀ _ h.ne']

theorem holeFactor_pos {s : ℝ} (h : 0 < s) : 0 < holeFactor s :=
  Real.sqrt_pos.2 (div_pos (by linarith [quarter_lt_holeLift h]) h)

theorem contDiffAt_holeFactor {s : ℝ} (h : 0 < s) : ContDiffAt ℝ ∞ holeFactor s := by
  have hl : ContDiff ℝ ∞ holeLift :=
    contDiff_mix (contDiff_const.add (contDiff_id.div_const _)) contDiff_id
  exact (hl.contDiffAt.div contDiffAt_id h.ne').sqrt
    (div_pos (by linarith [quarter_lt_holeLift h]) h).ne'

theorem holeDist_holePush {q : V} (h : 0 < holeDist q) :
    holeDist (holePush q) = holeLift (holeDist q) := by
  rw [← holeFactor_sq h]
  simp [holePush, holeDist, mul_pow, mul_div_assoc]
  ring

/-- Far from the axis the push does nothing. -/
theorem holePush_eq_self {q : V} (h : 16 / 25 ≤ holeDist q) : holePush q = q := by
  have e : holeFactor (holeDist q) = 1 := by
    rw [holeFactor, holeLift, mix_eq_right (by norm_num) h]
    simp [show holeDist q ≠ 0 by linarith]
  ext i
  fin_cases i <;> simp [holePush, e]

theorem injOn_holePush : InjOn holePush {q | 0 < holeDist q} := by
  intro p (hp : 0 < holeDist p) q (hq : 0 < holeDist q) h
  have hs : holeDist p = holeDist q :=
    (strictMono_of_exists_hasDerivAt exists_hasDerivAt_holeLift).injective
      (by rw [← holeDist_holePush hp, ← holeDist_holePush hq, h])
  have hk := (holeFactor_pos hp).ne'
  have h0 := congrArg (fun r : V => r 0) h
  have h1 := congrArg (fun r : V => r 1) h
  have h2 := congrArg (fun r : V => r 2) h
  simp [holePush, ← hs, hk] at h0 h1 h2
  ext i
  fin_cases i <;> assumption

theorem contDiffAt_holePush {q : V} (h : 0 < holeDist q) : ContDiffAt ℝ ∞ holePush q := by
  have hd : ContDiff ℝ ∞ holeDist :=
    ((contDiff_coord 0).pow 2).add (((contDiff_coord 1).div_const _).pow 2)
  have hk : ContDiffAt ℝ ∞ (fun p => holeFactor (holeDist p)) q :=
    (contDiffAt_holeFactor h).comp q hd.contDiffAt
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact hk.mul (contDiff_coord 0).contDiffAt
  · exact hk.mul (contDiff_coord 1).contDiffAt
  · exact (contDiff_coord 2).contDiffAt

theorem posDerivAt_holePush {q : V} (h : 0 < holeDist q) : PosDerivAt holePush q := by
  set S := holeDist q with hS
  set k := holeFactor S
  obtain ⟨k', hk'⟩ : ∃ k', HasDerivAt holeFactor k' S :=
    ⟨_, ((contDiffAt_holeFactor h).differentiableAt (by simp)).hasDerivAt⟩
  obtain ⟨m, hm, hm'⟩ := exists_hasDerivAt_holeLift S
  have hdet : k * (k + 2 * S * k') = m := by
    have h2 : HasDerivAt (fun s => holeFactor s ^ 2 * s) (2 * k * k' * S + k ^ 2) S :=
      ((hk'.pow 2).mul (hasDerivAt_id S)).congr_deriv (by simp [k])
    have e : (fun s => holeFactor s ^ 2 * s) =ᶠ[𝓝 S] holeLift := by
      filter_upwards [lt_mem_nhds h] with s hs using holeFactor_sq hs
    rw [hm'.unique (h2.congr_of_eventuallyEq e.symm)]
    ring
  have hd := ((contDiffAt_holePush h).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, hd, ?_⟩
  have hline : ∀ i j : Fin 3, HasDerivAt (fun t : ℝ => holePush (q + t • unit j) i)
      (fderiv ℝ holePush q (unit j) i) 0 := by
    intro i j
    have hg' : HasFDerivAt holePush (fderiv ℝ holePush q) (q + (0 : ℝ) • unit j) := by simpa
        using hd
    have hl : HasDerivAt (fun t : ℝ => q + t • unit j) (unit j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unit j)).const_add q
    exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hg'.comp_hasDerivAt 0 hl)
  -- along a line through `q`
  have hc : ∀ j i : Fin 3, HasDerivAt (fun t : ℝ => (q + t • unit j) i) (unit j i) 0 := fun j
      i => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (unit j i) |>.const_add (q i)
  have hS' : ∀ j, HasDerivAt (fun t : ℝ => holeFactor (holeDist (q + t • unit j)))
      (k' * (2 * q 0 * unit j 0 + 2 * (q 1 / breadth) * (unit j 1 / breadth))) 0 := fun j => by
    have h2 := ((hc j 0).pow 2).add (((hc j 1).div_const breadth).pow 2)
    refine HasDerivAt.comp (h₂ := holeFactor) 0 (by simpa using hk') (h2.congr_deriv ?_)
    simp
  have v : ∀ j, fderiv ℝ holePush q (unit j) 0 =
        k' * (2 * q 0 * unit j 0 + 2 * (q 1 / breadth) * (unit j 1 / breadth)) * q 0 +
          k * unit j 0 ∧
      fderiv ℝ holePush q (unit j) 1 =
        k' * (2 * q 0 * unit j 0 + 2 * (q 1 / breadth) * (unit j 1 / breadth)) * q 1 +
          k * unit j 1 ∧
      fderiv ℝ holePush q (unit j) 2 = unit j 2 := fun j =>
    ⟨(hline 0 j).unique (((hS' j).mul (hc j 0)).congr_deriv (by simp [k, hS])),
      (hline 1 j).unique (((hS' j).mul (hc j 1)).congr_deriv (by simp [k, hS])),
      (hline 2 j).unique (hc j 2)⟩
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, v]
  have hb : breadth ≠ 0 := by norm_num [breadth]
  refine sub_pos.1 (hm.trans_eq ?_)
  rw [← hdet, hS, holeDist]
  field_simp
  ring

/-- The map back to the box of a leaf. -/
def leafBack (q : V) : V := endBack (holePush q)

theorem holePush_zero_lt {q : V} (hd : 0 < holeDist q) (h : q 0 < 103 / 50) :
    holePush q 0 < 103 / 50 := by
  rcases le_or_gt (16 / 25) (holeDist q) with hs | hs
  · rwa [holePush_eq_self hs]
  · have hM : holeLift (holeDist q) < 16 / 25 := by
      have e : holeLift (16 / 25) = 16 / 25 := mix_eq_right (by norm_num) le_rfl
      exact e ▸ strictMono_of_exists_hasDerivAt exists_hasDerivAt_holeLift hs
    rw [← holeDist_holePush hd, holeDist] at hM
    nlinarith [sq_nonneg (holePush q 1 / breadth), sq_nonneg (holePush q 0 - 1)]

/-- Off the axis the map lands outside the hole. -/
theorem leafBack_mem {q : V} (hd : 0 < holeDist q) (h : q 0 < 103 / 50) :
    leafBack q ∈ Constituent.leaf.region := by
  refine ⟨endBack_mem (holePush_zero_lt hd h), ?_⟩
  show 1 / 4 ≤ endBack (holePush q) 0 ^ 2 + endBack (holePush q) 1 ^ 2
  set p := holePush q
  have hp : 1 / 4 < holeDist p := by rw [holeDist_holePush hd]; exact quarter_lt_holeLift hd
  rcases le_or_gt (p 0) (79 / 50) with hu | hu
  · have t0 := slotStep_eq_zero hu
    have e0 : endBack p 0 = settle (p 0) := by
      simp [endBack, endSettle, endSolve, axisRun, t0]
    have e1 : endBack p 1 = settle (p 1 / breadth) := by
      simp [endBack, endSettle, endSolve, t0]
    rw [e0, e1, ← sq_abs (settle (p 0)), ← sq_abs (settle (p 1 / breadth))]
    have m0 := min_le_abs_settle (p 0)
    have m1 := min_le_abs_settle (p 1 / breadth)
    rcases le_or_gt |p 0| 1 with a | a
    · rcases le_or_gt |p 1 / breadth| 1 with b | b
      · rw [min_eq_left a] at m0
        rw [min_eq_left b] at m1
        rw [holeDist, ← sq_abs (p 0), ← sq_abs (p 1 / breadth)] at hp
        nlinarith [abs_nonneg (p 0), abs_nonneg (p 1 / breadth)]
      · rw [min_eq_right b.le] at m1
        nlinarith [sq_nonneg |settle (p 0)|]
    · rw [min_eq_right a.le] at m0
      nlinarith [sq_nonneg |settle (p 1 / breadth)|]
  · have e : 1 ≤ endBack p 0 := by
      have := (strictMono_of_exists_hasDerivAt exists_hasDerivAt_endRun).monotone hu.le
      have e1 : axisRun (79 / 50) (79 / 50) = settle (79 / 50) := axisRun_bounds.1 le_rfl
      have e2 := strictMono_settle.monotone (show (1 : ℝ) ≤ 79 / 50 by norm_num)
      rw [settle_eq_self (by norm_num : |(1 : ℝ)| ≤ 1)] at e2
      simp [endBack, endSettle, endSolve]
      linarith
    nlinarith [sq_nonneg (endBack p 1)]

theorem injOn_leafBack : InjOn leafBack {q | 0 < holeDist q} := fun _ hp _ hq h =>
  injOn_holePush hp hq (injective_endBack h)

/-! ### Arms -/

/-- Over the start of the box around the band the map of an end is the arm. -/
theorem endBack_arm {k : Constituent} (hk : k ≠ .node) {q : V} (h : 17 / 10 ≤ q 0) :
    endBack q = armCoords k q := by
  have e : armRise .diskLeaf (q 0) (q 1 / breadth) = armRise k (q 0) (q 1 / breadth) := by
    simp [armRise, armLift, armSlope, hk]
  ext i
  fin_cases i <;>
    simp [endBack, endSettle, endSolve, armCoords, axisRun, slotStep_eq_one h, e]

theorem leafBack_arm {q : V} (h : 17 / 10 ≤ q 0) : leafBack q = armCoords .leaf q := by
  have hd : 16 / 25 ≤ holeDist q := by
    rw [holeDist]
    nlinarith [sq_nonneg (q 1 / breadth)]
  rw [leafBack, holePush_eq_self hd, endBack_arm (k := .leaf) (by decide) h]

/-- On the start of the first half the map of an edge is the arm, with the run `10` less. -/
theorem halfBack_arm (k : Constituent) {q : V} (h : q 0 ≤ 103 / 50) :
    halfBack k q = !₂[armCoords k q 0 - 10, armCoords k q 1, armCoords k q 2] := by
  have hx : edgeX (q 0) ≤ -7 / 2 := by
    have e : edgeU (-7 / 2) = 429 / 200 + (-7 / 2) / 200 := edgeU_eq_outer (by norm_num)
    have := strictMono_edgeX.monotone (show q 0 ≤ edgeU (-7 / 2) by rw [e]; linarith)
    rwa [edgeX_props.2.1] at this
  have l0 : tilt (edgeX (q 0)) = 0 := step_eq_zero (by norm_num) hx
  have o : ownScale (edgeX (q 0)) = breadth := by
    simp [ownScale,
      mix_eq_left (by norm_num : (-13 / 100 : ℝ) < -1 / 8)
          (by linarith : edgeX (q 0) ≤ -13 / 100), l0]
  have hc := (circScale_pos (-edgeX (q 0))).ne'
  have hb : breadth ≠ 0 := by norm_num [breadth]
  ext i
  fin_cases i
  · simp [halfBack_zero, armCoords]
  all_goals
    simp [halfBack, halfSettle, halfUnscale, halfSolve, solveHeight, gain, armCoords, l0, o]
    refine congrArg settle ?_
    field_simp

end Clasper.ModelBridge
