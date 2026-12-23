/-
The cube of the closing bent up through the top sheet over the row.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Cofilling
import Canon.DGGPR.StateSpace.Proofs.Model.RowFigure
import Canon.Lemmas.RibbonGraph.CurveCalculus

/-!
# The bent cube of the closing

The cube of the closing goes into space flat, and then left of the abscissa `6/5` it is sheared
along the sum of the ordinate and the height, so that the middle line over a place of the row
follows the curve along which fillings with rows are bent up.  So the cube of a filling with a row
is a part of the bent cube of the closing, and past the top sheet the bent line goes straight up,
outside the handlebody.

## Main definitions

* `FieldTheoryResults.DGGPR.bendTotal`, `FieldTheoryResults.DGGPR.bendShift`: the sum of the coordinates along the
  curve of the bend, and the height at a given sum.
* `FieldTheoryResults.DGGPR.bendShear`, `FieldTheoryResults.DGGPR.closingBend`: the shear and the bent cube.
* `FieldTheoryResults.DGGPR.rowClimb`: the height in the cube of the closing of a time of the bend.

## Main results

* `FieldTheoryResults.DGGPR.det_closingBend_pos`, `FieldTheoryResults.DGGPR.injective_closingBend`.
* `FieldTheoryResults.DGGPR.rowMap_eventuallyEq_closingBend`: below the bend the fillings lie flat in
  the bent cube.
* `FieldTheoryResults.DGGPR.rowMap_curveFigureOn`: on the lines of the row they are reparametrised lines.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter Function
open DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (closeMap closingPlace cubePlace closeMap_cubePlace layer
  layer_pos notMem_solid_of_factor)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-! ### Calculus in the coordinates -/

/-- The image of an axis vector under a differential, from the derivative along the axis. -/
theorem fderiv_axis_fst {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x y z : ℝ} {v : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (x, y, z)) (h : HasDerivAt (fun t => f (t, y, z)) v x) :
    fderiv ℝ f (x, y, z) (1, 0, 0) = v := by
  have hl : HasDerivAt (fun t : ℝ => (t, y, z)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x z))
  exact (hf.hasFDerivAt.comp_hasDerivAt x hl).unique h

/-- The image of the second axis vector. -/
theorem fderiv_axis_snd {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x y z : ℝ} {v : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (x, y, z)) (h : HasDerivAt (fun t => f (x, t, z)) v y) :
    fderiv ℝ f (x, y, z) (0, 1, 0) = v := by
  have hl : HasDerivAt (fun t : ℝ => (x, t, z)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))
  exact (hf.hasFDerivAt.comp_hasDerivAt y hl).unique h

/-- The image of the third axis vector. -/
theorem fderiv_axis_thd {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x y z : ℝ} {v : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (x, y, z)) (h : HasDerivAt (fun t => f (x, y, t)) v z) :
    fderiv ℝ f (x, y, z) (0, 0, 1) = v := by
  have hl : HasDerivAt (fun t : ℝ => (x, y, t)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) z :=
    (hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))
  exact (hf.hasFDerivAt.comp_hasDerivAt z hl).unique h

/-- Two framed curves have one figure when one follows the other with positive speed, framed by
positive multiples of the framings up to multiples of the velocity. -/
theorem curveFigureOn_reparam {C : Type u} [CategoryTheory.Category.{v} C] {I : Set ℝ}
    {γ γ' ν ν' : ℝ → ℝ × ℝ × ℝ} (h : ℝ → ℝ) (σ : ℝ) (X : C)
    (hh : ∀ s ∈ I, γ s = γ' (h s) ∧ ∃ r > (0 : ℝ), deriv γ s = r • deriv γ' (h s) ∧
      ∃ a > (0 : ℝ), ∃ b : ℝ, ν s = a • ν' (h s) + b • deriv γ' (h s)) :
    curveFigureOn I γ ν σ X = curveFigureOn (h '' I) γ' ν' σ X := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    obtain ⟨h1, r, hr, h2, a, ha, b, h3⟩ := hh s hs
    refine ⟨h s, ⟨s, hs, rfl⟩, x * r, mul_pos hx hr, y * a, mul_pos hy ha, y * b + e * r, ?_⟩
    rw [h1, h2, h3]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (x * σ) • r • _ = (x * r * σ) • _
      module
    · show y • (_ + _) + e • r • _ = _
      module
  · rintro ⟨_, ⟨s, hs, rfl⟩, x, hx, y, hy, e, rfl⟩
    obtain ⟨h1, r, hr, h2, a, ha, b, h3⟩ := hh s hs
    refine ⟨s, hs, x / r, div_pos hx hr, y / a, div_pos hy ha, (e - y / a * b) / r, ?_⟩
    rw [h1, h2, h3]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (x * σ) • _ = (x / r * σ) • r • _
      match_scalars
      field_simp
    · show y • _ + e • _ = (y / a) • (_ + _) + ((e - y / a * b) / r) • r • _
      match_scalars <;> field_simp
      ring

variable (g : ℕ)

/-! ### The sum along the curve of the bend -/

/-- The sum of the two coordinates along the curve of the bend, after the stretch. -/
def bendTotal (t : ℝ) : ℝ :=
  Handlebody.bendAlong t + raiseBy g (Handlebody.bendUp (bendHeight g) t)

theorem bendUp_nonneg (t : ℝ) : 0 ≤ Handlebody.bendUp (bendHeight g) t := by
  rcases le_or_gt t (9 / 10) with h | h
  · rw [Handlebody.bendUp_of_le _ h]
  · exact mul_nonneg (bendHeight_pos g).le
      (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

theorem deriv_bendAlong_nonneg (t : ℝ) : 0 ≤ deriv Handlebody.bendAlong t := by
  rw [Handlebody.deriv_bendAlong]
  have h1 : Handlebody.bendShare t ≤ 1 := Real.smoothTransition.le_one _
  have hm : 0 ≤ (19 / 20 - t) * deriv Handlebody.bendShare t := by
    rcases le_or_gt t (19 / 20) with h | h
    · exact mul_nonneg (by linarith) (Handlebody.deriv_bendShare_nonneg t)
    · rw [Handlebody.deriv_bendShare_eq_zero (Or.inr h), mul_zero]
  linarith

theorem deriv_bendUp_nonneg (t : ℝ) : 0 ≤ deriv (Handlebody.bendUp (bendHeight g)) t := by
  rw [Handlebody.deriv_bendUp]
  refine mul_nonneg (bendHeight_pos g).le (add_nonneg (Real.smoothTransition.nonneg _) ?_)
  rcases le_or_gt (9 / 10) t with h | h
  · exact mul_nonneg (by linarith) (Handlebody.deriv_bendShare_nonneg t)
  · rw [Handlebody.deriv_bendShare_eq_zero (Or.inl h), mul_zero]

theorem contDiff_bendTotal : ContDiff ℝ ∞ (bendTotal g) :=
  Handlebody.contDiff_bendAlong.add ((contDiff_raiseBy g).comp (Handlebody.contDiff_bendUp _))

theorem hasDerivAt_bendTotal (t : ℝ) :
    HasDerivAt (bendTotal g) (deriv Handlebody.bendAlong t +
      deriv (raiseBy g) (Handlebody.bendUp (bendHeight g) t) *
        deriv (Handlebody.bendUp (bendHeight g)) t) t :=
  ((Handlebody.contDiff_bendAlong.differentiable (by simp) t).hasDerivAt).add
    (((contDiff_raiseBy g).differentiable (by simp) _).hasDerivAt.comp t
      ((Handlebody.contDiff_bendUp _).differentiable (by simp) t).hasDerivAt)

theorem bendTotal_speed_pos (t : ℝ) : 0 < deriv Handlebody.bendAlong t +
    deriv (raiseBy g) (Handlebody.bendUp (bendHeight g) t) *
      deriv (Handlebody.bendUp (bendHeight g)) t := by
  have h := Handlebody.bendSpeed_pos (bendHeight g) (bendHeight_pos g) t
  have hr := deriv_raiseBy_pos g (Handlebody.bendUp (bendHeight g) t)
  rcases (deriv_bendUp_nonneg g t).eq_or_lt with e | e
  · rw [← e] at h ⊢
    linarith
  · have := mul_pos hr e
    linarith [deriv_bendAlong_nonneg t]

theorem bendTotal_of_le {t : ℝ} (h : t ≤ 9 / 10) : bendTotal g t = 6 * t - 3 := by
  rw [bendTotal, Handlebody.bendAlong_of_le h, Handlebody.bendUp_of_le _ h,
    raiseBy_of_le g (by linarith [bendHeight_pos g]), add_zero]

theorem bendTotal_of_ge {t : ℝ} (h : 19 / 20 ≤ t) :
    bendTotal g t = 27 / 10 + raiseBy g (bendHeight g * (t - 9 / 10)) := by
  rw [bendTotal, Handlebody.bendAlong_of_ge h, Handlebody.bendUp_of_ge _ h]

theorem bendTotal_one : bendTotal g 1 = 27 / 10 + collarHeightAt g 0 := by
  rw [bendTotal_of_ge g (by norm_num),
    show bendHeight g * (1 - 9 / 10) = bendHeight g / 10 by ring, raiseBy_bendHeight]

theorem strictMono_bendTotal : StrictMono (bendTotal g) :=
  strictMono_of_deriv_pos fun t =>
    (hasDerivAt_bendTotal g t).deriv.symm ▸ bendTotal_speed_pos g t

theorem surjective_bendTotal : Surjective (bendTotal g) := by
  refine (contDiff_bendTotal g).continuous.surjective ?_ ?_
  · have hf : Tendsto (fun t => bendHeight g * (t - 9 / 10)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-(9 / 10) : ℝ) tendsto_id).const_mul_atTop
        (bendHeight_pos g)
    refine (tendsto_atTop_add_const_left _ (27 / 10 : ℝ)
      (((raiseIso g).tendsto_atTop).comp hf)).congr' ?_
    filter_upwards [eventually_ge_atTop (19 / 20 : ℝ)] with t ht
    exact (bendTotal_of_ge g ht).symm
  · have hf : Tendsto (fun t : ℝ => 6 * t - 3) atBot atBot :=
      tendsto_atBot_add_const_right _ (-3 : ℝ) (tendsto_id.const_mul_atBot (by norm_num))
    refine hf.congr' ?_
    filter_upwards [eventually_le_atBot (9 / 10 : ℝ)] with t ht
    exact (bendTotal_of_le g ht).symm

/-- The sum along the curve as an increasing bijection. -/
def bendIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (bendTotal g) (strictMono_bendTotal g) (surjective_bendTotal g)

/-- The height on the curve of the bend at a sum of the coordinates. -/
def bendShift (v : ℝ) : ℝ :=
  raiseBy g (Handlebody.bendUp (bendHeight g) ((bendIso g).symm v))

theorem contDiff_bendShift : ContDiff ℝ ∞ (bendShift g) :=
  ((contDiff_raiseBy g).comp (Handlebody.contDiff_bendUp _)).comp
    ((bendIso g).toHomeomorph.contDiff_symm_deriv (f' := fun t => deriv (bendTotal g) t)
      (fun t => by
        rw [(hasDerivAt_bendTotal g t).deriv]
        exact (bendTotal_speed_pos g t).ne')
      (fun t => ((contDiff_bendTotal g).differentiable (by simp) t).hasDerivAt)
      (contDiff_bendTotal g))

theorem bendShift_bendTotal (t : ℝ) :
    bendShift g (bendTotal g t) = raiseBy g (Handlebody.bendUp (bendHeight g) t) := by
  rw [bendShift, show (bendIso g).symm (bendTotal g t) = t from (bendIso g).symm_apply_apply t]

theorem bendShift_nonneg (v : ℝ) : 0 ≤ bendShift g v := by
  rw [← raiseBy_of_le g (z := 0) (by linarith [bendHeight_pos g])]
  exact (strictMono_raiseBy g).monotone (bendUp_nonneg g _)

theorem bendShift_of_le {v : ℝ} (h : v ≤ 12 / 5) : bendShift g v = 0 := by
  obtain ⟨t, rfl⟩ := surjective_bendTotal g v
  have ht : t ≤ 9 / 10 := (strictMono_bendTotal g).le_iff_le.1
    (h.trans_eq (by rw [bendTotal_of_le g le_rfl]; norm_num))
  rw [bendShift_bendTotal, Handlebody.bendUp_of_le _ ht,
    raiseBy_of_le g (by linarith [bendHeight_pos g])]

theorem bendShift_of_ge {v : ℝ} (h : 27 / 10 + bendHeight g / 20 ≤ v) :
    bendShift g v = v - 27 / 10 := by
  obtain ⟨t, rfl⟩ := surjective_bendTotal g v
  have ht : 19 / 20 ≤ t := (strictMono_bendTotal g).le_iff_le.1 <| by
    rw [bendTotal_of_ge g le_rfl,
      show bendHeight g * (19 / 20 - 9 / 10) = bendHeight g / 20 by ring,
      raiseBy_of_le g le_rfl]
    exact h
  rw [bendShift_bendTotal, bendTotal, Handlebody.bendAlong_of_ge ht]
  ring

theorem hasDerivAt_bendShift_bendTotal (t : ℝ) :
    deriv (bendShift g) (bendTotal g t) * (deriv Handlebody.bendAlong t +
        deriv (raiseBy g) (Handlebody.bendUp (bendHeight g) t) *
          deriv (Handlebody.bendUp (bendHeight g)) t) =
      deriv (raiseBy g) (Handlebody.bendUp (bendHeight g) t) *
        deriv (Handlebody.bendUp (bendHeight g)) t := by
  have h₁ := (((contDiff_bendShift g).differentiable (by simp) _).hasDerivAt).comp t
    (hasDerivAt_bendTotal g t)
  rw [show bendShift g ∘ bendTotal g = raiseBy g ∘ Handlebody.bendUp (bendHeight g) from
    funext (bendShift_bendTotal g)] at h₁
  exact h₁.unique (((contDiff_raiseBy g).differentiable (by simp) _).hasDerivAt.comp t
    ((Handlebody.contDiff_bendUp _).differentiable (by simp) t).hasDerivAt)

/-! ### The bent cube -/

/-- The cut-off of the bend: one up to the abscissa `1`, zero from `6/5` on. -/
def leftCut (q : ℝ) : ℝ :=
  Real.smoothTransition (6 - 5 * q)

theorem leftCut_of_le {q : ℝ} (h : q ≤ 1) : leftCut q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem leftCut_of_ge {q : ℝ} (h : 6 / 5 ≤ q) : leftCut q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem contDiff_leftCut : ContDiff ℝ ∞ leftCut :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

variable (s : Shrink)

/-- The shear that bends space up left of the holes. -/
def bendShear (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.extend p.1, p.2.1 - leftCut p.1 * bendShift g (p.2.1 + p.2.2),
    p.2.2 + leftCut p.1 * bendShift g (p.2.1 + p.2.2))

/-- **The bent cube of the closing.** -/
def closingBend (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  bendShear g s (closeMap g p)

theorem contDiff_closingBend : ContDiff ℝ ∞ (closingBend g s) := by
  have hc := DefectTQFT.HandlebodyModel.contDiff_closeMap g
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      leftCut (closeMap g p).1 * bendShift g ((closeMap g p).2.1 + (closeMap g p).2.2) :=
    (contDiff_leftCut.comp hc.fst).mul
      ((contDiff_bendShift g).comp (hc.snd.fst.add hc.snd.snd))
  exact (s.contDiff_extend.comp hc.fst).prodMk ((hc.snd.fst.sub hw).prodMk (hc.snd.snd.add hw))

theorem injective_closingBend : Injective (closingBend g s) := by
  refine Injective.comp (fun p q h => ?_) (DefectTQFT.HandlebodyModel.injective_closeMap g)
  simp only [bendShear, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : p.1 = q.1 := s.strictMono_extend.injective h1
  have e2 : p.2.1 + p.2.2 = q.2.1 + q.2.2 := by linarith
  rw [e1, e2] at h2 h3
  exact Prod.ext e1 (Prod.ext (by linarith) (by linarith))

/-- The derivative along the first axis of the cube. -/
theorem fderiv_closingBend_fst (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (closingBend g s) p (1, 0, 0) =
      (4 * (g : ℝ) + 12) • (0, -(leftCut (closeMap g p).1 *
          deriv (bendShift g) ((closeMap g p).2.1 + (closeMap g p).2.2)),
        1 + leftCut (closeMap g p).1 *
          deriv (bendShift g) ((closeMap g p).2.1 + (closeMap g p).2.2)) := by
  obtain ⟨x, y, u⟩ := p
  refine fderiv_axis_fst ((contDiff_closingBend g s).differentiable (by simp) _) ?_
  set q := (closeMap g (x, y, u)).1 with hq
  set Y := (closeMap g (x, y, u)).2.1 with hY
  set Z := (closeMap g (x, y, u)).2.2 with hZ
  have hz : HasDerivAt (fun t : ℝ => (4 * (g : ℝ) + 12) * (t - 1 / 2)) (4 * (g : ℝ) + 12) x := by
    simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul (4 * (g : ℝ) + 12)
  have ha := (((((contDiff_bendShift g).differentiable (by simp) (Y + Z)).hasDerivAt.comp x
    (hz.const_add Y))).const_mul (leftCut q))
  refine ((hasDerivAt_const x (s.extend q)).prodMk
    ((((hasDerivAt_const x Y).sub ha).prodMk (hz.add ha)))).congr_deriv ?_
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, zero_sub, Prod.mk.injEq, true_and]
  constructor <;> ring

/-- The derivative along the last axis of the cube. -/
theorem fderiv_closingBend_thd (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (closingBend g s) p (0, 0, 1) =
      (6 : ℝ) • (0, 1 - leftCut (closeMap g p).1 *
          deriv (bendShift g) ((closeMap g p).2.1 + (closeMap g p).2.2),
        leftCut (closeMap g p).1 *
          deriv (bendShift g) ((closeMap g p).2.1 + (closeMap g p).2.2)) := by
  obtain ⟨x, y, u⟩ := p
  refine fderiv_axis_thd ((contDiff_closingBend g s).differentiable (by simp) _) ?_
  set q := (closeMap g (x, y, u)).1 with hq
  set Y := (closeMap g (x, y, u)).2.1 with hY
  set Z := (closeMap g (x, y, u)).2.2 with hZ
  have hy : HasDerivAt (fun t : ℝ => 6 * (t - 3 / 40) - 3) (6 : ℝ) u := by
    simpa using (((hasDerivAt_id u).sub_const (3 / 40 : ℝ)).const_mul (6 : ℝ)).sub_const (3 : ℝ)
  have ha := (((((contDiff_bendShift g).differentiable (by simp) (Y + Z)).hasDerivAt.comp u
    (hy.add_const Z))).const_mul (leftCut q))
  refine ((hasDerivAt_const u (s.extend q)).prodMk
    (((hy.sub ha).prodMk ((hasDerivAt_const u Z).add ha)))).congr_deriv ?_
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, zero_add, Prod.mk.injEq, true_and]
  constructor <;> ring

theorem det_closingBend_pos (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (closingBend g s) p (1, 0, 0)) (fderiv ℝ (closingBend g s) p (0, 1, 0))
      (fderiv ℝ (closingBend g s) p (0, 0, 1)) := by
  rw [fderiv_closingBend_fst, fderiv_closingBend_thd]
  obtain ⟨x, y, u⟩ := p
  set d := leftCut (closeMap g (x, y, u)).1 *
    deriv (bendShift g) ((closeMap g (x, y, u)).2.1 + (closeMap g (x, y, u)).2.2)
  set Y := (closeMap g (x, y, u)).2.1 with hY
  set Z := (closeMap g (x, y, u)).2.2 with hZ
  have hq : HasDerivAt (fun t : ℝ => (3 * (g : ℝ) + 6) * (2 * t - 1) - 3 / 2)
      ((3 * (g : ℝ) + 6) * 2) y := by
    simpa using ((((hasDerivAt_id y).const_mul (2 : ℝ)).sub_const 1).const_mul
      (3 * (g : ℝ) + 6)).sub_const (3 / 2 : ℝ)
  set q := (closeMap g (x, y, u)).1
  have ha := ((contDiff_leftCut.differentiable (by simp) q).hasDerivAt.comp y hq).mul_const
    (bendShift g (Y + Z))
  have hfun : (fun t => closingBend g s (x, t, u)) = fun t : ℝ =>
      (s.extend ((3 * (g : ℝ) + 6) * (2 * t - 1) - 3 / 2),
        Y - leftCut ((3 * (g : ℝ) + 6) * (2 * t - 1) - 3 / 2) * bendShift g (Y + Z),
        Z + leftCut ((3 * (g : ℝ) + 6) * (2 * t - 1) - 3 / 2) * bendShift g (Y + Z)) :=
    funext fun t => by simp [closingBend, bendShear, closeMap, hY, hZ]
  have hs : HasDerivAt s.extend (deriv s.extend q) q :=
    (s.contDiff_extend.differentiable (by simp) q).hasDerivAt
  have hcurve : HasDerivAt (fun t => closingBend g s (x, t, u))
      (deriv s.extend q * ((3 * (g : ℝ) + 6) * 2),
        0 - deriv leftCut q * ((3 * (g : ℝ) + 6) * 2) * bendShift g (Y + Z),
        0 + deriv leftCut q * ((3 * (g : ℝ) + 6) * 2) * bendShift g (Y + Z)) y := by
    rw [hfun]
    exact (hs.comp y hq).prodMk (((hasDerivAt_const y Y).sub ha).prodMk
      ((hasDerivAt_const y Z).add ha))
  have hp := fderiv_axis_snd (f := closingBend g s) (x := x) (y := y) (z := u)
    ((contDiff_closingBend g s).differentiable (by simp) _) hcurve
  rw [hp]
  have : 0 < deriv s.extend q * ((3 * (g : ℝ) + 6) * 2) * ((4 * (g : ℝ) + 12) * 6) :=
    mul_pos (mul_pos (s.deriv_extend_pos q) (by positivity)) (by positivity)
  simp only [det3, Prod.smul_mk, smul_eq_mul, mul_zero, zero_add, zero_sub]
  nlinarith

/-! ### Off the handlebody -/

/-- A point higher than one is off the handlebody. -/
theorem notMem_solid_of_high {q : ℝ × ℝ × ℝ} (h : 1 < |q.2.2|) : q ∉ Handlebody.solid g :=
    fun hq => by
  have hp : Canon.StandardCollar.level (g + 1) / 2 ≤
      Canon.HandlebodyProfile.rounded (g + 1) (Skein.ofCoords3 q) := hq
  rw [Canon.HandlebodyProfile.rounded] at hp
  have h2 : 1 < q.2.2 ^ 2 := (one_lt_sq_iff_one_lt_abs _).2 h
  have e : Skein.ofCoords3 q 2 = q.2.2 := by simp [Skein.ofCoords3_apply]
  rw [e] at hp
  linarith [(Canon.StandardCollar.level_spec (g + 1)).1,
    DefectTQFT.HandlebodyModel.edge_le_one,
    Canon.HandlebodyProfile.profile_le_edge (g + 1) (Skein.ofCoords3 q)]

/-- Above the height of the surface over the segment for marks a point is off the handlebody. -/
theorem notMem_solid_of_above {w : ℝ × ℝ} (hw : w ∈ topRegion) {z : ℝ}
    (hz : collarHeightAt g 0 < z) : (w.1, w.2, z) ∉ Handlebody.solid g := fun hq => by
  have hp : Canon.StandardCollar.level (g + 1) / 2 ≤
      Canon.HandlebodyProfile.rounded (g + 1) (Skein.ofCoords3 (w.1, w.2, z)) := hq
  rw [Canon.HandlebodyProfile.rounded, profile_eq_edge_topRegion g hw
    (by simp [Skein.ofCoords3_apply]) (by simp [Skein.ofCoords3_apply]),
    ← Canon.DoubleModel.collarLevel_zero (g + 1)] at hp
  have h2 : collarHeightAt g 0 ^ 2 < z ^ 2 :=
    pow_lt_pow_left₀ hz (collarHeightAt_pos g 0).le two_ne_zero
  rw [collarHeightAt, Real.sq_sqrt (sub_pos.2 (collarLevel_lt_edge g 0)).le] at h2
  simp [Skein.ofCoords3_apply] at hp
  linarith

/-- Far to the left the bent cube is off the handlebody. -/
theorem closingBend_notMem_of_far {p : ℝ × ℝ × ℝ} (h : p.2.1 ≤ 1 / (3 * (g : ℝ) + 6)) :
    closingBend g s p ∉ Handlebody.solid g := by
  refine notMem_solid_of_factor g none ?_
  have hW : (0 : ℝ) < 3 * g + 6 := by positivity
  have h' : (3 * (g : ℝ) + 6) * p.2.1 ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hW).1 h
  have hg := g.cast_nonneg (α := ℝ)
  have hq : (closeMap g p).1 ≤ -(3 * g + 11 / 2) := by
    simp only [closeMap]
    linarith
  have he : s.extend (closeMap g p).1 = (closeMap g p).1 :=
    s.extend_of_le_abs (le_abs.2 (Or.inr (by linarith)))
  simp [Canon.HandlebodyProfile.factor, Skein.ofCoords3_apply, closingBend, bendShear, he]
  nlinarith [sq_nonneg ((closeMap g p).2.1 - leftCut (closeMap g p).1 *
    bendShift g ((closeMap g p).2.1 + (closeMap g p).2.2))]

/-- In front of and behind the handlebody the bent cube is off it. -/
theorem closingBend_notMem_of_deep {p : ℝ × ℝ × ℝ}
    (h : 1 < (closeMap g p).2.2 ∨
      ((closeMap g p).2.2 < -1 ∧ (closeMap g p).2.1 + (closeMap g p).2.2 ≤ 12 / 5)) :
    closingBend g s p ∉ Handlebody.solid g := by
  refine notMem_solid_of_high g ?_
  rcases h with h | ⟨h, h'⟩
  · refine lt_abs.2 (Or.inl ?_)
    have := mul_nonneg (Real.smoothTransition.nonneg (6 - 5 * (closeMap g p).1))
      (bendShift_nonneg g ((closeMap g p).2.1 + (closeMap g p).2.2))
    show 1 < (closeMap g p).2.2 + leftCut _ * _
    exact lt_of_lt_of_le h (le_add_of_nonneg_right this)
  · refine lt_abs.2 (Or.inr ?_)
    show 1 < -((closeMap g p).2.2 + leftCut _ * _)
    rw [bendShift_of_le g h', mul_zero, add_zero]
    linarith

/-- Left of the holes the bent cube is off the handlebody once it is lifted. -/
theorem closingBend_notMem_of_lifted {p : ℝ × ℝ × ℝ} (hq : (closeMap g p).1 ≤ 1)
    (hv : 4 ≤ (closeMap g p).2.1 + (closeMap g p).2.2) (hz : 0 ≤ (closeMap g p).2.2) :
    closingBend g s p ∉ Handlebody.solid g := by
  refine notMem_solid_of_high g (lt_abs.2 (Or.inl ?_))
  show 1 < (closeMap g p).2.2 + leftCut _ * _
  rw [leftCut_of_le hq, one_mul, bendShift_of_ge g (by linarith [bendHeight_le g])]
  linarith

/-- Right of the cut the bent cube is flat. -/
theorem closingBend_of_ge {p : ℝ × ℝ × ℝ} (hq : 6 / 5 ≤ (closeMap g p).1) :
    closingBend g s p = closeMap g p := by
  have : s.extend (closeMap g p).1 = (closeMap g p).1 :=
    s.extend_of_le_abs (le_abs.2 (Or.inl (by linarith)))
  simp [closingBend, bendShear, this, leftCut_of_ge hq]

/-! ### The cubes of fillings -/

/-- Below the bend the cube of a filling lies flat in the bent cube. -/
theorem rowMap_eventuallyEq_closingBend {p : ℝ × ℝ × ℝ} (hy : p.2.1 = 1 / 2) (ht : p.2.2 < 9 / 10) :
    rowMap g s =ᶠ[𝓝 p] closingBend g s ∘ closingPlace g := by
  have hh := bendHeight_pos g
  have hopen : IsOpen {r : ℝ × ℝ × ℝ | r.2.2 < 9 / 10 ∧
      -layer * (r.2.1 - 1 / 2) < bendHeight g / 20 ∧
      6 * r.2.2 - 3 + -layer * (r.2.1 - 1 / 2) < 12 / 5} := by
    simp only [Set.ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  filter_upwards [hopen.mem_nhds (show p ∈ {r : ℝ × ℝ × ℝ | _} from
    ⟨ht, by rw [hy]; simpa using by linarith, by rw [hy]; simp; linarith⟩)] with r hr
  obtain ⟨h1, h2, h3⟩ := hr
  have hU : deriv (Handlebody.bendUp (bendHeight g)) r.2.2 = 0 := by
    rw [Handlebody.deriv_bendUp, Handlebody.deriv_bendShare_eq_zero (Or.inl h1),
      Handlebody.bendShare_of_le h1.le]
    ring
  have hA : deriv Handlebody.bendAlong r.2.2 = 6 := by
    rw [Handlebody.deriv_bendAlong, Handlebody.deriv_bendShare_eq_zero (Or.inl h1),
      Handlebody.bendShare_of_le h1.le]
    ring
  have hz : rowOffset r * 6 = -layer * (r.2.1 - 1 / 2) := by
    rw [rowOffset]
    ring
  have e : closeMap g (closingPlace g r) =
      ((3 * g + 6) * r.1 - 3 / 2, 6 * r.2.2 - 3, -layer * (r.2.1 - 1 / 2)) :=
    DefectTQFT.HandlebodyModel.closeMap_closingPlace g r
  show rowMap g s r = bendShear g s (closeMap g (closingPlace g r))
  rw [e, bendShear, bendShift_of_le g h3.le]
  have hr : raiseBy g (-(layer * (r.2.1 - 1 / 2))) = -(layer * (r.2.1 - 1 / 2)) :=
    raiseBy_of_le g (by linarith)
  simp only [one_div] at hr
  simp [rowMap, bentMap, Handlebody.bendMap, hU, hA, hz, Handlebody.bendAlong_of_le h1.le,
    Handlebody.bendUp_of_le _ h1.le, hr]

/-- The height in the cube of the closing of a time of the bend. -/
def rowClimb (t : ℝ) : ℝ :=
  (bendTotal g t + 3) / 6 + 3 / 40

/-- **On a line of the row the cube of a filling is a reparametrised line of the bent cube.** -/
theorem rowMap_curveFigureOn {C : Type u} [CategoryTheory.Category.{v} C] {q : ℝ} (hq : q ≤ 1)
    (I : Set ℝ) (σ : ℝ) (X : C) :
    curveFigureOn I (fun t => rowMap g s (Handlebody.xinv g q, 1 / 2, t))
        (fun t => fderiv ℝ (rowMap g s) (Handlebody.xinv g q, 1 / 2, t) (0, -1, 0)) σ X =
      curveFigureOn (rowClimb g '' I) (fun u => closingBend g s (1 / 2, cubePlace g q, u))
        (fun u => fderiv ℝ (closingBend g s) (1 / 2, cubePlace g q, u) (1, 0, 0)) σ X := by
  refine curveFigureOn_reparam (rowClimb g) σ X fun t _ => ?_
  set A := Handlebody.bendAlong with hA
  set U := Handlebody.bendUp (bendHeight g) with hU
  set r := deriv (raiseBy g) (U t) with hr
  set P' := deriv A t + r * deriv U t with hP'
  have hP : 0 < P' := bendTotal_speed_pos g t
  set d := deriv (bendShift g) (bendTotal g t) with hd
  have hdP : d * P' = r * deriv U t := hasDerivAt_bendShift_bendTotal g t
  have hc : closeMap g (1 / 2, cubePlace g q, rowClimb g t) = (q, bendTotal g t, 0) :=
    Prod.ext (closeMap_cubePlace g _ q _) (Prod.ext
      (by simp only [closeMap, rowClimb]; ring) (by simp [closeMap]))
  have hl : ∀ t', rowMap g s (Handlebody.xinv g q, 1 / 2, t') =
      (s.extend q, A t', raiseBy g (U t')) := fun t' => by
    simp [rowMap, bentMap, Handlebody.bendMap, rowOffset, xinv_left_inverse, hA, hU]
  have hγ : deriv (fun u => closingBend g s (1 / 2, cubePlace g q, u)) (rowClimb g t) =
      (6 : ℝ) • ((0 : ℝ), 1 - d, d) := by
    have hu : HasDerivAt (fun u : ℝ => ((1 / 2 : ℝ), cubePlace g q, u))
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) (rowClimb g t) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    refine ((((contDiff_closingBend g s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      _ hu).deriv).trans ?_
    rw [fderiv_closingBend_thd, hc, leftCut_of_le hq, one_mul, add_zero, ← hd]
  refine ⟨?_, P' / 6, by positivity, ?_, ?_⟩
  · show rowMap g s _ = closingBend g s _
    rw [hl, closingBend, hc, bendShear, leftCut_of_le hq, one_mul, add_zero,
      bendShift_bendTotal]
    simp [bendTotal, hA, hU]
  · rw [show (fun t => rowMap g s (Handlebody.xinv g q, 1 / 2, t)) =
      fun t' => (s.extend q, A t', raiseBy g (U t')) from funext hl, hγ]
    have hd3 := ((hasDerivAt_const t (s.extend q)).prodMk
      ((Handlebody.contDiff_bendAlong.differentiable (by simp) t).hasDerivAt.prodMk
        (((contDiff_raiseBy g).differentiable (by simp) _).hasDerivAt.comp t
          ((Handlebody.contDiff_bendUp (bendHeight g)).differentiable (by simp) t).hasDerivAt)))
    rw [show deriv (fun t' => (s.extend q, A t', raiseBy g (U t'))) t = _ from hd3.deriv]
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and, ← hA, ← hU, ← hr]
    exact ⟨by linear_combination hdP, by linear_combination -hdP⟩
  · -- the framing across the middle plane
    set l := layer / 6 with hl'
    have hν : fderiv ℝ (rowMap g s) (Handlebody.xinv g q, 1 / 2, t) (0, -1, 0) =
        ((0 : ℝ), -(l * deriv U t), l * (r * deriv A t)) := by
      have ho : HasDerivAt (fun y : ℝ => -(layer / 6) * (y - 1 / 2)) (-l) (1 / 2) :=
        (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul (-(layer / 6))).congr_deriv
          (by simp [hl'])
      have hz : HasDerivAt (fun y : ℝ => raiseBy g (U t + -(layer / 6) * (y - 1 / 2) * deriv A t))
          (r * (-l * deriv A t)) (1 / 2) := by
        refine HasDerivAt.comp (h₂ := raiseBy g) (1 / 2) ?_
          ((ho.mul_const (deriv A t)).const_add (U t))
        rw [sub_self, mul_zero, zero_mul, add_zero]
        exact ((contDiff_raiseBy g).differentiable (by simp) _).hasDerivAt
      have h := fderiv_axis_snd (f := rowMap g s) (x := Handlebody.xinv g q) (y := 1 / 2) (z := t)
        ((contDiff_rowMap g s).differentiable (by simp) _)
        ((hasDerivAt_const (1 / 2 : ℝ)
          (s.extend ((3 * g + 6) * Handlebody.xinv g q - 3 / 2))).prodMk
          (((ho.mul_const (deriv U t)).const_sub (A t)).prodMk hz))
      rw [show ((0, -1, 0) : ℝ × ℝ × ℝ) = -((0, 1, 0) : ℝ × ℝ × ℝ) by simp, map_neg, h]
      simp [mul_left_comm]
    rw [hν, fderiv_closingBend_fst, hc, leftCut_of_le hq, one_mul, add_zero, ← hd, hγ]
    have hL : 0 < l := by rw [hl']; linarith [layer_pos]
    have hr0 : 0 < r := deriv_raiseBy_pos g _
    have hsq : 0 < deriv A t ^ 2 + deriv U t ^ 2 := by
      rcases (sq_nonneg (deriv A t)).eq_or_lt with e | e
      · have : deriv A t = 0 := by nlinarith
        have : deriv U t ≠ 0 := fun e' => by simp [hP', this, e'] at hP
        positivity
      · positivity
    set K := l * r * (deriv A t ^ 2 + deriv U t ^ 2) / P' with hK
    set G' := -(l * deriv U t) + l * (r * deriv A t) - K with hG
    refine ⟨K / (4 * g + 12), by positivity, G' / 6, ?_⟩
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, Prod.mk.injEq,
      true_and]
    have e1 : K / (4 * (g : ℝ) + 12) * (4 * g + 12) = K :=
      div_mul_cancel₀ _ (by positivity)
    have e2 : K * P' = l * r * (deriv A t ^ 2 + deriv U t ^ 2) := div_mul_cancel₀ _ hP.ne'
    have key : -(l * deriv U t) = -(K * d) + G' * (1 - d) := by
      refine mul_right_cancel₀ hP.ne' ?_
      rw [hG]
      linear_combination e2 + (-(l * deriv U t) + l * (r * deriv A t)) * hdP + (-l * r) * hP'
    constructor
    · linear_combination key - (-d) * e1
    · rw [hG] at key ⊢
      linear_combination -key - (1 + d) * e1

end FieldTheoryResults.DGGPR

end
