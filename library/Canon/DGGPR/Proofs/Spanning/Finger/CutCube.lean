/-
The drawing of a pushed down finger, cut at the top face.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Legs
import Canon.Lemmas.RibbonGraph.CutRibbon

/-!
# The cut drawing

In the column of a pushed down finger the shift lowers the legs of the arch.  The part of the
ribbon below height `1` is left out, and the two legs then end at two points of the top face.

## Main definitions

* `DGGPR.Finger.Column.cube`: space in the column.
* `DGGPR.Finger.Column.shift`: the shift in the cube.
* `DGGPR.Finger.Column.newTop`: the points of the top face after the cut.

## Main results

* `DGGPR.Finger.Column.exists_cutDiagram`: the cut drawing and its figure.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold
open CGP (planeEuclid)

noncomputable section

universe v u

namespace DGGPR.Finger.Column

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S : DecoratedSurface C} {W : BordismB R.surface S.surface} {σ : Site S}
  {T : CobordismGraph (S := R) (S' := S) W} (col : Column σ T)

/-- Space in the column. -/
def cube : E3 → ℝ × ℝ × ℝ :=
  windowMap col.center col.width col.height

theorem strictAnti_height : StrictAnti col.height :=
  strictAnti_of_deriv_neg col.deriv_height_neg

theorem height_lt_one {u : ℝ} (hu : 0 < u) : col.height u < 1 :=
  col.height_zero ▸ col.strictAnti_height hu

theorem injective_cube : Function.Injective col.cube :=
  injective_windowMap col.strictAnti_height.injective

theorem isLocalDiffeomorph_cube : IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ col.cube := by
  refine fun p => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun q => (contDiff_windowMap col.contDiff_height).contMDiff.contMDiffAt) ?_
  rw [cube, mfderiv_eq_fderiv]
  have h := injective_fderiv_windowMap (c := col.center) col.width_pos col.contDiff_height
    (p := p) (col.deriv_height_neg _).ne
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
    (fderiv ℝ (windowMap col.center col.width col.height) p : E3 →ₗ[ℝ] ℝ × ℝ × ℝ))
    (by simp)).1 h⟩

/-- The column lies over the open square, and above height `0` in the open cube. -/
theorem cube_mem_openCube {p : E3} (hp : 0 < p 2) : col.cube p ∈ openCube :=
  ⟨col.mem_openSquare (planePart p), col.height_pos _, col.height_lt_one hp⟩

/-- No end of the drawing is in the column below height `5`. -/
theorem face_ne {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (if top then T.top else T.bottom).pts) {p : E3} (hp : p 2 < 5) :
    (a.1.1, a.1.2, level top) ≠ col.cube p := by
  intro h
  obtain ⟨⟨r, e⟩, -, he⟩ := T.diagram.boundary_covered top a ha
  obtain ⟨-, b, hb, -, hs⟩ := col.strand_mem r (level e) (by cases e <;> simp [level]) p hp
    (he.trans h)
  have h1 := col.time_mem b hb
  rw [← hs] at h1
  cases e <;> simp [level] at h1

/-- The sign with which the parameter of the ribbon grows along the arch. -/
def sign : ℝ :=
  outward (T.diagram.graph.dir col.ribbon)

/-- The parameter of the ribbon, increasing along the arch. -/
def along (x : ℝ) : ℝ :=
  col.time (col.sign * x)

theorem sign_mul_sign : col.sign * col.sign = 1 :=
  outward_mul_outward _

theorem strictMono_along : StrictMono col.along := by
  refine strictMono_of_deriv_pos fun x => ?_
  have h : HasDerivAt col.along (deriv col.time (col.sign * x) * col.sign) x := by
    have := ((col.contDiff_time.differentiable (by simp) _).hasDerivAt).comp x
      ((hasDerivAt_id x).const_mul col.sign)
    show HasDerivAt (fun x => col.time (col.sign * x)) _ x
    exact this.congr_deriv (by rw [mul_one]; rfl)
  rw [h.deriv, mul_comm]
  exact col.outward_mul_deriv_time_pos _

theorem continuous_along : Continuous col.along :=
  col.contDiff_time.continuous.comp (continuous_const.mul continuous_id)

theorem along_sign_mul (b : ℝ) : col.along (col.sign * b) = col.time b := by
  rw [along, ← mul_assoc, col.sign_mul_sign, one_mul]

/-- The parameter at the foot of the leg `top`. -/
def cut (top : Bool) : ℝ :=
  col.time (outward top * √(1 / 2))

/-- The parameters of the part that is left out. -/
theorem time_mem_iff {b : ℝ} :
    (col.time b ∈ Ioo (col.cut !T.diagram.graph.dir col.ribbon)
        (col.cut (T.diagram.graph.dir col.ribbon)) ↔ b ^ 2 < 1 / 2) ∧
      (col.time b ∈ Icc (col.cut !T.diagram.graph.dir col.ribbon)
        (col.cut (T.diagram.graph.dir col.ribbon)) ↔ b ^ 2 ≤ 1 / 2) := by
  have h0 : col.cut (!T.diagram.graph.dir col.ribbon) = col.along (-√(1 / 2)) := by
    cases h : T.diagram.graph.dir col.ribbon <;> simp [cut, along, sign, h, outward]
  have h1 : col.cut (T.diagram.graph.dir col.ribbon) = col.along √(1 / 2) := rfl
  have hr := Real.sqrt_nonneg (1 / 2 : ℝ)
  have hb : (col.sign * b) ^ 2 = b ^ 2 := by
    rw [mul_pow, sq col.sign, col.sign_mul_sign, one_mul]
  have hr2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  refine ⟨?_, ?_⟩
  · rw [h0, h1, ← col.along_sign_mul b, mem_Ioo, col.strictMono_along.lt_iff_lt,
      col.strictMono_along.lt_iff_lt, ← hb]
    conv_rhs => rw [← hr2]
    rw [sq_lt_sq, abs_of_nonneg hr, abs_lt]
  · rw [h0, h1, ← col.along_sign_mul b, mem_Icc, col.strictMono_along.le_iff_le,
      col.strictMono_along.le_iff_le, ← hb]
    conv_rhs => rw [← hr2]
    rw [sq_le_sq, abs_of_nonneg hr, abs_le]

/-- The part that is left out is the arch up to height `1`. -/
theorem exists_of_mem_Icc {u : ℝ}
    (hu : u ∈ Icc (col.cut !T.diagram.graph.dir col.ribbon)
      (col.cut (T.diagram.graph.dir col.ribbon))) :
    ∃ b : ℝ, b ^ 2 ≤ 1 / 2 ∧ col.time b = u := by
  have h0 : col.cut (!T.diagram.graph.dir col.ribbon) = col.along (-√(1 / 2)) := by
    cases h : T.diagram.graph.dir col.ribbon <;> simp [cut, along, sign, h, outward]
  rw [h0, show col.cut (T.diagram.graph.dir col.ribbon) = col.along √(1 / 2) from rfl] at hu
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc
    (by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]) col.continuous_along.continuousOn hu
  refine ⟨col.sign * x, ?_, rfl⟩
  rw [mul_pow, sq col.sign, col.sign_mul_sign, one_mul,
    ← Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num), sq_le_sq,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact abs_le.2 hx

/-- About the foot of a leg the parameters are those of the leg. -/
theorem eventually_time_eq (top : Bool) :
    ∀ᶠ u in 𝓝 (col.cut top), ∃ b ∈ legRange top, b ^ 2 < 19 / 25 ∧ col.time b = u := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_legRange top).inter (isOpen_Iio.preimage (continuous_pow 2))) _
    ⟨legParam_level_mem top, show (outward top * √(1 / 2)) ^ 2 < 19 / 25 by
      rw [mul_pow, sq (outward top), outward_mul_outward, one_mul, Real.sq_sqrt (by norm_num)]
      norm_num⟩
  set x₀ := col.sign * (outward top * √(1 / 2))
  have hx₀ : col.along x₀ = col.cut top := col.along_sign_mul _
  filter_upwards [Ioo_mem_nhds
    (show col.along (x₀ - δ) < col.cut top from hx₀ ▸ col.strictMono_along (by linarith))
    (show col.cut top < col.along (x₀ + δ) from hx₀ ▸ col.strictMono_along (by linarith))] with u hu
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo (by linarith) col.continuous_along.continuousOn hu
  suffices h : col.sign * x ∈ Metric.ball (outward top * √(1 / 2)) δ from
    ⟨_, (hball h).1, (hball h).2, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have e : col.sign * x - outward top * √(1 / 2) = col.sign * (x - x₀) := by
    simp only [x₀, mul_sub, ← mul_assoc, col.sign_mul_sign, one_mul]
  rw [e, abs_mul, show |col.sign| = 1 from abs_outward _, one_mul, abs_lt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem exists_shift :
    ∃ Φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), o.Preserves o Φ) ∧
      (∀ p, Φ (col.cube p) = col.cube (legShift p)) ∧
      ∀ z ∉ col.cube '' legSupport, Φ z = z :=
  Manifold.exists_diffeomorph_extend_ball col.isLocalDiffeomorph_cube col.injective_cube legShift
    isCompact_legSupport fun _ h => legShift_of_notMem h

/-- The shift in the cube. -/
def shift : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
  col.exists_shift.choose

theorem preserves_shift
    (o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) : o.Preserves o col.shift :=
  col.exists_shift.choose_spec.1 o

theorem shift_cube (p : E3) : col.shift (col.cube p) = col.cube (legShift p) :=
  col.exists_shift.choose_spec.2.1 p

theorem shift_of_notMem {z : ℝ × ℝ × ℝ} (hz : z ∉ col.cube '' legSupport) : col.shift z = z :=
  col.exists_shift.choose_spec.2.2 z hz

theorem shift_symm_cube (p : E3) : col.shift.symm (col.cube p) = col.cube (legShift.symm p) := by
  conv_lhs => rw [← legShift.apply_symm_apply p, ← col.shift_cube, col.shift.symm_apply_apply]

theorem shift_symm_of_notMem {z : ℝ × ℝ × ℝ} (hz : z ∉ col.cube '' legSupport) :
    col.shift.symm z = z := by
  conv_lhs => rw [← col.shift_of_notMem hz, col.shift.symm_apply_apply]

theorem isClosed_cube_legSupport : IsClosed (col.cube '' legSupport) :=
  (isCompact_legSupport.image col.isLocalDiffeomorph_cube.contMDiff.continuous).isClosed

/-- The shift is the identity near a point off its support. -/
theorem shift_eventuallyEq_id {z : ℝ × ℝ × ℝ} (hz : z ∉ col.cube '' legSupport) :
    col.shift =ᶠ[𝓝 z] id :=
  eventually_of_mem (col.isClosed_cube_legSupport.isOpen_compl.mem_nhds hz) fun _ h =>
    col.shift_of_notMem h

/-- The shifted point of the arch on a leg, with the shifted direction across. -/
theorem shift_arch {top : Bool} {b : ℝ} (hb : b ∈ legRange top) :
    col.shift (col.cube (arch b)) = col.cube !₂[0, outward top, lower (arch b 2)] ∧
      fderiv ℝ col.shift (col.cube (arch b)) (fderiv ℝ col.cube (arch b) acrossDir) =
        fderiv ℝ col.cube !₂[0, outward top, lower (arch b 2)] acrossDir := by
  have hS : legShift (arch b) = !₂[0, outward top, lower (arch b 2)] := by
    rw [arch_of_mem_legRange hb, legShift_leg]
    simp
  refine ⟨by rw [col.shift_cube, hS], ?_⟩
  have hnear : arch b ∈ nearLeg top := by
    rw [arch_of_mem_legRange hb]
    exact leg_mem_nearLeg top _
  have hcd : Differentiable ℝ col.cube :=
    (contDiff_windowMap col.contDiff_height).differentiable (by simp)
  have e : (⇑col.shift ∘ col.cube) = col.cube ∘ ⇑legShift := funext col.shift_cube
  have h := congrArg (fun f => fderiv ℝ f (arch b) acrossDir) e
  rw [fderiv_comp (arch b) (col.shift.contMDiff.contDiff.differentiable (by simp) _) (hcd _),
    fderiv_comp (arch b) (hcd _) (legShift.contDiff.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    fderiv_legShift_acrossDir hnear, hS] at h
  exact h

/-- The position in the square of a lowered leg. -/
def newPosition (top : Bool) : ℝ × ℝ :=
  (col.center.1 + squash col.width (Site.legFoot top) 0,
    col.center.2 + squash col.width (Site.legFoot top) 1)

/-- The framing in the square of a lowered leg. -/
def newFraming (top : Bool) : ℝ × ℝ :=
  (fderiv ℝ (squash col.width) (Site.legFoot top) (EuclideanSpace.single 0 1) 0,
    fderiv ℝ (squash col.width) (Site.legFoot top) (EuclideanSpace.single 0 1) 1)

/-- The new point of the top face under a leg. -/
def newEnd (top : Bool) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  (col.newPosition top, col.newFraming top, σ.spot.colour, !top)

theorem cube_leg (top : Bool) (u : ℝ) :
    col.cube !₂[0, outward top, u] =
        ((col.newPosition top).1, (col.newPosition top).2, col.height u) ∧
      fderiv ℝ col.cube !₂[0, outward top, u] acrossDir =
        ((col.newFraming top).1, (col.newFraming top).2, 0) := by
  refine ⟨?_, ?_⟩
  · simp [cube, windowMap, newPosition, Site.planePart_leg]
  · rw [cube, fderiv_windowMap col.contDiff_height, planePart_acrossDir, Site.planePart_leg]
    simp [newFraming, acrossDir]

theorem face_newEnd (top : Bool) :
    ((col.newEnd top).1.1, (col.newEnd top).1.2, level true) = col.cube !₂[0, outward top, 0] := by
  rw [(col.cube_leg top 0).1, col.height_zero]
  rfl

theorem newPosition_injective {a b : Bool} (h : col.newPosition a = col.newPosition b) : a = b := by
  simp only [newPosition, Prod.mk.injEq, add_right_inj] at h
  have h' := congrArg (fun v : E2 => v 1) (injective_squash col.width
    (show squash col.width (Site.legFoot a) = squash col.width (Site.legFoot b) by
      ext i
      fin_cases i
      exacts [h.1, h.2]))
  simp [Site.legFoot] at h'
  cases a <;> cases b <;> first | rfl | (simp [outward] at h'; norm_num at h')

theorem position_ne_newPosition {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ T.top.pts)
    (top : Bool) : a.1 ≠ col.newPosition top := fun h =>
  col.face_ne (top := true) ha (p := !₂[0, outward top, 0])
    (by simp only [Matrix.cons_val]; norm_num)
    ((congrArg (fun q : ℝ × ℝ => (q.1, q.2, level true)) h).trans (col.face_newEnd top))

/-- The points of the top face after the cut. -/
def newTop : Boundary C where
  pts := insert (col.newEnd !T.diagram.graph.dir col.ribbon)
    (insert (col.newEnd (T.diagram.graph.dir col.ribbon)) T.top.pts)
  finite := (T.top.finite.insert _).insert _
  mem_openSquare := by
    rintro _ (rfl | rfl | ha)
    exacts [col.mem_openSquare _, col.mem_openSquare _, T.top.mem_openSquare _ ha]
  framing_ne_zero := by
    have h : ∀ top, col.newFraming top ≠ 0 := fun top h => by
      refine one_ne_zero ((PiLp.single_eq_zero_iff 2 (0 : Fin 2)).1
        (injective_fderiv_squash col.width_pos (Site.legFoot top) ?_))
      rw [map_zero]
      simp only [newFraming, Prod.mk_eq_zero] at h
      ext i
      fin_cases i
      exacts [h.1, h.2]
    rintro _ (rfl | rfl | ha)
    exacts [h _, h _, T.top.framing_ne_zero _ ha]
  position_injective := by
    rintro _ (rfl | rfl | ha) _ (rfl | rfl | hb) h
    · rfl
    · exact absurd (col.newPosition_injective h) (by simp)
    · exact absurd h.symm (col.position_ne_newPosition hb _)
    · exact absurd (col.newPosition_injective h) (by simp)
    · rfl
    · exact absurd h.symm (col.position_ne_newPosition hb _)
    · exact absurd h (col.position_ne_newPosition ha _)
    · exact absurd h (col.position_ne_newPosition ha _)
    · exact T.top.position_injective _ ha _ hb h

theorem mem_newTop {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ col.newTop.pts ↔ (∃ top, a = col.newEnd top) ∨ a ∈ T.top.pts := by
  show a ∈ insert _ (insert _ T.top.pts) ↔ _
  simp only [mem_insert_iff]
  cases T.diagram.graph.dir col.ribbon <;>
    simp only [Bool.not_true, Bool.not_false, Bool.exists_bool, ← or_assoc, or_comm]

/-- No coupon comes into the support of the shift. -/
theorem plaque_notMem (c : Fin T.diagram.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    T.diagram.plaque c q ∉ col.cube '' legSupport := fun ⟨p, hp, e⟩ =>
  col.plaque_ne c q hq p ((height_le_of_mem_legSupport hp).trans_lt (by norm_num)) e.symm

/-- No end of the drawing is in the support of the shift. -/
theorem face_notMem {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (if top then T.top else T.bottom).pts) :
    ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ) ∉ col.cube '' legSupport := fun ⟨_, hp, e⟩ =>
  col.face_ne ha ((height_le_of_mem_legSupport hp).trans_lt (by norm_num)) e.symm

/-- A point of a ribbon in the support of the shift is a point of the arch. -/
theorem exists_arch_of_mem {r : Fin T.diagram.graph.ribbons} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hm : T.diagram.strand r u ∈ col.cube '' legSupport) :
    r = col.ribbon ∧ ∃ b : ℝ, b ^ 2 < 19 / 25 ∧ arch b ∈ legSupport ∧ u = col.time b ∧
      T.diagram.strand r u = col.cube (arch b) := by
  obtain ⟨p, hp, e⟩ := hm
  obtain ⟨hr, b, hb, rfl, hs⟩ := col.strand_mem r u hu p
    ((height_le_of_mem_legSupport hp).trans_lt (by norm_num)) e.symm
  exact ⟨hr, b, hb, hp, hs, e.symm⟩

/-- **The cut drawing.** -/
theorem exists_cutDiagram :
    ∃ D' : Diagram T.bottom col.newTop, D'.figure = Figure.map col.shift
      ({w ∈ T.diagram.figure.1 | w.1 ∉ T.diagram.strand col.ribbon ''
          Ioo (col.cut !T.diagram.graph.dir col.ribbon) (col.cut (T.diagram.graph.dir col.ribbon))},
        T.diagram.figure.2) := by
  have hsq : ∀ top, (outward top * √(1 / 2)) ^ 2 < 19 / 25 := fun top => by
    rw [mul_pow, sq (outward top), outward_mul_outward, one_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  -- the lowered legs at their feet
  have hfoot : ∀ top, col.shift (T.diagram.strand col.ribbon (col.cut top)) =
        ((col.newEnd top).1.1, (col.newEnd top).1.2, 1) ∧
      fderiv ℝ col.shift (T.diagram.strand col.ribbon (col.cut top))
          (T.diagram.framing col.ribbon (col.cut top)) =
        ((col.newEnd top).2.1.1, (col.newEnd top).2.1.2, 0) := fun top => by
    obtain ⟨h1, h2⟩ := col.strand_time _ (hsq top)
    obtain ⟨k1, k2⟩ := col.shift_arch (legParam_level_mem top)
    have e : arch (outward top * √(1 / 2)) 2 = 1 := by rw [arch_foot]; simp
    rw [e, lower_one] at k1 k2
    refine ⟨?_, ?_⟩
    · rw [cut, h1]
      exact k1.trans ((col.face_newEnd top).symm)
    · rw [cut, h1, h2]
      exact k2.trans (col.cube_leg top 0).2
  have hline : ∀ top, ∀ᶠ u in 𝓝 (col.cut top),
      (col.shift (T.diagram.strand col.ribbon u)).1 = (col.newEnd top).1.1 ∧
      (col.shift (T.diagram.strand col.ribbon u)).2.1 = (col.newEnd top).1.2 ∧
      fderiv ℝ col.shift (T.diagram.strand col.ribbon u) (T.diagram.framing col.ribbon u) =
        ((col.newEnd top).2.1.1, (col.newEnd top).2.1.2, 0) := fun top => by
    filter_upwards [col.eventually_time_eq top] with u ⟨b, hb, hb', hu⟩
    obtain ⟨h1, h2⟩ := col.strand_time b hb'
    obtain ⟨k1, k2⟩ := col.shift_arch hb
    subst hu
    rw [h1, h2]
    exact ⟨congrArg Prod.fst (k1.trans (col.cube_leg top _).1),
      congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) (k1.trans (col.cube_leg top _).1),
      k2.trans (col.cube_leg top _).2⟩
  have hlt : col.cut (!T.diagram.graph.dir col.ribbon) <
      col.cut (T.diagram.graph.dir col.ribbon) := by
    have h := (col.time_mem_iff (b := 0)).1.2 (by norm_num)
    exact h.1.trans h.2
  refine T.diagram.exists_cutRibbon col.ribbon (col.time_mem _ (hsq _)).1 hlt (col.time_mem _ (hsq _)).2
    col.shift.contMDiff.contDiff col.shift.injective
    (fun x => by
      have h := ((col.shift.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
      rwa [← mfderiv_eq_fderiv])
    (fun c q hq => col.shift_eventuallyEq_id (col.plaque_notMem c hq))
    (fun top a ha => col.shift_eventuallyEq_id (col.face_notMem ha)) (fun r u hu hcube hout => ?_)
    rfl col.colour_ribbon (by simp [newEnd]) (hfoot _).1 (hfoot _).2 (hline _) col.colour_ribbon
    (by simp [newEnd]) (hfoot _).1 (hfoot _).2 (hline _)
  by_cases hm : T.diagram.strand r u ∈ col.cube '' legSupport
  · obtain ⟨rfl, b, hb, -, rfl, he⟩ := col.exists_arch_of_mem hu hm
    have hb' : 1 / 2 < b ^ 2 := not_le.1 fun h => hout ⟨_, (col.time_mem_iff (b := b)).2.2 h, rfl⟩
    obtain ⟨top, htop⟩ := exists_leg hb'.le hb
    rw [he, (col.shift_arch htop).1]
    refine col.cube_mem_openCube ?_
    simpa [lower_one] using strictMono_lower ((one_lt_arch_height_iff b).2 hb')
  · rwa [col.shift_of_notMem hm]

end DGGPR.Finger.Column

end
