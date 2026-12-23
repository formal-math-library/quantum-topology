/-
The drawing in the cube of the network of the disc with one boundary field.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.DefectTQFT.FRS.Witnesses.OneFieldDisc
import Canon.DefectTQFT.FRS.Witnesses.OneFieldFilling.Straightening

/-!
# The drawing of the network of the disc with one boundary field

The plane of the disc is twisted and straightened into the plane `y = 1/2` of the cube.  The
coupon is then upward, the ribbons are flat bands, and the ribbon of the field ends vertically at
the middle of the top face.

## Main definitions

* `DefectTQFT.FRS.SpiralFilling.drawing M U f`: the drawing.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Real DefectTQFT.RoundSphere
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.SpiralFilling

open SpiralDisc (Plane arc square moduleArc fieldArc polar mid)

/-- The plane of the disc in space. -/
def planar : Plane →L[ℝ] Space :=
  (EuclideanSpace.proj (0 : Fin 2)).prod ((EuclideanSpace.proj (1 : Fin 2)).prod 0)

theorem planar_apply (v : Plane) : planar v = (v 0, v 1, 0) := rfl

theorem sqLength_planar (v : Plane) : sqLength (planar v) = ‖v‖ ^ 2 := by
  simp [sqLength, planar_apply, SpiralDisc.norm_sq_eq]

theorem planar_injective : Function.Injective planar := fun v w h => by
  simp only [planar_apply, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1

/-- A point of the plane in the cube. -/
def draw (v : Plane) : Space := cubeMap (planar v)

theorem contDiff_draw : ContDiff ℝ ∞ draw := contDiff_cubeMap.comp planar.contDiff

theorem draw_injective : Function.Injective draw := cubeMap_injective.comp planar_injective

theorem draw_middle (v : Plane) : (draw v).2.1 = 1 / 2 := cubeMap_middle _ _

theorem fderiv_draw_injective (v : Plane) : Function.Injective (fderiv ℝ draw v) := by
  have hs : Function.Injective (fderiv ℝ straight (twist (planar v))) :=
    injective_of_det3_pos _ (det3_fderiv_straight_pos _)
  have ht : Function.Injective (fderiv ℝ twist (planar v)) := by
    have h : (fderiv ℝ untwist (twist (planar v))).comp (fderiv ℝ twist (planar v)) =
        ContinuousLinearMap.id ℝ Space := by
      rw [← fderiv_comp _ (contDiff_untwist.differentiable (by simp) _)
        (contDiff_twist.differentiable (by simp) _),
        show untwist ∘ twist = id from funext untwist_twist, fderiv_id]
    exact fun a b e => by
      simpa [e] using (DFunLike.congr_fun h a).symm.trans
        ((congrArg (fderiv ℝ untwist (twist (planar v))) e).trans (DFunLike.congr_fun h b))
  have e : fderiv ℝ draw v =
      ((fderiv ℝ straight (twist (planar v))).comp (fderiv ℝ twist (planar v))).comp planar := by
    have h1 := (contDiff_twist.differentiable (by simp) (planar v)).hasFDerivAt
    have h2 := (contDiff_straight.differentiable (by simp) (twist (planar v))).hasFDerivAt
    exact ((h2.comp (planar v) h1).comp v planar.hasFDerivAt).fderiv
  rw [e]
  exact hs.comp (ht.comp planar_injective)

theorem draw_mem_openCube {v : Plane} (h : ‖v‖ < 1) : draw v ∈ openCube :=
  straight_mem_openCube (show sqLength _ < 1 by
    rw [sqLength_twist, sqLength_planar]
    nlinarith [norm_nonneg v])

/-- The differential of the drawing near the middle. -/
def drawLinear : Plane →L[ℝ] Space :=
  ((-1 / 4 : ℝ) • EuclideanSpace.proj (1 : Fin 2)).prod
    ((0 : Plane →L[ℝ] ℝ).prod ((-1 / 2 : ℝ) • EuclideanSpace.proj (0 : Fin 2)))

theorem drawLinear_apply (u : Plane) : drawLinear u = (-1 / 4 * u 1, 0, -1 / 2 * u 0) := rfl

theorem hasFDerivAt_draw {v : Plane} (h : ‖v‖ ^ 2 < 4 / 5) : HasFDerivAt draw drawLinear v := by
  have hev : draw =ᶠ[𝓝 v] fun w => ((1 / 2, 1 / 2, 1 / 2) : Space) + drawLinear w := by
    have ho : IsOpen {w : Plane | ‖w‖ ^ 2 < 4 / 5} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds h] with w hw
    rw [draw, cubeMap_of_le (by rw [sqLength_planar]; exact le_of_lt hw)]
    simp only [planar_apply, drawLinear_apply, Prod.mk_add_mk, add_zero, zero_div,
      Prod.mk.injEq, true_and]
    constructor <;> ring
  exact (drawLinear.hasFDerivAt.const_add _).congr_of_eventuallyEq hev

theorem fderiv_draw_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → Plane}
    {x : E} (hc : DifferentiableAt ℝ c x) (h : ‖c x‖ ^ 2 < 4 / 5) (v : E) :
    fderiv ℝ (fun y => draw (c y)) x v = drawLinear (fderiv ℝ c x v) := by
  show fderiv ℝ (draw ∘ c) x v = _
  rw [((hasFDerivAt_draw h).comp x hc.hasFDerivAt).fderiv]
  rfl

theorem norm_square_lt {q : ℝ × ℝ} (hq : q ∈ unitSquare) : ‖square q‖ ^ 2 < 4 / 5 := by
  rw [SpiralDisc.norm_square hq]
  nlinarith [hq.1.1, hq.1.2]

theorem contDiff_curve (r : Fin 2) : ContDiff ℝ ∞ fun s => draw (arc r s) :=
  contDiff_draw.comp (SpiralDisc.contDiff_arc r)

theorem arc_deriv_ne_zero (r : Fin 2) (s : ℝ) :
    fderiv ℝ (arc r) s 1 ≠ 0 := by
  intro h
  fin_cases r
  · change fderiv ℝ moduleArc s 1 = 0 at h
    rw [SpiralDisc.fderiv_moduleArc] at h
    have := congrArg norm h
    rw [norm_smul, SpiralDisc.norm_polar zero_le_one, norm_zero] at this
    simp at this
    linarith [pi_gt_three]
  · change fderiv ℝ fieldArc s 1 = 0 at h
    rw [SpiralDisc.fderiv_fieldArc] at h
    have h0 := congrArg (fun v : Plane => v 0 * cos (3 / 4 * s) + v 1 * sin (3 / 4 * s)) h
    simp [polar, cos_add_pi_div_two, sin_add_pi_div_two] at h0
    nlinarith [sin_sq_add_cos_sq (3 / 4 * s)]

theorem deriv_curve_middle (r : Fin 2) (s : ℝ) :
    (deriv (fun t => draw (arc r t)) s).2.1 = 0 := by
  have h := ((contDiff_curve r).differentiable (by simp) s).hasDerivAt
  have h' := hasFDerivAt_fst.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s h)
  exact h'.unique ((hasDerivAt_const s (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => draw_middle _))

theorem deriv_curve_ne_zero (r : Fin 2) (s : ℝ) :
    deriv (fun t => draw (arc r t)) s ≠ 0 := by
  show deriv (draw ∘ arc r) s ≠ 0
  rw [((contDiff_draw.differentiable (by simp) (arc r s)).hasFDerivAt.comp_hasDerivAt s
    ((SpiralDisc.contDiff_arc r).differentiable (by simp) s).hasDerivAt).deriv]
  intro h
  rw [← fderiv_apply_one_eq_deriv] at h
  exact arc_deriv_ne_zero r s (fderiv_draw_injective _ (h.trans (map_zero _).symm))

/-- The coupon is positively oriented in the plane. -/
theorem square_area_pos {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < fderiv ℝ square q (1, 0) 0 * fderiv ℝ square q (0, 1) 1 -
      fderiv ℝ square q (1, 0) 1 * fderiv ℝ square q (0, 1) 0 := by
  have hq0 := hq.1.1
  rw [(SpiralDisc.fderiv_square q).1, (SpiralDisc.fderiv_square q).2]
  simp only [PiLp.add_apply, PiLp.smul_apply, polar, cos_add_pi_div_two, sin_add_pi_div_two,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sin_sq_add_cos_sq (mid + (2 * q.2 - 1) * (1 / 4 + q.1 / 2))]

/-- Along the coupon the angle grows leftwards. -/
theorem square_leftwards {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderiv ℝ square q (0, 1) 0 < 0 := by
  have hpi := pi_gt_three
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  have hsin : 0 < sin (mid + (2 * q.2 - 1) * (1 / 4 + q.1 / 2)) :=
    sin_pos_of_pos_of_lt_pi (by rw [SpiralDisc.mid_eq]; nlinarith)
      (by rw [SpiralDisc.mid_eq]; nlinarith)
  rw [(SpiralDisc.fderiv_square q).2]
  simp only [PiLp.smul_apply, polar, cos_add_pi_div_two, smul_eq_mul, Matrix.cons_val_zero,
    one_mul, mul_neg, neg_lt_zero]
  positivity

/-- A ribbon attached to the coupon in the plane is attached to it in the cube. -/
theorem isLegAt_curve (r : Fin 2) (e top : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (heq : arc r (level e) = square (x, level top)) (a : ℝ) {β : ℝ} (hβ : 0 < β)
    (hvel : -outward e • fderiv ℝ (arc r) (level e) 1 =
      a • fderiv ℝ square (x, level top) (1, 0) +
        (β * outward top) • fderiv ℝ square (x, level top) (0, 1)) :
    IsLegAt (fun s => draw (arc r s)) (fun _ => (0, 1 / 4, 0)) (fun q => draw (square q))
      e top x := by
  have hl : ∀ b : Bool, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
  have hq : (x, level top) ∈ unitSquare := ⟨hx, hl top⟩
  have hr := norm_square_lt hq
  have hsq := fun v => fderiv_draw_comp (SpiralDisc.contDiff_square.differentiable (by simp) _) hr v
  have harc : deriv (fun s => draw (arc r s)) (level e) =
      drawLinear (fderiv ℝ (arc r) (level e) 1) := by
    rw [← fderiv_apply_one_eq_deriv]
    exact fderiv_draw_comp ((SpiralDisc.contDiff_arc r).differentiable (by simp) _)
      (by rwa [heq]) _
  refine ⟨congrArg draw heq, ⟨a, β, hβ, ?_⟩, ?_⟩
  · rw [harc, hsq, hsq]
    simpa only [map_smul, map_add] using congrArg drawLinear hvel
  · rw [hsq, hsq, drawLinear_apply, drawLinear_apply]
    simp only [det3]
    nlinarith [square_area_pos hq]

variable {C : Type u}

/-- The end of the ribbon of the field on the top face. -/
def topPoint (U : C) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool := ((1 / 2, 1 / 2), (0, 1 / 4), U, false)

/-- The one end on the top face. -/
def topEnd (U : C) : Boundary C where
  pts := {topPoint U}
  finite := finite_singleton _
  mem_openSquare := by
    rintro _ rfl
    simp only [topPoint, openSquare, mem_prod, mem_Ioo]
    norm_num
  framing_ne_zero := by
    rintro _ rfl
    simp [topPoint]
  position_injective := by
    rintro _ rfl _ rfl _
    rfl

theorem draw_fieldArc_of_small {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
    draw (fieldArc s) = (1 / 2, 1 / 2, (1 + (1 - 3 / 8 * s)) / 2) := by
  set r : ℝ := 1 - 3 / 8 * s with hr
  have hr0 : 19 / 20 ≤ r := by linarith [hs.2]
  have hsq : sqLength (planar (fieldArc s)) = r ^ 2 := by
    rw [sqLength_planar, SpiralDisc.norm_fieldArc ⟨hs.1, hs.2.trans (by norm_num)⟩]
  have hang : angle (planar (fieldArc s)) + 3 / 4 * s = 0 := by
    rw [angle_of_ge (by rw [hsq]; nlinarith), hsq, sqrt_sq (by linarith), hr]
    ring
  have ht : twist (planar (fieldArc s)) = (r, r * 0, r * 0) := by
    have hc : cos (angle (planar (fieldArc s))) = cos (3 / 4 * s) := by
      rw [eq_neg_of_add_eq_zero_left hang, cos_neg]
    have hn : sin (angle (planar (fieldArc s))) = -sin (3 / 4 * s) := by
      rw [eq_neg_of_add_eq_zero_left hang, sin_neg]
    rw [twist, turn, hc, hn]
    simp only [planar_apply, fieldArc, polar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, Prod.mk.injEq, ← hr, and_true]
    constructor
    · linear_combination r * sin_sq_add_cos_sq (3 / 4 * s)
    · ring
  rw [draw, cubeMap, ht, straight_ray hr0]
  simp [secant]

theorem draw_fieldArc_zero : draw (fieldArc 0) = (1 / 2, 1 / 2, 1) := by
  rw [draw_fieldArc_of_small ⟨le_rfl, by norm_num⟩]
  norm_num

theorem norm_arc_lt {r : Fin 2} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : r = 1 → s ≠ 0) :
    ‖arc r s‖ < 1 := by
  fin_cases r
  · exact (SpiralDisc.norm_moduleArc s).trans_lt (by norm_num)
  · show ‖fieldArc s‖ < 1
    rw [SpiralDisc.norm_fieldArc hs]
    linarith [lt_of_le_of_ne hs.1 (Ne.symm (h rfl))]

theorem isFree_graph (b : Fin SpiralDisc.graph.ribbons × Bool) :
    SpiralDisc.graph.IsFree b ↔ b = ((1 : Fin 2), false) := by
  obtain ⟨r, e⟩ := b
  constructor
  · rintro ⟨-, h⟩
    have h0 := h (0 : Fin 1)
    fin_cases r <;> cases e
    · exact absurd (by simp) (h0 true)
    · exact absurd (by simp) (h0 false)
    · rfl
    · exact absurd (by simp) (h0 false)
  · intro h
    rw [h]
    exact ⟨rfl, fun c top => by cases top <;> simp⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The drawing of the network, with the coupon coloured by `f`. -/
def drawing (V U : C) (f : V ⊗ U ⟶ V) : Diagram (Boundary.empty : Boundary C) (topEnd U) where
  graph := SpiralDisc.graph
  colouring := ⟨![V, U], fun _ => f⟩
  strand r s := draw (arc r s)
  framing _ _ := (0, 1 / 4, 0)
  plaque _ q := draw (square q)
  boundary_covered top a ha := by
    cases top
    · simp [Boundary.empty] at ha
    · obtain rfl : a = topPoint U := by simpa [topEnd] using ha
      exact ⟨((1 : Fin 2), false), (isFree_graph _).2 rfl, draw_fieldArc_zero⟩
  plaque_upward _ q hq := by
    rw [fderiv_draw_comp (SpiralDisc.contDiff_square.differentiable (by simp) _)
      (norm_square_lt hq), drawLinear_apply]
    show 0 < -1 / 2 * fderiv ℝ square q (0, 1) 0
    linarith [square_leftwards hq]
  strand_contDiff := contDiff_curve
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := contDiff_draw.comp SpiralDisc.contDiff_square
  framing_independent r s hs := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h2 : b = 0 := by
      have := congrArg (fun p : Space => p.2.1) hab
      simpa [deriv_curve_middle] using this
    subst h2
    refine ⟨?_, rfl⟩
    rw [zero_smul, add_zero] at hab
    exact (smul_eq_zero.1 hab).resolve_right (deriv_curve_ne_zero r s)
  plaque_immersion _ q hq := by
    have h : (fderiv ℝ (fun p => draw (square p)) q) =
        drawLinear.comp (fderiv ℝ square q) := ContinuousLinearMap.ext fun v =>
      fderiv_draw_comp (SpiralDisc.contDiff_square.differentiable (by simp) _)
        (norm_square_lt hq) v
    rw [h, injective_iff_map_eq_zero]
    intro v hv
    have hA := square_area_pos hq
    have e : fderiv ℝ square q v =
        v.1 • fderiv ℝ square q (1, 0) + v.2 • fderiv ℝ square q (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, drawLinear_apply, e,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.mk_eq_zero] at hv
    obtain ⟨h1, -, h0⟩ := hv
    have x1 : v.1 * (fderiv ℝ square q (1, 0) 0 * fderiv ℝ square q (0, 1) 1 -
        fderiv ℝ square q (1, 0) 1 * fderiv ℝ square q (0, 1) 0) = 0 := by
      linear_combination (-2 * fderiv ℝ square q (0, 1) 1) * h0 +
        (4 * fderiv ℝ square q (0, 1) 0) * h1
    have x2 : v.2 * (fderiv ℝ square q (1, 0) 0 * fderiv ℝ square q (0, 1) 1 -
        fderiv ℝ square q (1, 0) 1 * fderiv ℝ square q (0, 1) 0) = 0 := by
      linear_combination (-4 * fderiv ℝ square q (1, 0) 0) * h1 +
        (2 * fderiv ℝ square q (1, 0) 1) * h0
    exact Prod.ext ((mul_eq_zero.1 x1).resolve_right hA.ne')
      ((mul_eq_zero.1 x2).resolve_right hA.ne')
  annular_periodic r hr := absurd hr (by simp)
  strand_injective r r' s s' hs hs' h := by
    have h' := draw_injective h
    fin_cases r <;> fin_cases r'
    · exact ⟨rfl, Or.inl (SpiralDisc.moduleArc_injOn hs hs' h')⟩
    · change moduleArc s = fieldArc s' at h'
      have hn := congrArg norm h'
      rw [SpiralDisc.norm_moduleArc, SpiralDisc.norm_fieldArc hs'] at hn
      linarith [hs'.2]
    · change fieldArc s = moduleArc s' at h'
      have hn := congrArg norm h'
      rw [SpiralDisc.norm_moduleArc, SpiralDisc.norm_fieldArc hs] at hn
      linarith [hs.2]
    · change fieldArc s = fieldArc s' at h'
      have hn := congrArg norm h'
      rw [SpiralDisc.norm_fieldArc hs, SpiralDisc.norm_fieldArc hs'] at hn
      exact ⟨rfl, Or.inl (by linarith)⟩
  plaque_injective c c' q q' hq hq' h :=
    ⟨Subsingleton.elim (α := Fin 1) c c', SpiralDisc.square_injOn hq hq' (draw_injective h)⟩
  strand_plaque r c s q hs hq h := by
    have h' := draw_injective h
    fin_cases r
    · rcases SpiralDisc.moduleArc_eq_square hs hq h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨false, true, by simp, by simp [h1, level], by simp [h2, level]⟩
      · exact ⟨true, false, by simp, by simp [h1, level], by simp [h2, level]⟩
    · obtain ⟨h1, h2⟩ := SpiralDisc.fieldArc_eq_square hs hq h'
      exact ⟨true, false, by simp, by simp [h1, level], by simp [h2, level]⟩
  legs_attached c top := by
    have hper : ∀ θ : ℝ, polar 1 (θ + 2 * π) = polar 1 θ := fun θ => by
      simpa using SpiralDisc.polar_add_int_mul 1 θ 1
    cases top
    · refine ⟨[1 / 2, 3 / 4], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num, ?_⟩
      simp only [Bool.false_eq_true, if_false, List.forall₂_cons, List.Forall₂.nil, and_true]
      refine ⟨isLegAt_curve 0 true false (by norm_num) ?_ 0
          (β := 2 * π - 1) (by linarith [pi_gt_three]) ?_,
        isLegAt_curve 1 true false (by norm_num) ?_ (3 / 4) (β := 3 / 10) (by norm_num) ?_⟩
      · show moduleArc 1 = square (1 / 2, 0)
        rw [moduleArc, square,
          show (mid + 1 / 2 + (2 * π - 1) * 1 : ℝ) = mid - 1 / 2 + ((1 : ℤ) : ℝ) * (2 * π) by
            push_cast; ring, SpiralDisc.polar_add_int_mul]
        congr 1 <;> ring
      · show (-1 : ℝ) • fderiv ℝ moduleArc 1 1 = (0 : ℝ) • fderiv ℝ square (1 / 2, 0) (1, 0) +
          ((2 * π - 1) * -1) • fderiv ℝ square (1 / 2, 0) (0, 1)
        rw [(SpiralDisc.fderiv_square _).2, SpiralDisc.fderiv_moduleArc, zero_smul, zero_add,
          smul_smul, smul_smul,
          show mid + 1 / 2 + (2 * π - 1) * 1 + π / 2 =
            mid + (2 * (0 : ℝ) - 1) * (1 / 4 + 1 / 2 / 2) + π / 2 + 2 * π by ring, hper]
        congr 1
        ring
      · show fieldArc 1 = square (3 / 4, 0)
        rw [fieldArc, square, SpiralDisc.mid_eq]
        congr 1 <;> ring
      · show (-1 : ℝ) • fderiv ℝ fieldArc 1 1 = (3 / 4 : ℝ) • fderiv ℝ square (3 / 4, 0) (1, 0) +
          ((3 / 10) * -1 : ℝ) • fderiv ℝ square (3 / 4, 0) (0, 1)
        rw [(SpiralDisc.fderiv_square _).2, (SpiralDisc.fderiv_square _).1,
          SpiralDisc.fderiv_fieldArc, SpiralDisc.mid_eq,
          show (11 / 8 : ℝ) + (2 * 0 - 1) * (1 / 4 + 3 / 4 / 2) = 3 / 4 * 1 by norm_num]
        module
    · refine ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (by simp), by norm_num, ?_⟩
      simp only [if_true, List.forall₂_cons, List.Forall₂.nil, and_true]
      refine isLegAt_curve 0 false true (by norm_num) ?_ 0
        (β := 2 * π - 1) (by linarith [pi_gt_three]) ?_
      · show moduleArc 0 = square (1 / 2, 1)
        rw [moduleArc, square]
        congr 1 <;> ring
      · show -(-1 : ℝ) • fderiv ℝ moduleArc 0 1 = (0 : ℝ) • fderiv ℝ square (1 / 2, 1) (1, 0) +
          ((2 * π - 1) * 1) • fderiv ℝ square (1 / 2, 1) (0, 1)
        rw [(SpiralDisc.fderiv_square _).2, SpiralDisc.fderiv_moduleArc, zero_smul, zero_add,
          smul_smul, smul_smul,
          show mid + 1 / 2 + (2 * π - 1) * 0 + π / 2 =
            mid + (2 * (1 : ℝ) - 1) * (1 / 4 + 1 / 2 / 2) + π / 2 by ring]
        congr 1
        ring
  strand_mem_openCube r s hs h := by
    refine draw_mem_openCube (norm_arc_lt hs fun hr => ?_)
    subst hr
    exact h false ((isFree_graph _).2 rfl)
  plaque_mem_openCube _ q hq := draw_mem_openCube (by
    rw [SpiralDisc.norm_square hq]
    linarith [hq.1.2])
  free_end b hb := by
    obtain rfl := (isFree_graph b).1 hb
    refine ⟨true, topPoint U, rfl, rfl, rfl, draw_fieldArc_zero.trans (by simp [topPoint, level]),
      by simp [topPoint], ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show level false < 1 / 10 by simp [level]))] with s hs hs'
    have e := draw_fieldArc_of_small ⟨hs.1, le_of_lt hs'⟩
    exact ⟨congrArg Prod.fst e, congrArg (fun p : Space => p.2.1) e, rfl⟩

theorem support_drawing_subset {V U : C} {f : V ⊗ U ⟶ V} :
    (drawing V U f).support ∩ openCube ⊆ chartNhd := by
  have key : ∀ v : Plane, ‖v‖ < 1 → draw v ∈ chartNhd := fun v hv =>
    cubeMap_mem (show sqLength _ < 1 by rw [sqLength_planar]; nlinarith [norm_nonneg v])
  rintro p ⟨hp, hcube⟩
  rcases hp with hp | hp
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    refine key _ (norm_arc_lt hs fun hr h0 => ?_)
    change Fin 2 at r
    subst hr h0
    have h1 := hcube.2.2
    change (draw (fieldArc 0)).2.2 < 1 at h1
    rw [draw_fieldArc_zero] at h1
    exact lt_irrefl _ h1
  · obtain ⟨_, q, hq, rfl⟩ := mem_iUnion.1 hp
    refine key _ ?_
    rw [SpiralDisc.norm_square hq]
    linarith [hq.1.2]

end DefectTQFT.FRS.SpiralFilling

end
