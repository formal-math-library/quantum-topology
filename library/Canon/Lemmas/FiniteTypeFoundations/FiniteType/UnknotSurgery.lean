/-
Surgery on the cube along a small unknot of framing one, and of framing zero.
-/
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.RingBlowDown
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubePatch
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedBoxY
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenSolidTori
import Mathlib.Analysis.Complex.Circle

/-!
# Small unknots in the open box of the cube

The round ring, shrunk into the open box, has for each integer an open solid torus framed by it.
Turning about the axis of the ring, by an angle read off from the coordinate around the ring,
carries the punctured torus of framing one onto itself with the parallels becoming meridians and
is the identity away from the ring: the surgery gives the cube back.  With framing zero the
direction around the ring extends over the new solid torus, so the result is not the cube.

## Main definitions and results

* `FiniteTypeFoundations.unknotTube m`: the solid torus of framing `m` in the open box.
* `FiniteTypeFoundations.isSurgeryRelBoundary_unknot_one`.
* `FiniteTypeFoundations.not_isSurgeryRelBoundary_unknot_zero`.
-/

open Set Metric Topology Clasper
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

/-- The unit of the argUnit of a complex number. -/
def argUnit (c : ℂ) : Circle := Circle.exp c.arg

/-- A complex number is its norm times its direction. -/
theorem norm_mul_argUnit (c : ℂ) : (‖c‖ : ℂ) * (argUnit c : ℂ) = c := by
  rw [argUnit, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I c

/-- The argUnit of a positive multiple of a unit is the unit. -/
theorem argUnit_mul_circle {r : ℝ} (hr : 0 < r) (v : Circle) :
    argUnit ((r : ℂ) * v) = v := by
  have h := norm_mul_argUnit ((r : ℂ) * v)
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr] at h
  exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h)

/-- The argUnit is continuous off the origin. -/
theorem continuousOn_argUnit : ContinuousOn argUnit {c | c ≠ 0} := by
  refine IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2
    (ContinuousOn.congr (f := fun c : ℂ => c / (‖c‖ : ℂ)) ?_ fun c hc => ?_)
  · exact continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun c hc => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  · have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
    show (argUnit c : ℂ) = c / (‖c‖ : ℂ)
    rw [eq_div_iff hne, mul_comm, norm_mul_argUnit]

/-- The angle of the turn for the coordinate `c` about the ring. -/
def ringTurn (c : ℂ) : Circle :=
  if ‖c‖ ≤ 1 / 12 then Circle.exp (Real.arccos (12 * c.re)) * (argUnit c)⁻¹
  else if c.im ≤ 0 then Circle.exp (Real.arccos (12 * c.re)) * Circle.exp (Real.arccos (12 * c.re))
  else 1

/-- The turn is none for a coordinate beside or above the tube. -/
theorem ringTurn_eq_one {c : ℂ} (h : 1 / 12 < ‖c‖) (h' : 0 < c.im ∨ 1 ≤ |12 * c.re|) :
    ringTurn c = 1 := by
  rw [ringTurn, if_neg h.not_ge]
  split_ifs with hi
  · rcases le_abs.1 (h'.resolve_left hi.not_gt) with hr | hr
    · simp [Real.arccos_of_one_le hr]
    · rw [Real.arccos_of_le_neg_one (le_neg.1 hr), ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  · rfl

/-- The turn is continuous off the origin. -/
theorem continuousOn_ringTurn : ContinuousOn ringTurn {c | c ≠ 0} := by
  have hcont : Continuous fun c : ℂ => Circle.exp (Real.arccos (12 * c.re)) :=
    Circle.exp.continuous.comp (Real.continuous_arccos.comp (by fun_prop))
  refine ContinuousOn.if (fun c hc => ?_) ?_ ?_
  · have hn : ‖c‖ = 1 / 12 := frontier_le_subset_eq continuous_norm continuous_const hc.2
    obtain ⟨v, rfl⟩ : ∃ v : Circle, c = ((1 / 12 : ℝ) : ℂ) * v :=
      ⟨argUnit c, by rw [← hn, norm_mul_argUnit]⟩
    have hre : (12 : ℝ) * (((1 / 12 : ℝ) : ℂ) * v).re = (v : ℂ).re := by simp
    have him : (((1 / 12 : ℝ) : ℂ) * v).im = (v : ℂ).im / 12 := by simp; ring
    rw [argUnit_mul_circle (by norm_num), hre, him, circle_exp_arccos_re]
    rcases lt_trichotomy (v : ℂ).im 0 with h | h | h
    · rw [if_neg h.not_ge, if_pos (by linarith)]
    · rw [if_pos h.ge, if_pos (by linarith), mul_inv_cancel]
      refine Subtype.ext (Complex.ext ?_ ?_) <;>
        simp only [Circle.coe_mul, Circle.coe_one, Complex.mul_re, Complex.mul_im,
          Complex.one_re, Complex.one_im, h]
      · have := Circle.normSq_coe v
        rw [Complex.normSq_apply, h] at this
        linarith
      · ring
    · rw [if_pos h.le, if_neg (by linarith), mul_inv_cancel]
  · exact hcont.continuousOn.mul ((continuousOn_argUnit.mono inter_subset_left).inv)
  · refine ContinuousOn.if (fun c hc => ?_) (hcont.mul hcont).continuousOn continuousOn_const
    have hi : c.im = 0 := frontier_le_subset_eq Complex.continuous_im continuous_const hc.2
    have hn : 1 / 12 ≤ |c.re| := by
      have h1 : c ∈ closure {a : ℂ | ¬ ‖a‖ ≤ 1 / 12} := hc.1.2
      have h2 : 1 / 12 ≤ ‖c‖ := closure_minimal (fun a ha => (not_le.1 ha).le)
        (isClosed_le continuous_const continuous_norm) h1
      rw [show c = ((c.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [hi]), Complex.norm_real,
        Real.norm_eq_abs] at h2
      exact h2
    rcases le_abs.1 hn with hr | hr
    · simp [Real.arccos_of_one_le (show 1 ≤ 12 * c.re by linarith)]
    · rw [Real.arccos_of_le_neg_one (show 12 * c.re ≤ -1 by linarith), ← Circle.exp_add, ← two_mul,
        Circle.exp_two_pi]

/-- The turn about the axis of the ring by the unit `u`. -/
def turnBy (u : Circle) (q : Space) : Space :=
  !₂[(u : ℂ).re * q 0 - (u : ℂ).im * q 2, q 1, (u : ℂ).im * q 0 + (u : ℂ).re * q 2]

/-- No turn changes nothing. -/
theorem turnBy_one (q : Space) : turnBy 1 q = q := by
  ext k
  fin_cases k <;> simp [turnBy]

/-- Turns compose. -/
theorem turnBy_turnBy (u v : Circle) (q : Space) : turnBy u (turnBy v q) = turnBy (u * v) q := by
  ext k
  fin_cases k <;> simp [turnBy, Complex.mul_re, Complex.mul_im] <;> ring

/-- A turn keeps the coordinate about the ring. -/
theorem ringCoord_turnBy (u : Circle) (q : Space) : ringCoord (turnBy u q) = ringCoord q := by
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    linarith
  simp only [ringCoord, turnBy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show ((u : ℂ).re * q 0 - (u : ℂ).im * q 2) ^ 2 +
      ((u : ℂ).im * q 0 + (u : ℂ).re * q 2) ^ 2 = q 0 ^ 2 + q 2 ^ 2 by
    linear_combination (q 0 ^ 2 + q 2 ^ 2) * hu]

/-- A turn moves a point of the solid torus along it. -/
theorem turnBy_ringGlue (u v : Circle) (w : closedBall (0 : ℂ) 1) :
    turnBy u (ringGlue (v, w)) = ringGlue (u * v, w) := by
  ext k
  fin_cases k <;> simp [turnBy, ringGlue, Complex.mul_re, Complex.mul_im] <;> ring

/-- Three-space shrunk into the open box about its centre. -/
def smallPlace (q : Space) : Space := (100⁻¹ : ℝ) • q + boxCentre

/-- The inverse dilation. -/
def smallBack (x : Space) : Space := (100 : ℝ) • (x - boxCentre)

/-- The dilation undoes the inverse one. -/
theorem smallPlace_smallBack (x : Space) : smallPlace (smallBack x) = x := by
  simp [smallPlace, smallBack, smul_smul]

/-- The inverse dilation undoes the dilation. -/
theorem smallBack_smallPlace (q : Space) : smallBack (smallPlace q) = q := by
  simp [smallPlace, smallBack, smul_smul]

/-- Points of moderate size are shrunk into the open box. -/
theorem smallPlace_mem {q : Space} (h : ∀ i, |q i| ≤ 3) : smallPlace q ∈ openBox := by
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have h2 := abs_le.1 (h 2)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [smallPlace, boxCentre] <;> linarith

/-- Such points stay in the cube. -/
theorem smallPlace_mem_cube {q : Space} (h : ∀ i, |q i| ≤ 3) : smallPlace q ∈ standardCube := by
  obtain ⟨h0, h1, h2⟩ := smallPlace_mem h
  exact ⟨(abs_lt.2 h0).le, (abs_lt.2 ⟨by linarith [h1.1], h1.2⟩).le,
    (abs_lt.2 ⟨by linarith [h2.1], h2.2⟩).le⟩

/-- The retraction of a complex number to the unit disc. -/
def discClamp (w : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨w / ((max 1 ‖w‖ : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos)]
    exact div_le_one_of_le₀ (le_max_right _ _) (le_max_of_le_left zero_le_one)⟩

/-- It fixes the disc. -/
theorem discClamp_of_le {w : ℂ} (h : ‖w‖ ≤ 1) : (discClamp w : ℂ) = w := by
  simp [discClamp, max_eq_left h]

/-- It is continuous. -/
theorem continuous_discClamp : Continuous discClamp :=
  (continuous_id.div (by fun_prop) fun w =>
    Complex.ofReal_ne_zero.2 (lt_max_of_lt_left one_pos).ne').subtype_mk _

/-- The points of the solid torus are of moderate size. -/
theorem abs_ringGlue_le (p : Circle × closedBall (0 : ℂ) 1) (i : Fin 3) : |ringGlue p i| ≤ 3 := by
  have hw := mem_closedBall_zero_iff.1 p.2.2
  have hi := abs_le.1 ((Complex.abs_im_le_norm (p.2 : ℂ)).trans hw)
  have hr := abs_le.1 ((Complex.abs_re_le_norm (p.2 : ℂ)).trans hw)
  have c := abs_le.1 ((Complex.abs_re_le_norm (p.1 : ℂ)).trans (Circle.norm_coe p.1).le)
  have s := abs_le.1 ((Complex.abs_im_le_norm (p.1 : ℂ)).trans (Circle.norm_coe p.1).le)
  refine abs_le.2 ?_
  fin_cases i <;> simp [ringGlue] <;> constructor <;> nlinarith

/-- The parameters of the solid torus of framing `m` around the ring. -/
def unknotParam (m : ℤ) (p : ℝ × ℂ) : Circle × closedBall (0 : ℂ) 1 :=
  (Circle.exp p.1, ⟨(Circle.exp ((m : ℝ) * p.1) : ℂ) * (discClamp p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 (discClamp p.2).2⟩)

/-- **The small unknot of framing `m`**, as a solid torus in the open box. -/
def unknotTube (m : ℤ) (p : ℝ × ℂ) : openBox :=
  ⟨smallPlace (ringGlue (unknotParam m p)), smallPlace_mem (abs_ringGlue_le _)⟩

/-- The tube in the cube. -/
theorem cubeRetraction_unknotTube (m : ℤ) (p : ℝ × ℂ) :
    ((cubeRetraction (unknotTube m p : Space) : standardCube) : Space) =
      smallPlace (ringGlue (unknotParam m p)) :=
  cubeClamp_of_mem (smallPlace_mem_cube (abs_ringGlue_le _))

/-- The coordinate about the ring of a point of the tube. -/
theorem ringCoord_smallBack_unknotTube (m : ℤ) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    ringCoord (smallBack ((cubeRetraction (unknotTube m p : Space) : standardCube) : Space)) =
      (Circle.exp ((m : ℝ) * p.1) : ℂ) * p.2 / 12 := by
  rw [cubeRetraction_unknotTube, smallBack_smallPlace, ringCoord_ringGlue]
  simp only [unknotParam, discClamp_of_le hp]

/-- Equality in the solid torus is that of the parameters, modulo the period of the angle. -/
theorem unknotTube_eq_iff (m : ℤ) {p q : ℝ × ℂ} (hp : ‖p.2‖ < 1) (hq : ‖q.2‖ < 1) :
    (cubeRetraction (unknotTube m p : Space) : standardCube) =
        cubeRetraction (unknotTube m q : Space) ↔
      p.2 = q.2 ∧ Complex.exp ((p.1 : ℂ) * Complex.I) = Complex.exp ((q.1 : ℂ) * Complex.I) := by
  rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.coe_inj, Subtype.ext_iff,
    cubeRetraction_unknotTube, cubeRetraction_unknotTube]
  have hz : ∀ s : ℝ, Circle.exp ((m : ℝ) * s) = Circle.exp s ^ m := fun s => by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
  constructor
  · intro h
    have h' := congrArg smallBack h
    rw [smallBack_smallPlace, smallBack_smallPlace] at h'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ringGlue_injective h')
    refine ⟨?_, e1⟩
    have e := congrArg Subtype.val e2
    simp only [discClamp_of_le hp.le, discClamp_of_le hq.le, hz, e1] at e
    exact mul_left_cancel₀ (Circle.coe_ne_zero _) e
  · rintro ⟨e2, e1⟩
    refine congrArg (fun r => smallPlace (ringGlue r)) (Prod.ext e1 (Subtype.ext ?_))
    show (Circle.exp ((m : ℝ) * p.1) : ℂ) * (discClamp p.2 : ℂ) = _
    rw [hz, e1, ← hz, e2]
    rfl

/-- The small unknots embed open solid tori in the cube. -/
theorem isOpenSolidTori_unknot (m : ℤ) :
    IsOpenSolidTori fun (_ : Unit) p =>
      (cubeRetraction (unknotTube m p : Space) : standardCube) := by
  refine isOpenSolidTori_of_injective ?_ (fun _ => Continuous.continuousOn ?_)
    fun x x' p hp q hq => ?_
  · exact isTopologicalManifold_standardCube.exists_halfSpace_chart
  · refine (continuous_cubeClamp.subtype_mk cubeClamp_mem).comp
      (((continuous_ringGlue.comp (f := unknotParam m) ?_).const_smul (100⁻¹ : ℝ)).add
        (continuous_const (y := boxCentre)))
    exact (Circle.exp.continuous.comp continuous_fst).prodMk
      (Continuous.subtype_mk ((continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_fst))).mul (continuous_subtype_val.comp
          (continuous_discClamp.comp continuous_snd))) _)
  · rw [unknotTube_eq_iff m (mem_ball_zero_iff.1 hp.2) (mem_ball_zero_iff.1 hq.2)]
    simp

/-- The core of the unknot is where the coordinate about the ring vanishes. -/
theorem mem_unknot_cores {m : ℤ} {x : standardCube} :
    x ∈ GraphClasper.tubeCores (fun (_ : Unit) p =>
        (cubeRetraction (unknotTube m p : Space) : standardCube)) ↔
      ringCoord (smallBack (x : Space)) = 0 := by
  simp only [GraphClasper.tubeCores, mem_iUnion, exists_const, Set.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    rw [ringCoord_smallBack_unknotTube m (by simp)]
    simp
  · intro h
    obtain ⟨t, ht⟩ := ringCoord_eq_zero h
    refine ⟨2 * Real.pi * t, Subtype.ext ?_⟩
    rw [cubeRetraction_unknotTube, ← smallPlace_smallBack (x : Space), ht]
    congr 1
    rw [show unknotParam m (2 * Real.pi * t, 0) =
        (Circle.exp (2 * Real.pi * t), ⟨0, by simp⟩) from
      Prod.ext rfl (Subtype.ext (by simp [unknotParam, discClamp_of_le]))]
    rw [ringGlue_exp, ringTube_core]

/-- The move of three-space read in the cube. -/
def ringMove (U : ℂ → Circle) (x : Space) : Space :=
  smallPlace (turnBy (U (ringCoord (smallBack x))) (smallBack x))

/-- Away from the shrunk unit cube the move does nothing. -/
theorem ringMove_eq_self {U : ℂ → Circle}
    (hU : ∀ c : ℂ, 1 / 12 < ‖c‖ → (0 < c.im ∨ 1 ≤ |12 * c.re|) → U c = 1) {x : Space}
    {i : Fin 3} (hi : 1 < |smallBack x i|) : ringMove U x = x := by
  set q := smallBack x with hq
  have him : (ringCoord q).im = √(q 0 ^ 2 + q 2 ^ 2) - 1 / 2 := by simp [ringCoord]
  have hre : (ringCoord q).re = -(q 1) := by simp [ringCoord]
  have h : 1 / 12 < ‖ringCoord q‖ ∧
      (0 < (ringCoord q).im ∨ 1 ≤ |12 * (ringCoord q).re|) := by
    have hr : 1 < |q 0| ∨ 1 < |q 2| → 1 / 2 < (ringCoord q).im := fun hh => by
      have : 1 < q 0 ^ 2 + q 2 ^ 2 := by
        rcases hh with hh | hh <;>
          nlinarith [(one_lt_sq_iff_one_lt_abs _).2 hh, sq_nonneg (q 0), sq_nonneg (q 2)]
      have := Real.lt_sqrt (y := q 0 ^ 2 + q 2 ^ 2) (zero_le_one' ℝ) |>.2 (by linarith)
      linarith
    fin_cases i
    · have := hr (Or.inl hi)
      exact ⟨lt_of_lt_of_le (by linarith) (Complex.abs_im_le_norm _ |>.trans' (le_abs_self _)),
        Or.inl (by linarith)⟩
    · refine ⟨lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _), Or.inr ?_⟩
      · rw [hre, abs_neg]; exact lt_trans (by norm_num) hi
      · rw [hre, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        have : 1 < |q 1| := hi
        linarith
    · have := hr (Or.inr hi)
      exact ⟨lt_of_lt_of_le (by linarith) (Complex.abs_im_le_norm _ |>.trans' (le_abs_self _)),
        Or.inl (by linarith)⟩
  rw [ringMove, hU _ h.1 h.2, turnBy_one, smallPlace_smallBack]

/-- The move keeps the cube. -/
theorem ringMove_mem {U : ℂ → Circle}
    (hU : ∀ c : ℂ, 1 / 12 < ‖c‖ → (0 < c.im ∨ 1 ≤ |12 * c.re|) → U c = 1) {x : Space}
    (hx : x ∈ standardCube) : ringMove U x ∈ standardCube := by
  by_cases h : ∃ i, 1 < |smallBack x i|
  · obtain ⟨i, hi⟩ := h
    rw [ringMove_eq_self hU hi]
    exact hx
  · simp only [not_exists, not_lt] at h
    refine smallPlace_mem_cube fun i => ?_
    have hu := (Complex.abs_re_le_norm (U (ringCoord (smallBack x)) : ℂ)).trans (Circle.norm_coe _).le
    have hv := (Complex.abs_im_le_norm (U (ringCoord (smallBack x)) : ℂ)).trans (Circle.norm_coe _).le
    have h0 := abs_le.1 (h 0)
    have h1 := abs_le.1 (h 1)
    have h2 := abs_le.1 (h 2)
    rw [abs_le] at hu hv ⊢
    fin_cases i <;> simp [turnBy] <;> constructor <;> nlinarith

/-- The move is continuous off the core, when the turn is continuous off the origin. -/
theorem continuousOn_ringMove {U : ℂ → Circle} (hU : ContinuousOn U {c | c ≠ 0}) :
    ContinuousOn (ringMove U) {x | ringCoord (smallBack x) ≠ 0} := by
  have hb : Continuous smallBack := by unfold smallBack; fun_prop
  have ht : Continuous fun p : Circle × Space => smallPlace (turnBy p.1 p.2) := by
    unfold smallPlace turnBy
    fun_prop
  have hq : ContinuousOn (fun x => (U (ringCoord (smallBack x)), smallBack x))
      {x | ringCoord (smallBack x) ≠ 0} :=
    (hU.comp (f := fun x => ringCoord (smallBack x)) (continuous_ringCoord.comp hb).continuousOn
      fun _ h => h).prodMk hb.continuousOn
  have h := ht.comp_continuousOn hq
  unfold ringMove
  exact h

/-- The turn backwards undoes the move. -/
theorem ringMove_ringMove {U V : ℂ → Circle} (h : ∀ c, V c * U c = 1) (x : Space) :
    ringMove V (ringMove U x) = x := by
  rw [ringMove, ringMove, smallBack_smallPlace, ringCoord_turnBy, turnBy_turnBy, h, turnBy_one,
    smallPlace_smallBack]

/-- On the punctured tube of framing one the move exchanges parallels and meridians. -/
theorem ringMove_unknotTube (t θ : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ringMove ringTurn (smallPlace
        (ringGlue (unknotParam 1 (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))) =
      smallPlace (blowDownTorus (Circle.exp θ,
        discClamp ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))) := by
  have hn : ∀ s : ℝ, ‖(r : ℂ) * (Circle.exp s : ℂ)‖ ≤ 1 := fun s => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2.le
  rw [← Circle.coe_exp, ← Circle.coe_exp]
  set W := Circle.exp t
  set z := Circle.exp θ
  have hv : ((Circle.exp (((1 : ℤ) : ℝ) * t) : Circle) : ℂ) * (discClamp ((r : ℂ) * z) : ℂ) =
      (r : ℂ) * ((W * z : Circle) : ℂ) := by
    rw [discClamp_of_le (hn θ), Int.cast_one, one_mul, Circle.coe_mul]
    ring
  have hlt : ‖(r : ℂ) * ((W * z : Circle) : ℂ) / 12‖ ≤ 1 / 12 := by
    rw [norm_div, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1, Complex.norm_ofNat]
    linarith [hr.2]
  have hd : argUnit ((r : ℂ) * ((W * z : Circle) : ℂ) / 12) = W * z := by
    rw [show (r : ℂ) * ((W * z : Circle) : ℂ) / 12 = ((r / 12 : ℝ) : ℂ) * ((W * z : Circle) : ℂ) by
      push_cast; ring]
    exact argUnit_mul_circle (by linarith [hr.1]) _
  have hp : unknotParam 1 (t, (r : ℂ) * (z : ℂ)) =
      (W, ⟨(r : ℂ) * ((W * z : Circle) : ℂ), by
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr.1]
        exact hr.2.le⟩) := Prod.ext rfl (Subtype.ext hv)
  rw [hp]
  unfold ringMove
  rw [smallBack_smallPlace, ringCoord_ringGlue, turnBy_ringGlue]
  unfold ringTurn blowDownTorus
  rw [if_pos hlt, hd]
  have hre : 12 * ((r : ℂ) * ((W * z : Circle) : ℂ) / 12).re =
      ((z : ℂ) * (discClamp ((r : ℂ) * W) : ℂ)).re := by
    rw [discClamp_of_le (hn t), Circle.coe_mul,
      show (z : ℂ) * ((r : ℂ) * W) = (r : ℂ) * ((W : ℂ) * z) by ring, Complex.div_ofNat_re]
    ring
  refine congrArg smallPlace (congrArg ringGlue (Prod.ext ?_ (Subtype.ext ?_)))
  · dsimp only
    rw [hre, mul_inv, mul_assoc, mul_comm W⁻¹ z⁻¹, inv_mul_cancel_right, mul_comm]
  · dsimp only
    rw [discClamp_of_le (hn t), Circle.coe_mul]
    ring

/-- The boundary of the cube is away from the shrunk unit cube. -/
theorem exists_lt_abs_smallBack_of_param (p : modelSurface 0 0) :
    ∃ i, 1 < |smallBack (cubeParam p : Space) i| := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have hb : cubeParam p ∈ TopManifold.manifoldBoundary 3 standardCube := by
    rw [← range_cubeParam]; exact mem_range_self _
  change cubeParam p ∈ TopManifold.boundary 3 standardCube at hb
  have hint : (cubeParam p : Space) ∈ interior standardCube := by
    obtain ⟨h0, h1, h2⟩ := smallPlace_mem (q := smallBack (cubeParam p : Space))
      fun i => (h i).trans (by norm_num)
    rw [smallPlace_smallBack] at h0 h1 h2
    rw [interior_standardCube]
    exact ⟨abs_lt.2 h0, abs_lt.2 ⟨by linarith [h1.1], h1.2⟩, abs_lt.2 ⟨by linarith [h2.1], h2.2⟩⟩
  rw [interior_standardCube] at hint
  exact (mem_boundary_standardCube _).1 hb hint

/-- **Blow-down: surgery along the small unknot of framing one gives the cube back.** -/
theorem isSurgeryRelBoundary_unknot_one :
    IsSurgeryRelBoundary (fun (_ : Unit) p => (cubeRetraction (unknotTube 1 p : Space) :
      standardCube)) cubeParam cubeParam := by
  have hU : ∀ c : ℂ, 1 / 12 < ‖c‖ → (0 < c.im ∨ 1 ≤ |12 * c.re|) → ringTurn c = 1 :=
    fun c => ringTurn_eq_one
  have hU' : ∀ c : ℂ, 1 / 12 < ‖c‖ → (0 < c.im ∨ 1 ≤ |12 * c.re|) → (ringTurn c)⁻¹ = 1 :=
    fun c h h' => by rw [hU c h h', inv_one]
  set κ : Unit → ℝ × ℂ → standardCube := fun _ p => cubeRetraction (unknotTube 1 p : Space)
  let φ : standardCube → standardCube := fun x => ⟨_, ringMove_mem hU x.2⟩
  let ν : Unit → ℝ × ℂ → standardCube := fun _ p =>
    ⟨smallPlace (blowDownTorus (Circle.exp (-p.1), discClamp p.2)),
      smallPlace_mem_cube fun i => abs_ringGlue_le _ i⟩
  have hcore : ∀ x, x ∈ (GraphClasper.tubeCores κ)ᶜ ↔ ringCoord (smallBack (x : Space)) ≠ 0 :=
    fun x => not_congr mem_unknot_cores
  have hkeep : ∀ (U : ℂ → Circle) (x : Space),
      ringCoord (smallBack (ringMove U x)) = ringCoord (smallBack x) := fun U x => by
    rw [ringMove, smallBack_smallPlace, ringCoord_turnBy]
  let e : ↥(GraphClasper.tubeCores κ)ᶜ ≃ₜ ↥(GraphClasper.tubeCores κ)ᶜ :=
    { toFun := fun x => ⟨φ x.1, (hcore _).2 (by
        show ringCoord (smallBack (ringMove _ _)) ≠ 0
        rw [hkeep]; exact (hcore _).1 x.2)⟩
      invFun := fun x => ⟨⟨_, ringMove_mem hU' x.1.2⟩, (hcore _).2 (by
        rw [hkeep]; exact (hcore _).1 x.2)⟩
      left_inv := fun x => Subtype.ext (Subtype.ext
        (ringMove_ringMove (fun c => inv_mul_cancel (ringTurn c)) _))
      right_inv := fun x => Subtype.ext (Subtype.ext
        (ringMove_ringMove (fun c => mul_inv_cancel (ringTurn c)) _))
      continuous_toFun := (((continuousOn_ringMove continuousOn_ringTurn).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val)
          fun x => (hcore _).1 x.2).subtype_mk _).subtype_mk _
      continuous_invFun := (((continuousOn_ringMove continuousOn_ringTurn.inv).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val)
          fun x => (hcore _).1 x.2).subtype_mk _).subtype_mk _ }
  have hop : IsOpen (GraphClasper.tubeCores κ)ᶜ := by
    rw [show (GraphClasper.tubeCores κ)ᶜ =
        {x : standardCube | ringCoord (smallBack (x : Space)) ≠ 0} from ext hcore]
    exact isOpen_ne.preimage (continuous_ringCoord.comp ((continuous_subtype_val.sub
      (continuous_const (y := boxCentre))).const_smul (100 : ℝ)))
  have himage : φ '' (GraphClasper.tubeCores κ)ᶜ = (GraphClasper.tubeCores κ)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (e ⟨x, hx⟩).2
    · intro hy
      exact ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2,
        congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  have hν : ∀ p : ℝ × ℂ, ‖ringCoord (smallBack (ν () p : Space))‖ =
      ‖(discClamp p.2 : ℂ)‖ / 12 := fun p => by
    show ‖ringCoord (smallBack (smallPlace _))‖ = _
    rw [smallBack_smallPlace, ringCoord_blowDownTorus]
  refine ⟨isOpenSolidTori_unknot 1, fun x hx => ?_, φ, ν,
    ⟨hop.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_, ?_, ?_, ?_⟩, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := exists_lt_abs_smallBack_of_param x
    set q := smallBack (cubeParam x : Space)
    have h : ringCoord q = 0 := mem_unknot_cores.1 hx
    have h1 : q 1 = 0 := by simpa [ringCoord] using congrArg Complex.re h
    have h2 : √(q 0 ^ 2 + q 2 ^ 2) - 1 / 2 = 0 := by
      simpa [ringCoord] using congrArg Complex.im h
    have h3 := Real.sq_sqrt (add_nonneg (sq_nonneg (q 0)) (sq_nonneg (q 2)))
    rw [show √(q 0 ^ 2 + q 2 ^ 2) = 1 / 2 by linarith] at h3
    refine absurd hi (not_lt.2 ((sq_le_one_iff_abs_le_one _).1 ?_))
    match i with
    | 0 => nlinarith [sq_nonneg (q 2)]
    | 1 => simp [h1]
    | 2 => nlinarith [sq_nonneg (q 0)]
  · refine isOpenSolidTori_of_injective
      isTopologicalManifold_standardCube.exists_halfSpace_chart
      (fun _ => Continuous.continuousOn ?_) fun x x' p hp q hq => ?_
    · refine Continuous.subtype_mk (((continuous_blowDownTorus.comp
        ((Circle.exp.continuous.comp continuous_fst.neg).prodMk
          (continuous_discClamp.comp continuous_snd))).const_smul (100⁻¹ : ℝ)).add
          (continuous_const (y := boxCentre))) _
    · have hp' := (mem_ball_zero_iff.1 hp.2).le
      have hq' := (mem_ball_zero_iff.1 hq.2).le
      rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.coe_inj]
      simp only [true_and]
      constructor
      · intro h
        have h' := congrArg (fun y : standardCube => smallBack (y : Space)) h
        simp only [ν, smallBack_smallPlace] at h'
        obtain ⟨e1, e2⟩ := Prod.mk.inj (blowDownTorus_injective h')
        rw [Circle.exp_neg, Circle.exp_neg, inv_inj] at e1
        have e2' := congrArg Subtype.val e2
        rw [discClamp_of_le hp', discClamp_of_le hq'] at e2'
        exact ⟨e2', e1⟩
      · rintro ⟨e2, e1⟩
        exact Subtype.ext (congrArg (fun r => smallPlace (blowDownTorus r))
          (Prod.ext (by rw [Circle.exp_neg, Circle.exp_neg, e1]) (congrArg discClamp e2)))
  · intro x s hs
    rw [himage] at hs
    refine (hcore _).1 hs (norm_eq_zero.1 ?_)
    rw [hν, discClamp_of_le (by simp)]
    simp
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ GraphClasper.tubeCores κ
    · obtain ⟨⟨u, w⟩, hp⟩ := exists_blowDownTorus (q := smallBack (y : Space))
        (by rw [mem_unknot_cores.1 hy, norm_zero]; norm_num)
      obtain ⟨s, rfl⟩ := Function.LeftInverse.surjective Circle.exp_arg u
      have hw : (w : ℂ) = 0 := by
        have h := congrArg (fun q => ‖ringCoord q‖) hp
        rw [ringCoord_blowDownTorus, mem_unknot_cores.1 hy, norm_zero] at h
        exact norm_eq_zero.1 (by linarith)
      refine Or.inr (mem_iUnion.2 ⟨(), (-s, 0), ⟨trivial, by simp⟩, Subtype.ext ?_⟩)
      show smallPlace _ = _
      rw [neg_neg, show discClamp 0 = w from Subtype.ext (by rw [discClamp_of_le (by simp), hw]),
        hp, smallPlace_smallBack]
    · exact Or.inl (himage.ge hy)
  · intro x t θ r hr
    refine Subtype.ext ?_
    show ringMove ringTurn _ = smallPlace _
    rw [cubeRetraction_unknotTube, ringMove_unknotTube t θ hr, neg_neg]
  · obtain ⟨i, hi⟩ := exists_lt_abs_smallBack_of_param x
    exact Subtype.ext (ringMove_eq_self hU hi)

/-- **With framing zero the result is not the cube**: solid tori which agree on the open disc
bundle with the small unknot of framing zero give no result with the cube's carrier. -/
theorem not_isSurgeryRelBoundary_unknot_zero {κ : Unit → ℝ × ℂ → standardCube}
    (hκ : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 →
      κ () p = cubeRetraction (unknotTube 0 p : Space)) :
    ¬ IsSurgeryRelBoundary κ cubeParam cubeParam := by
  rintro ⟨-, -, φ, ν, ⟨hemb, ⟨hν, hinj⟩, hcore, hcov, hglue⟩, -⟩
  set S := (GraphClasper.tubeCores κ)ᶜ
  let Φ : ↥S → standardCube := S.domRestrict φ
  have hS : ∀ x, x ∈ S → ringCoord (smallBack (x : Space)) ≠ 0 := by
    intro x hx h0
    refine hx ?_
    obtain ⟨-, ⟨_, rfl⟩, t, ht⟩ := mem_unknot_cores (m := 0).2 h0
    exact mem_iUnion.2 ⟨(), t, (hκ _ (by simp)).trans ht⟩
  let A : ↥S → Circle := fun x => argUnit (ringCoord (smallBack (x.1 : Space)))
  have hA : Continuous A := continuousOn_argUnit.comp_continuous
    (continuous_ringCoord.comp (((continuous_subtype_val.comp continuous_subtype_val).sub
      continuous_const).const_smul (100 : ℝ))) fun x => hS _ x.2
  have htube : ∀ t θ r : ℝ, r ∈ Ioo (0 : ℝ) 1 →
      ∃ h : κ () (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∈ S,
        A ⟨_, h⟩ = Circle.exp θ := by
    intro t θ r hr
    have hn : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      exact hr.2
    have hc : ringCoord (smallBack (κ () (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
        Space)) = ((r / 12 : ℝ) : ℂ) * (Circle.exp θ : ℂ) := by
      rw [hκ _ hn, ringCoord_smallBack_unknotTube 0 hn.le, Circle.coe_exp]
      simp
      ring
    refine ⟨fun hmem => ?_, (congrArg argUnit hc).trans
      (argUnit_mul_circle (by linarith [hr.1]) _)⟩
    obtain ⟨-, ⟨⟨⟩, rfl⟩, s, hs⟩ := hmem
    replace hs : κ () (s, 0) = κ () (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := hs
    have h0 : ringCoord (smallBack (κ () (s, 0) : Space)) = 0 := by
      rw [hκ _ (by simp), ringCoord_smallBack_unknotTube 0 (by simp)]
      simp
    rw [hs, hc] at h0
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [hr.1])) (Circle.coe_ne_zero _) h0
  have hout : ∀ y, y ∉ range Φ → ∃ s : ℝ, ν () (s, 0) = y := by
    intro y hy
    rcases hcov.ge (mem_univ y) with h | h
    · obtain ⟨x, hx, rfl⟩ := h
      exact absurd ⟨⟨x, hx⟩, rfl⟩ hy
    · obtain ⟨⟨⟩, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
      rcases eq_or_ne w 0 with rfl | hw0
      · exact ⟨s, rfl⟩
      · refine absurd ?_ hy
        have hr : ‖w‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩
        obtain ⟨hmem, -⟩ := htube w.arg (-s) ‖w‖ hr
        refine ⟨⟨_, hmem⟩, ?_⟩
        show φ _ = _
        rw [hglue () w.arg (-s) ‖w‖ hr, neg_neg, Complex.norm_mul_exp_arg_mul_I]
  classical
  let B : standardCube → Circle := fun y =>
    if h : y ∈ range Φ then A h.choose else Circle.exp (-(hout y h).choose)
  have hBΦ : ∀ x, B (Φ x) = A x := fun x => by
    show (if h : Φ x ∈ range Φ then _ else _) = _
    rw [dif_pos (mem_range_self x)]
    exact congrArg A (hemb.injective (mem_range_self x).choose_spec)
  have hBν : ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, B (ν () q) = Circle.exp (-q.1) := by
    rintro ⟨s, w⟩ ⟨-, hw⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · have hn : ν () (s, 0) ∉ range Φ := by
        rintro ⟨x, hx⟩
        exact hcore () s ⟨x.1, x.2, hx⟩
      show (if h : ν () (s, 0) ∈ range Φ then _ else _) = _
      rw [dif_neg hn, Circle.exp_neg, Circle.exp_neg, inv_inj]
      refine Subtype.ext ?_
      rw [Circle.coe_exp, Circle.coe_exp]
      exact ((hinj () () _ ⟨trivial, by simp⟩ _ ⟨trivial, by simp⟩).1
        (hout _ hn).choose_spec).2.2
    · have hr : ‖w‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩
      obtain ⟨hmem, hval⟩ := htube w.arg (-s) ‖w‖ hr
      have e : Φ ⟨_, hmem⟩ = ν () (s, w) := by
        show φ _ = _
        rw [hglue () w.arg (-s) ‖w‖ hr, neg_neg, Complex.norm_mul_exp_arg_mul_I]
      rw [← e, hBΦ, hval]
  have hB : Continuous B := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases h : y ∈ range Φ
    · obtain ⟨x, rfl⟩ := h
      rw [← hemb.continuousAt_iff]
      exact hA.continuousAt.congr (Filter.Eventually.of_forall fun z => (hBΦ z).symm)
    · obtain ⟨s, rfl⟩ := hout y h
      intro N hN
      let q₀ : ↥((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := ⟨(s, 0), trivial, by simp⟩
      have hc : Continuous fun q : ↥((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) => Circle.exp (-q.1.1) := by
        fun_prop
      have hN' : (fun q : ↥((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) => Circle.exp (-q.1.1)) ⁻¹' N ∈
          𝓝 q₀ := hc.continuousAt.preimage_mem_nhds (by rwa [hBν _ q₀.2] at hN)
      rw [Filter.mem_map]
      refine Filter.mem_of_superset ((hν ()).2.image_mem_nhds hN') ?_
      rintro _ ⟨q, hq, rfl⟩
      show B (ν () q) ∈ N
      rw [hBν _ q.2]
      exact hq
  have : ContractibleSpace standardCube :=
    convex_standardCube.contractibleSpace (nonempty_interior_standardCube.mono interior_subset)
  have := SimplyConnectedSpace.ofContractible standardCube
  have := convex_standardCube.locallyPathConnectedSpace
  obtain ⟨x₀⟩ : Nonempty standardCube := inferInstance
  obtain ⟨e₀, he⟩ := Function.LeftInverse.surjective Circle.exp_arg (B x₀)
  obtain ⟨b, ⟨-, hb⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨B, hB⟩ x₀ e₀ he
  have hloop : ∀ θ : ℝ, Circle.exp (b (φ (κ () (0, ((1 / 2 : ℝ) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I))))) = Circle.exp θ := fun θ => by
    obtain ⟨hmem, hval⟩ := htube 0 θ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [← hval]
    refine (congrFun hb _).trans ?_
    exact hBΦ ⟨_, hmem⟩
  let L : ℝ → ℝ := fun θ => b (φ (κ () (0, ((1 / 2 : ℝ) : ℂ) *
    Complex.exp ((θ : ℂ) * Complex.I)))) - θ
  have hper : L (2 * Real.pi) = L 0 - 2 * Real.pi := by
    simp [L]
  have hL : ∀ θ, ∃ k : ℤ, L θ = 2 * Real.pi * k := fun θ => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hloop θ)
    exact ⟨k, by simp only [L]; linarith⟩
  have hLc : Continuous L := by
    refine (b.continuous.comp ?_).sub continuous_id
    have hk : Continuous fun θ : ℝ => κ () (0, ((1 / 2 : ℝ) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I)) := by
      have e : (fun θ : ℝ => κ () (0, ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          fun θ : ℝ => (cubeRetraction (unknotTube 0 (0, ((1 / 2 : ℝ) : ℂ) *
            Complex.exp ((θ : ℂ) * Complex.I)) : Space) : standardCube) :=
        funext fun θ => hκ _ (by simp [Complex.norm_exp_ofReal_mul_I]; norm_num)
      rw [e]
      exact (((isOpenSolidTori_unknot 0).1 ()).1.comp_continuous (by fun_prop)
        fun θ => ⟨trivial, by simp [Complex.norm_exp_ofReal_mul_I]; norm_num⟩)
    exact hemb.continuous.comp (hk.subtype_mk fun θ => (htube 0 θ (1 / 2)
      ⟨by norm_num, by norm_num⟩).1)
  obtain ⟨k, hk⟩ := hL 0
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' Real.two_pi_pos.le hLc.continuousOn
    (show L 0 - Real.pi ∈ Icc (L (2 * Real.pi)) (L 0) by
      rw [hper]; constructor <;> linarith [Real.pi_pos])
  obtain ⟨j, hj⟩ := hL θ
  rw [hθ, hk] at hj
  have h2 : (2 * (j - k) + 1 : ℤ) = 0 := by
    exact_mod_cast (mul_left_cancel₀ Real.pi_ne_zero
      (show Real.pi * ((2 * (j - k) + 1 : ℤ) : ℝ) = Real.pi * ((0 : ℤ) : ℝ) by
        push_cast; linarith))
  omega

end FiniteTypeFoundations

end
