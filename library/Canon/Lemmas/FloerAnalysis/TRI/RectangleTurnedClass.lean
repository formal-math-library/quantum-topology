/-
Classes and spaces of turned rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.RectangleOfStrip
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnModel

/-!
# Turned rectangles

The turn from the dual height carries a rectangle with the tori `Ta`, `Tb`, `Tc`, `Td` and the
vertices `x`, `y`, `z`, `v` to one with the tori `Tb`, `Tc`, `Td`, `Ta` and the vertices `y`, `z`,
`v`, `x`.  On homotopy classes this does not depend on the height, and four turns are the identity;
so the rectangles of a family in a class are, as a space, those of the turned family in the turned
class, the height becoming the dual height.

## Main definitions

* `FloerAnalysis.turnClass`: the turned class.
* `FloerAnalysis.turnPair`: a height and a map, turned.
* `FloerAnalysis.turnHomeomorph`: the homeomorphism of the spaces of rectangles.

## Main results

* `FloerAnalysis.turnClass_rectangleClassAt`: the turned class at any height.
* `FloerAnalysis.turnClass_bijective`: the turn is a bijection of classes.
* `FloerAnalysis.turnPair_mem`: turned rectangles are rectangles of the turned family.
-/

open Complex Set Metric HeegaardFloer
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-! ### The turn on the circle -/

/-- A point of the circle other than `-i` is given by a real point of the half plane. -/
theorem exists_real_halfPlanePoint {z : ℂ} (hn : ‖z‖ = 1) (hz : z ≠ -I) :
    ∃ r : ℝ, halfPlanePoint z = r ∧ z.re = -2 * r / (1 + r ^ 2) ∧
      z.im = (1 - r ^ 2) / (1 + r ^ 2) := by
  set r := (halfPlanePoint z).re
  have hr : halfPlanePoint z = (r : ℂ) := Complex.ext rfl (by
    rw [im_halfPlanePoint, normSq_eq_norm_sq, hn]
    simp)
  have e := eq_of_halfPlanePoint hz
  rw [hr] at e
  refine ⟨r, hr, ?_, ?_⟩
  · rw [e, div_re]
    simp [normSq_apply]
    ring
  · rw [e, div_im]
    simp [normSq_apply]
    ring

/-- The height of the moving vertex in terms of its point of the half plane. -/
theorem tanh_pi_mul (h : ℝ) : Real.tanh (π * h) =
    (1 - Real.exp (-(π * h)) ^ 2) / (1 + Real.exp (-(π * h)) ^ 2) := by
  rw [tanh_eq_one_sub_exp, ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- The hyperbolic tangent is continuous. -/
private theorem continuous_tanh' : Continuous Real.tanh :=
  (Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne').congr
    fun x => (Real.tanh_eq_sinh_div_cosh x).symm

/-- Heights decrease in the modulus of the real point of the half plane. -/
theorem height_le_height_iff {r b : ℝ} :
    (1 - r ^ 2) / (1 + r ^ 2) ≤ (1 - b ^ 2) / (1 + b ^ 2) ↔ |b| ≤ |r| := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← sq_le_sq]
  constructor <;> intro h <;> nlinarith

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z v : X}

/-- **A turned rectangle is a rectangle at the dual height**, tori and vertices renamed. -/
theorem boundaryIn_turn {h : ℝ} (hh : 0 < h) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u) :
    BoundaryIn (rectangleBoundary 0 (Real.tanh (π * dualHeight h)) Tb Tc Td Ta y z v x)
      (u.comp (turnMap (dualHeight h))) := by
  intro ζ hn
  set k := dualHeight h
  have hk : 0 < k := dualHeight_pos hh
  have hw : ‖(turnMap k ζ : ℂ)‖ = 1 := norm_rectangleTurn_eq k hn
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈⟩ := hu (turnMap k ζ) hw
  obtain ⟨t1, -, -, t4⟩ := rectangleTurn_vertices hk
  have htk : 0 < Real.tanh (π * k) ∧ Real.tanh (π * k) < 1 :=
    ⟨tanh_pos_of_pos (mul_pos Real.pi_pos hk), Real.tanh_lt_one _⟩
  have hth : 0 < Real.tanh (π * h) := tanh_pos_of_pos (mul_pos Real.pi_pos hh)
  show u (turnMap k ζ) ∈ rectangleBoundary 0 _ _ _ _ _ _ _ _ _ ζ
  simp only [coe_turnMap] at w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ hw
  by_cases h₁ : (ζ : ℂ) = -I
  · rw [h₁, t1] at w₂ w₆ w₇
    have hy := w₂ (by simp) (by simp)
    refine ⟨fun _ => hy, ?_, ?_, fun e => ?_, fun _ => w₆ (by simp) (by simp),
      fun _ _ => w₇ (by simp) (by simp) (by simpa using hth.le), ?_, ?_⟩
    · intro _ e; exact absurd e (by simp [h₁])
    · intro _ e; exact absurd e (by simp [h₁]; linarith)
    · simp [h₁, Complex.ext_iff] at e
      linarith
    · intro _ e; exact absurd e (by simp [h₁])
    · intro _ e; exact absurd e (by simp [h₁]; linarith)
  by_cases h₂ : (ζ : ℂ) = I
  · rw [h₂, t4] at w₁ w₆ w₅
    refine ⟨fun e => absurd e h₁, ?_, ?_, fun _ => w₁ rfl,
      fun _ => w₆ (by simp) (by simp), ?_, ?_, fun _ _ => w₅ (by simp)⟩
    · intro _ e; exact absurd e (by simp [h₂])
    · intro _ e; exact absurd e (by simp [h₂]; exact htk.2.ne')
    · intro _ e; exact absurd e (by simp [h₂])
    · intro _ _ e; exact absurd e (by simp [h₂]; exact htk.2)
  obtain ⟨r, hr, hre, him⟩ := exists_real_halfPlanePoint hn h₁
  obtain ⟨g1, g2⟩ := halfPlanePoint_rectangleTurn k hn.le h₁ h₂
  obtain ⟨r', hr', hre', him'⟩ := exists_real_halfPlanePoint hw g1
  set a := Real.exp (-(π * k)) with ha
  have hb : Real.exp (-(π * h)) = 1 - a := by rw [ha, exp_neg_dualHeight hh]; ring
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : 0 < 1 - a := hb ▸ Real.exp_pos _
  have e : r' = 1 - a / r := by
    rw [hr, hr', ← ofReal_div, ← ofReal_one, ← ofReal_sub] at g2
    exact ofReal_inj.1 g2
  have hr0 : r ≠ 0 := fun e0 => StripDisc.halfPlanePoint_ne_zero h₂ h₁ (by rw [hr, e0, ofReal_zero])
  -- the conditions in the real points of the half plane
  have cre : ∀ s : ℝ, (-2 * s / (1 + s ^ 2) ≤ 0 ↔ 0 ≤ s) ∧
      (0 ≤ -2 * s / (1 + s ^ 2) ↔ s ≤ 0) := fun s => by
    rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), zero_mul]
    constructor <;> constructor <;> intro <;> linarith
  have hle : ∀ s b : ℝ, 0 ≤ s → 0 ≤ b →
      (((1 - s ^ 2) / (1 + s ^ 2) ≤ (1 - b ^ 2) / (1 + b ^ 2) ↔ b ≤ s) ∧
        ((1 - b ^ 2) / (1 + b ^ 2) ≤ (1 - s ^ 2) / (1 + s ^ 2) ↔ s ≤ b) ∧
        ((1 - s ^ 2) / (1 + s ^ 2) = (1 - b ^ 2) / (1 + b ^ 2) ↔ s = b)) := fun s b hs hb' => by
    simp only [le_antisymm_iff (a := (1 - s ^ 2) / (1 + s ^ 2)), height_le_height_iff,
      abs_of_nonneg hs, abs_of_nonneg hb', le_antisymm_iff (a := s), and_comm, and_self]
  have hzero : (0 : ℝ) = (1 - (1 : ℝ) ^ 2) / (1 + 1 ^ 2) := by norm_num
  have hK : Real.tanh (π * k) = (1 - a ^ 2) / (1 + a ^ 2) := tanh_pi_mul k
  have hH : Real.tanh (π * h) = (1 - (1 - a) ^ 2) / (1 + (1 - a) ^ 2) := by rw [tanh_pi_mul, hb]
  simp only [rectangleBoundary, mem_ofPred_eq] at *
  rw [hre', him', (cre r').1] at w₂ w₃ w₆ w₇ w₈
  rw [hre', (cre r').2] at w₅
  rw [hre, him, (cre r).1, (cre r).2]
  refine ⟨fun e => absurd e h₁, fun h0 e' => ?_, fun h0 e' => ?_, fun e => absurd e h₂,
    fun h0 => ?_, fun h0 e' => ?_, fun h0 e' e'' => ?_, fun h0 e' => ?_⟩
  · rw [hzero, (hle r 1 h0 zero_le_one).2.2] at e'
    have e1 : r' = 1 - a := by rw [e, e', div_one]
    exact w₃ (by linarith) (by rw [hH, e1])
  · rw [hK, (hle r a h0 ha0.le).2.2] at e'
    have e1 : rectangleTurn k ζ = I := by
      refine eq_of_halfPlanePoint_eq g1 (fun e => by simp [Complex.ext_iff] at e; linarith) ?_
      rw [hr', e, e', div_self ha0.ne']
      simp [halfPlanePoint]
    exact w₄ e1
  · have hneg : a / r < 0 := div_neg_of_pos_of_neg ha0 (lt_of_le_of_ne h0 hr0)
    exact w₆ (by linarith) (by rw [hzero, (hle r' 1 (by linarith) zero_le_one).1]; linarith)
  · rw [hzero, (hle r 1 h0 zero_le_one).1] at e'
    have h3 : a / r ≤ a := div_le_self ha0.le e'
    have h4 : 0 < a / r := div_pos ha0 (by linarith)
    exact w₇ (by linarith) (by rw [hzero, (hle r' 1 (by linarith) zero_le_one).2.1]; linarith)
      (by rw [hH, (hle r' (1 - a) (by linarith) hb0.le).1]; linarith)
  · rw [hzero, (hle r 1 h0 zero_le_one).2.1] at e'
    rw [hK, (hle r a h0 ha0.le).1] at e''
    have hrp : 0 < r := lt_of_le_of_ne h0 hr0.symm
    have h3 : a ≤ a / r := le_div_self ha0.le hrp e'
    have h4 : a / r ≤ 1 := (div_le_one hrp).2 e''
    exact w₈ (by linarith) (by rw [hH, (hle r' (1 - a) (by linarith) hb0.le).2.1]; linarith)
  · rw [hK, (hle r a h0 ha0.le).2.1] at e'
    have hrp : 0 < r := lt_of_le_of_ne h0 hr0.symm
    have h4 : 1 ≤ a / r := (one_le_div hrp).2 e'
    exact w₅ (by linarith)

/-! ### The turned class -/

/-- Two changes of heights followed by the turn give one class. -/
theorem rectangleClassAt_turn_eq {h l m : ℝ} (hh : 0 < h)
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u)
    {p p' : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hp : IsRectangleMap 0 (Real.tanh (π * h)) l m p)
    (hp' : IsRectangleMap 0 (Real.tanh (π * h)) l m p') :
    rectangleClassAt (tanh_heights (dualHeight_pos hh)) _
        (boundaryIn_turn hh (hp.boundaryIn_comp hu)) =
      rectangleClassAt (tanh_heights (dualHeight_pos hh)) _
        (boundaryIn_turn hh (hp'.boundaryIn_comp hu)) := by
  obtain ⟨F, h0, h1, hF⟩ := hp.exists_interpolation hp'
  refine rectangleClassAt_eq_of_homotopicWith _ _ _
    ⟨{ toFun := fun c => u (F (c.1, turnMap (dualHeight h) c.2))
       map_zero_left := fun ζ => by simp [h0]
       map_one_left := fun ζ => by simp [h1]
       prop' := fun s => ?_ }⟩
  have hs := hF s
  rw [show (1 - (s : ℝ)) * l + s * l = l by ring, show (1 - (s : ℝ)) * m + s * m = m by ring] at hs
  exact boundaryIn_turn hh (hs.boundaryIn_comp hu)

/-- The turned class, read at the height one. -/
def turnClass : RectangleClass Ta Tb Tc Td x y z v → RectangleClass Tb Tc Td Ta y z v x :=
  Quot.lift
    (fun a => rectangleClassAt (tanh_heights (dualHeight_pos one_pos)) _
      (boundaryIn_turn one_pos
        ((exists_isRectangleMap (tanh_heights one_pos) standardHeights).choose_spec.boundaryIn_comp
          a.2)))
    fun a b hab => by
      obtain ⟨H⟩ := hab
      set p := (exists_isRectangleMap (tanh_heights one_pos) standardHeights).choose
      exact rectangleClassAt_eq_of_homotopicWith _ _ _
        ⟨{ toFun := fun c => H (c.1, p (turnMap (dualHeight 1) c.2))
           map_zero_left := fun ζ => H.apply_zero _
           map_one_left := fun ζ => H.apply_one _
           prop' := fun s => boundaryIn_turn one_pos
             ((exists_isRectangleMap (tanh_heights one_pos)
               standardHeights).choose_spec.boundaryIn_comp (H.prop' s)) }⟩

/-- **The turned class of a rectangle of any height** is the class of the turned rectangle. -/
theorem turnClass_rectangleClassAt {h : ℝ} (hh : 0 < h) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u) :
    turnClass (rectangleClassAt (tanh_heights hh) u hu) =
      rectangleClassAt (tanh_heights (dualHeight_pos hh)) (u.comp (turnMap (dualHeight h)))
        (boundaryIn_turn hh hu) := by
  set H : C(unitInterval, ℝ) := ⟨fun s => (1 - (s : ℝ)) * h + (s : ℝ), by fun_prop⟩
  have hH : ∀ s, 0 < H s := fun s => by
    rcases eq_or_lt_of_le s.2.2 with e | e
    · simp [H, e]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 e) hh) s.2.1
  set M : C(unitInterval, ℝ) := ⟨fun s => Real.tanh (π * H s), continuous_tanh'.comp (by fun_prop)⟩
  obtain ⟨F, hF⟩ := exists_rectangleMapFamily (.const unitInterval 0) M (.const unitInterval 0)
    (.const unitInterval (Real.tanh (π * h))) (fun s => tanh_heights (hH s)) fun _ => tanh_heights hh
  simp only [ContinuousMap.const_apply] at hF
  set K : C(unitInterval, ℝ) := ⟨fun s => dualHeight (H s),
    contDiffOn_dualHeight.continuousOn.comp_continuous H.continuous hH⟩
  have hT : Continuous fun c : unitInterval × closedBall (0 : ℂ) 1 => turnMap (K c.1) c.2 :=
    ContinuousEval.continuous_eval.comp
      ((continuous_turnMap.comp (K.continuous.comp continuous_fst)).prodMk continuous_snd)
  have hbd : ∀ s, BoundaryIn
      (rectangleBoundary 0 (Real.tanh (π * K s)) Tb Tc Td Ta y z v x)
      ((u.comp ⟨fun ζ => F (s, ζ), by fun_prop⟩).comp (turnMap (K s))) :=
    fun s => boundaryIn_turn (hH s) ((hF s).boundaryIn_comp hu)
  have key := rectangleClassAt_eq_of_family (.const unitInterval 0)
    ⟨fun s => Real.tanh (π * K s), continuous_tanh'.comp (by fun_prop)⟩
    (fun s => tanh_heights (dualHeight_pos (hH s)))
    ⟨fun c => u (F (c.1, turnMap (K c.1) c.2)),
      u.continuous.comp (F.continuous.comp (continuous_fst.prodMk hT))⟩ hbd
  simp only [ContinuousMap.const_apply, ContinuousMap.coe_mk] at key
  have e0 : H 0 = h := by simp [H]
  have e1 : H 1 = 1 := by simp [H]
  -- the two ends of the family
  have hid : IsRectangleMap 0 (Real.tanh (π * h)) 0 (Real.tanh (π * h))
      (ContinuousMap.id (closedBall (0 : ℂ) 1)) :=
    ⟨keepsSides_id, (tanh_heights hh).2.1.le, fun _ _ _ h => h, fun _ _ _ h h' => ⟨h, h'⟩,
      fun _ _ _ h => h⟩
  have h0F := hF 0
  have h1F := hF 1
  simp only [M, ContinuousMap.coe_mk, e0, e1] at h0F h1F
  calc turnClass (rectangleClassAt (tanh_heights hh) u hu)
      = rectangleClassAt (tanh_heights (dualHeight_pos one_pos)) _
          (boundaryIn_turn one_pos (h1F.boundaryIn_comp hu)) :=
        rectangleClassAt_turn_eq one_pos hu
          ((exists_isRectangleMap standardHeights (tanh_heights hh)).choose_spec.comp
            (exists_isRectangleMap (tanh_heights one_pos) standardHeights).choose_spec) h1F
    _ = rectangleClassAt (tanh_heights (dualHeight_pos hh)) _
          (boundaryIn_turn hh (h0F.boundaryIn_comp hu)) := by
        convert key.symm using 2 <;> simp only [K, ContinuousMap.coe_mk, e0, e1] <;> rfl
    _ = _ := rectangleClassAt_turn_eq hh hu h0F hid

/-- Every class is that of a rectangle of height one. -/
theorem exists_rectangleClassAt_one (R : RectangleClass Ta Tb Tc Td x y z v) :
    ∃ (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * 1)) Ta Tb Tc Td x y z v) u),
      rectangleClassAt (tanh_heights one_pos) u hu = R := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep R
  have hq := (exists_isRectangleMap (tanh_heights one_pos) standardHeights).choose_spec
  refine ⟨_, hq.boundaryIn_comp a.2, ?_⟩
  rw [rectangleClassAt_comp (tanh_heights one_pos) standardHeights hq a.2,
    rectangleClassAt_standard a.2]

/-! ### Four turns -/

/-- Two turns in the half plane are an involution. -/
theorem rectangleTurn_four {h : ℝ} (hh : 0 < h) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    rectangleTurn (dualHeight h) (rectangleTurn h (rectangleTurn (dualHeight h)
      (rectangleTurn h ζ))) = ζ := by
  set k := dualHeight h
  have e : ∀ {k' : ℝ} {w : ℂ}, ‖w‖ < 1 → ‖rectangleTurn k' w‖ < 1 ∧ rectangleTurn k' w ≠ -I ∧
      halfPlanePoint (rectangleTurn k' w) =
        1 - (Real.exp (-(π * k')) : ℂ) / halfPlanePoint w := fun {k' w} hw =>
    have hne : ∀ c : ℂ, ‖c‖ = 1 → w ≠ c := fun c hc h' => by simp [h', hc] at hw
    ⟨norm_rectangleTurn_lt k' hw, halfPlanePoint_rectangleTurn k' hw.le
      (hne _ (by simp)) (hne _ (by simp))⟩
  obtain ⟨n1, -, g1⟩ := e (k' := h) hζ
  obtain ⟨n2, -, g2⟩ := e (k' := k) n1
  obtain ⟨n3, -, g3⟩ := e (k' := h) n2
  obtain ⟨n4, m4, g4⟩ := e (k' := k) n3
  have hp : ∀ {w : ℂ}, ‖w‖ < 1 → halfPlanePoint w ≠ 0 := fun {w} hw h0 => by
    have := im_halfPlanePoint_pos hw
    simp [h0] at this
  refine eq_of_halfPlanePoint_eq m4 (fun e' => by simp [e'] at hζ) ?_
  have hζ0 := hp hζ
  have q1 := hp n1
  have q2 := hp n2
  have q3 := hp n3
  have hk : (Real.exp (-(π * k)) : ℂ) = 1 - (Real.exp (-(π * h)) : ℂ) := by
    rw [exp_neg_dualHeight hh, ofReal_sub, ofReal_one]
  rw [hk] at g2 g4
  rw [g4]
  set b : ℂ := (Real.exp (-(π * h)) : ℂ)
  set w := halfPlanePoint ζ
  have hb : b ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [one_sub_div hζ0] at g1
  have hwb : w - b ≠ 0 := fun e' => q1 (by rw [g1, e', zero_div])
  have f2 : halfPlanePoint (rectangleTurn k (rectangleTurn h ζ)) = b * (w - 1) / (w - b) := by
    rw [g2, g1, div_div_eq_mul_div, one_sub_div hwb]
    ring
  have hw1 : w - 1 ≠ 0 := fun e' => q2 (by rw [f2, e', mul_zero, zero_div])
  have f3 : halfPlanePoint (rectangleTurn h (rectangleTurn k (rectangleTurn h ζ))) =
      -(1 - b) / (w - 1) := by
    rw [g3, f2, div_div_eq_mul_div, mul_div_mul_left _ _ hb, one_sub_div hw1]
    ring
  have h1b : 1 - b ≠ 0 := fun e' => q3 (by rw [f3, e', neg_zero, zero_div])
  rw [f3, div_div_eq_mul_div]
  field_simp
  ring

/-- Four turns of maps of the disc are the identity. -/
theorem turnMap_four {h : ℝ} (hh : 0 < h) :
    (turnMap (dualHeight h)).comp ((turnMap h).comp ((turnMap (dualHeight h)).comp (turnMap h))) =
      ContinuousMap.id (closedBall (0 : ℂ) 1) := by
  refine ContinuousMap.ext fun ζ => Subtype.ext ?_
  have hc : ∀ k : ℝ, ContinuousOn (rectangleTurn k) (closedBall 0 1) := fun k =>
    contDiffOn_rectangleTurn.continuousOn.comp (f := fun z : ℂ => (k, z))
      (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨mem_univ _, hz⟩
  have hm : ∀ k : ℝ, MapsTo (rectangleTurn k) (closedBall 0 1) (closedBall 0 1) := fun k z hz =>
    mem_closedBall_zero_iff.2 (norm_rectangleTurn_le k (mem_closedBall_zero_iff.1 hz))
  have key : EqOn (fun ζ => rectangleTurn (dualHeight h) (rectangleTurn h
      (rectangleTurn (dualHeight h) (rectangleTurn h ζ)))) id (closedBall 0 1) := by
    refine EqOn.of_subset_closure (fun z hz => rectangleTurn_four hh (mem_ball_zero_iff.1 hz))
      ((hc _).comp ((hc _).comp ((hc _).comp (hc _) (hm _)) ((hm _).comp (hm _)))
        ((hm _).comp ((hm _).comp (hm _)))) continuousOn_id ball_subset_closedBall ?_
    rw [closure_ball 0 one_ne_zero]
  exact key ζ.2

/-- A height and a map, turned. -/
def turnPair (p : ℝ × C(closedBall (0 : ℂ) 1, X)) : ℝ × C(closedBall (0 : ℂ) 1, X) :=
  (dualHeight p.1, p.2.comp (turnMap (dualHeight p.1)))

/-- Four turns of a rectangle are the identity. -/
theorem turnPair_four {p : ℝ × C(closedBall (0 : ℂ) 1, X)} (hp : 0 < p.1) :
    turnPair (turnPair (turnPair (turnPair p))) = p := by
  obtain ⟨h, u⟩ := p
  have e : dualHeight (dualHeight h) = h := dualHeight_dualHeight hp
  have two (v : C(closedBall (0 : ℂ) 1, X)) : turnPair (turnPair (h, v)) =
      (h, (v.comp (turnMap (dualHeight h))).comp (turnMap h)) :=
    Prod.ext e (congrArg (fun k => (v.comp (turnMap (dualHeight h))).comp (turnMap k)) e)
  rw [two, two]
  refine Prod.ext rfl ?_
  change (((u.comp _).comp _).comp _).comp _ = u
  rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, turnMap_four hp,
    ContinuousMap.comp_id]

/-- The class depends only on the pair of the height and the map. -/
theorem rectangleClassAt_congr_pair {p q : ℝ × C(closedBall (0 : ℂ) 1, X)} (e : p = q)
    (hp : 0 < p.1) (hq : 0 < q.1)
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * p.1)) Ta Tb Tc Td x y z v) p.2)
    (hu' : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * q.1)) Ta Tb Tc Td x y z v) q.2) :
    rectangleClassAt (tanh_heights hp) p.2 hu = rectangleClassAt (tanh_heights hq) q.2 hu' := by
  subst e
  rfl

/-- Four turns of a class are the identity. -/
theorem turnClass_four (R : RectangleClass Ta Tb Tc Td x y z v) :
    turnClass (turnClass (turnClass (turnClass R))) = R := by
  obtain ⟨u, hu, rfl⟩ := exists_rectangleClassAt_one R
  have h1 := dualHeight_pos one_pos
  have h2 := dualHeight_pos h1
  have h3 := dualHeight_pos h2
  rw [turnClass_rectangleClassAt one_pos, turnClass_rectangleClassAt h1,
    turnClass_rectangleClassAt h2, turnClass_rectangleClassAt h3]
  exact rectangleClassAt_congr_pair (p := turnPair (turnPair (turnPair (turnPair (1, u)))))
    (q := (1, u)) (turnPair_four one_pos) (dualHeight_pos h3) one_pos _ hu

/-- **The turn is a bijection of classes.** -/
theorem turnClass_bijective :
    Function.Bijective
      (turnClass : RectangleClass Ta Tb Tc Td x y z v → RectangleClass Tb Tc Td Ta y z v x) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun R => turnClass (turnClass (turnClass R)), turnClass_four, turnClass_four⟩

/-! ### Spaces of rectangles -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]

/-- A holomorphic rectangle is one for data that agree with its own on the disc. -/
theorem IsHolomorphicRectangle.congr {h : ℝ}
    {J₀ J₁ : ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q} {f₀ f₁ : ℂ → X}
    (hf : IsHolomorphicRectangle Ta Tb Tc Td h J₀ f₀) (hJ : EqOn J₁ J₀ (ball 0 1))
    (he : EqOn f₁ f₀ (closedBall 0 1)) : IsHolomorphicRectangle Ta Tb Tc Td h J₁ f₁ where
  height_nonneg := hf.height_nonneg
  sq w hw := by rw [hJ hw]; exact hf.sq w hw
  smooth := hf.smooth.congr fun w hw => he hw.1
  holomorphic w hw := by
    have hev : f₁ =ᶠ[nhds w] f₀ := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)
      fun a ha => he (ball_subset_closedBall ha)
    rw [hJ hw, hev.mfderiv_eq, hev.eq_of_nhds]
    exact hf.holomorphic w hw
  edge_right w hn hr := by
    rw [he (mem_closedBall_zero_iff.2 hn.le)]
    exact hf.edge_right w hn hr
  edge_lower t ht := by
    rw [he (mem_closedBall_zero_iff.2 (norm_stripMap_le (by simp) (by simp)))]
    exact hf.edge_lower t ht
  edge_middle t ht ht' := by
    rw [he (mem_closedBall_zero_iff.2 (norm_stripMap_le (by simp) (by simp)))]
    exact hf.edge_middle t ht ht'
  edge_upper t ht := by
    rw [he (mem_closedBall_zero_iff.2 (norm_stripMap_le (by simp) (by simp)))]
    exact hf.edge_upper t ht

variable {J : ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **A turned rectangle of a family is one of the turned family** in the turned class. -/
theorem turnPair_mem {R : RectangleClass Ta Tb Tc Td x y z v}
    {p : ℝ × C(closedBall (0 : ℂ) 1, X)} (hp : p ∈ rectangleModuli J R) :
    turnPair p ∈ rectangleModuli (turnedFamily J) (turnClass R) := by
  obtain ⟨hh, hu, hf, rfl⟩ := hp
  refine ⟨dualHeight_pos hh, boundaryIn_turn hh hu, ?_, (turnClass_rectangleClassAt hh hu).symm⟩
  have hv : ∀ (c : ℂ) (hc : ‖c‖ = 1), diskExtension p.2 c ∈ rectangleBoundary 0
      (Real.tanh (π * p.1)) Ta Tb Tc Td x y z v ⟨c, mem_closedBall_zero_iff.2 hc.le⟩ :=
    fun c hc => by
      rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hc.le)]
      exact hu _ hc
  have hbot := (hv (-I) (by simp)).2.2.2.2.2.1
  have htop := (hv I (by simp)).2.2.2.2.2.2.2
  refine ((hf.turn hh ?_ ?_).congr (fun w _ => ?_) fun w hw => ?_)
  · exact hbot (by simp) (by simp)
  · exact htop (by simp) (by simp [(Real.tanh_lt_one _).le])
  · simp [turnPair, turnedFamily, dualHeight_dualHeight hh]
  · have hw' := norm_rectangleTurn_le (dualHeight p.1) (mem_closedBall_zero_iff.1 hw)
    simp only [turnPair, diskExtension, Function.comp_apply, dif_pos hw,
      dif_pos (mem_closedBall_zero_iff.2 hw'), ContinuousMap.comp_apply]
    rfl

/-- Three turns of a turned rectangle are the rectangle of the family. -/
theorem turnPair_three_mem {R : RectangleClass Ta Tb Tc Td x y z v}
    {p : ℝ × C(closedBall (0 : ℂ) 1, X)}
    (hp : p ∈ rectangleModuli (turnedFamily J) (turnClass R)) :
    turnPair (turnPair (turnPair p)) ∈ rectangleModuli J R := by
  obtain ⟨hh, hu, hf, hR⟩ := turnPair_mem (turnPair_mem (turnPair_mem hp))
  refine ⟨hh, hu, hf.congr (fun w hw => ?_) fun _ _ => rfl, hR.trans (turnClass_four R)⟩
  have hn := mem_ball_zero_iff.1 hw
  have hq := hp.1
  have e4 := rectangleTurn_four (dualHeight_pos hq) hn
  rw [dualHeight_dualHeight hq] at e4
  simp only [turnPair, turnedFamily, dualHeight_dualHeight hq, e4]

/-- Turning depends continuously on a rectangle. -/
theorem continuous_turnPair (R : RectangleClass Ta Tb Tc Td x y z v) :
    Continuous fun a : rectangleModuli J R => turnPair a.1 :=
  (contDiffOn_dualHeight.continuousOn.comp_continuous continuous_height height_pos_of_mem).prodMk
    continuous_turnedRectangle

/-- **The rectangles of a family are those of the turned family in the turned class.** -/
def turnHomeomorph (R : RectangleClass Ta Tb Tc Td x y z v) :
    rectangleModuli J R ≃ₜ rectangleModuli (turnedFamily J) (turnClass R) where
  toFun a := ⟨turnPair a.1, turnPair_mem a.2⟩
  invFun b := ⟨turnPair (turnPair (turnPair b.1)), turnPair_three_mem b.2⟩
  left_inv a := Subtype.ext (turnPair_four a.2.1)
  right_inv b := Subtype.ext (turnPair_four b.2.1)
  continuous_toFun := (continuous_turnPair R).subtype_mk _
  continuous_invFun := ((continuous_turnPair (turnClass (turnClass (turnClass R)))).comp
    (((continuous_turnPair (turnClass (turnClass R))).comp
      ((continuous_turnPair (turnClass R)).subtype_mk fun b => turnPair_mem b.2)).subtype_mk
        fun b => turnPair_mem (turnPair_mem b.2))).subtype_mk _

/-- Its values. -/
@[simp] theorem coe_turnHomeomorph (R : RectangleClass Ta Tb Tc Td x y z v)
    (a : rectangleModuli J R) : (turnHomeomorph R a : ℝ × C(closedBall (0 : ℂ) 1, X)) =
      turnPair a.1 := rfl

end FloerAnalysis
