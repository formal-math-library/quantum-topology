/-
A homology cylinder which is not the product: the side turned once.
-/
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Identity
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistWinding
import Canon.Lemmas.FiniteTypeFoundations.Topology.Composite
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The product with the side turned once

The boundary of the square is turned by one full turn as the height runs from `-1` to `1`.  The
product with its boundary parametrisation changed by this turn has the same two ends, so it is a
homology cylinder.  It is not equivalent to the product: a loop at the rim would then be homotopic
to its conjugate by the rim.  The double cover given by the angle round the core of one handle
tells the two apart, as the two lifts of the rim wind opposite ways across a band of one sheet.

## Main results

* `FiniteTypeFoundations.exists_sideTurned`: a homology cylinder not equivalent to the product.
* `FiniteTypeFoundations.exists_sideTurned_square`: nor is its square equivalent to itself.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations.SideTwist

open HandleTwist

variable {g : ℕ}

/-- The first two coordinates as a complex number. -/
def planar (q : Space) : ℂ :=
  ⟨q 0, q 1⟩

/-- The norm whose unit sphere is the boundary of the square. -/
def squareNorm (w : ℂ) : ℝ :=
  max |w.re| |w.im|

/-- The point of the boundary of the square on the ray of `w`. -/
def toSquare (w : ℂ) : ℂ :=
  w / (squareNorm w : ℂ)

theorem squareNorm_pos {w : ℂ} (hw : w ≠ 0) : 0 < squareNorm w := by
  by_contra h
  have h1 : |w.re| ≤ 0 := (le_max_left _ _).trans (not_lt.1 h)
  have h2 : |w.im| ≤ 0 := (le_max_right _ _).trans (not_lt.1 h)
  exact hw (Complex.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2))

theorem squareNorm_smul {c : ℝ} (hc : 0 ≤ c) (w : ℂ) :
    squareNorm ((c : ℂ) * w) = c * squareNorm w := by
  simp [squareNorm, abs_mul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]

theorem squareNorm_toSquare {w : ℂ} (hw : w ≠ 0) : squareNorm (toSquare w) = 1 := by
  rw [toSquare, div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv,
    squareNorm_smul (inv_nonneg.2 (squareNorm_pos hw).le), inv_mul_cancel₀ (squareNorm_pos hw).ne']

theorem toSquare_smul {c : ℝ} (hc : 0 < c) (w : ℂ) : toSquare ((c : ℂ) * w) = toSquare w := by
  rw [toSquare, toSquare, squareNorm_smul hc.le, Complex.ofReal_mul,
    mul_div_mul_left _ _ (by exact_mod_cast hc.ne')]

theorem toSquare_of_squareNorm {w : ℂ} (hw : squareNorm w = 1) : toSquare w = w := by
  simp [toSquare, hw]

theorem ne_zero_of_squareNorm {w : ℂ} (hw : squareNorm w = 1) : w ≠ 0 := by
  rintro rfl
  simp [squareNorm] at hw

/-- The point with planar part `w` at height `z`. -/
def point (w : ℂ) (z : ℝ) : Space :=
  !₂[w.re, w.im, z]

theorem point_planar (q : Space) : point (planar q) (q 2) = q := by
  ext k; fin_cases k <;> simp [point, planar]

theorem planar_point (w : ℂ) (z : ℝ) : planar (point w z) = w := by
  simp [point, planar]

/-- The turn of the boundary of the square by the angle `α`, at every height. -/
def rimTurn (α : ℝ) (q : Space) : Space :=
  point (toSquare (planar q * (Circle.exp α : ℂ))) (q 2)

theorem rimTurn_apply_two (α : ℝ) (q : Space) : rimTurn α q 2 = q 2 := by
  simp [rimTurn, point]

theorem squareNorm_planar {q : Space} (hq : q ∈ sideFaces) : squareNorm (planar q) = 1 :=
  hq.1

theorem planar_mul_ne_zero {q : Space} (hq : q ∈ sideFaces) (α : ℝ) :
    planar q * (Circle.exp α : ℂ) ≠ 0 :=
  mul_ne_zero (ne_zero_of_squareNorm hq.1) (Circle.coe_ne_zero _)

theorem rimTurn_mem {q : Space} (hq : q ∈ sideFaces) (α : ℝ) : rimTurn α q ∈ sideFaces := by
  refine ⟨?_, by rw [rimTurn_apply_two]; exact hq.2⟩
  have h := squareNorm_toSquare (planar_mul_ne_zero hq α)
  simpa [rimTurn, point, squareNorm] using h

theorem rimTurn_rimTurn {q : Space} (hq : q ∈ sideFaces) (α β : ℝ) :
    rimTurn α (rimTurn β q) = rimTurn (α + β) q := by
  have hc : 0 < (squareNorm (planar q * (Circle.exp β : ℂ)))⁻¹ :=
    inv_pos.2 (squareNorm_pos (planar_mul_ne_zero hq β))
  have h : toSquare (planar q * (Circle.exp β : ℂ)) * (Circle.exp α : ℂ) =
      (((squareNorm (planar q * (Circle.exp β : ℂ)))⁻¹ : ℝ) : ℂ) *
        (planar q * (Circle.exp (α + β) : ℂ)) := by
    rw [toSquare, Circle.exp_add, Circle.coe_mul, Complex.ofReal_inv]
    ring
  rw [rimTurn, rimTurn_apply_two, rimTurn, planar_point, h, toSquare_smul hc, rimTurn]

theorem rimTurn_two_pi_mul {q : Space} (hq : q ∈ sideFaces) (n : ℤ) :
    rimTurn (n * (2 * Real.pi)) q = q := by
  rw [rimTurn, show Circle.exp (n * (2 * Real.pi)) = 1 by simp, Circle.coe_one, mul_one,
    toSquare_of_squareNorm (squareNorm_planar hq), point_planar]

/-- The map of the model which turns the side by `σ` full turns. -/
def turnSide (σ : ℤ) (p : modelSurface g g) : modelSurface g g :=
  open Classical in
  if h : (p : Space) ∈ sideFaces then
    ⟨rimTurn (σ * (Real.pi * ((p : Space) 2 + 1))) p, Or.inl (Or.inr (rimTurn_mem h _))⟩
  else p

/-- The top and the bottom of the model. -/
def endsPart (g : ℕ) : Set (modelSurface g g) :=
  {p | (p : Space) ∈ (· + vertical) '' standardSurface g} ∪
    {p | (p : Space) ∈ (· - vertical) '' standardSurface g}

theorem turnSide_of_mem_endsPart (σ : ℤ) {p : modelSurface g g} (hp : p ∈ endsPart g) :
    turnSide σ p = p := by
  rw [turnSide]
  split_ifs with h
  · have hb := abs_le.1 h.2
    have hn : (p : Space) 2 = 1 ∨ (p : Space) 2 = -1 := by
      rcases hp with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
      · have hc : (p : Space) 2 = x 2 + 1 := by rw [← e]; simp [vertical]
        exact Or.inl (by linarith [hx.2.2.1])
      · have hc : (p : Space) 2 = x 2 - 1 := by rw [← e]; simp [vertical]
        have hr : x 2 = 0 := apply_two_of_rim hx (by
          have := h.1; rw [← e] at this; simpa [vertical] using this)
        exact Or.inr (by linarith)
    apply Subtype.ext
    show rimTurn _ (p : Space) = p
    rcases hn with hn | hn <;> rw [hn]
    · convert rimTurn_two_pi_mul h σ using 2
      ring
    · simpa using rimTurn_two_pi_mul h 0
  · rfl

theorem continuous_turnSide (σ : ℤ) :
    Continuous (turnSide σ : modelSurface g g → modelSurface g g) := by
  have hcl : ∀ f : Space → Space, Continuous f →
      IsClosed {p : modelSurface g g | (p : Space) ∈ f '' standardSurface g} := fun f hf =>
    ((isCompact_standardSurface g).image hf).isClosed.preimage continuous_subtype_val
  rw [← continuousOn_univ, show (univ : Set (modelSurface g g)) =
    {p : modelSurface g g | (p : Space) ∈ sideFaces} ∪ endsPart g from (eq_univ_of_forall fun p => by
      rcases p.2 with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)).symm]
  refine ContinuousOn.union_of_isClosed ?_
    (continuousOn_id.congr fun p hp => turnSide_of_mem_endsPart σ hp)
    (isClosed_sideFaces.preimage continuous_subtype_val)
    ((hcl _ (continuous_add_const vertical)).union (hcl _ (continuous_sub_right vertical)))
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : ∀ k, Continuous fun p : {p : modelSurface g g | (p : Space) ∈ sideFaces} =>
      ((p : modelSurface g g) : Space) k := fun k =>
    (EuclideanSpace.proj (k : Fin 3)).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  let w : {p : modelSurface g g | (p : Space) ∈ sideFaces} → ℂ := fun p =>
    planar ((p : modelSurface g g) : Space) *
      (Circle.exp (σ * (Real.pi * (((p : modelSurface g g) : Space) 2 + 1))) : ℂ)
  have hw : Continuous w :=
    (Complex.equivRealProdCLM.symm.continuous.comp ((hc 0).prodMk (hc 1))).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul (continuous_const.mul ((hc 2).add continuous_const)))))
  have hn : Continuous fun p => squareNorm (w p) :=
    ((Complex.continuous_re.comp hw).abs).max (Complex.continuous_im.comp hw).abs
  have hs : Continuous fun p => toSquare (w p) :=
    hw.div (Complex.continuous_ofReal.comp hn) fun p =>
      Complex.ofReal_ne_zero.2 (squareNorm_pos (planar_mul_ne_zero p.2 _)).ne'
  refine continuous_induced_rng.2 ((show Continuous fun p : {p : modelSurface g g |
    (p : Space) ∈ sideFaces} => point (toSquare (w p)) (((p : modelSurface g g) : Space) 2) by
      have := hc 2
      unfold point
      fun_prop).congr fun p => ?_)
  show _ = ((turnSide σ p.1 : modelSurface g g) : Space)
  rw [turnSide, dif_pos (show ((p.1 : modelSurface g g) : Space) ∈ sideFaces from p.2)]
  rfl

theorem turnSide_turnSide (σ : ℤ) (p : modelSurface g g) :
    turnSide σ (turnSide (-σ) p) = p := by
  by_cases h : (p : Space) ∈ sideFaces
  · rw [show turnSide (-σ) p = ⟨rimTurn _ p, Or.inl (Or.inr (rimTurn_mem h _))⟩ from dif_pos h,
      turnSide, dif_pos (rimTurn_mem h _)]
    apply Subtype.ext
    show rimTurn _ (rimTurn _ (p : Space)) = p
    rw [rimTurn_apply_two, rimTurn_rimTurn h]
    simpa using rimTurn_two_pi_mul h 0
  · rw [show turnSide (-σ) p = p from dif_neg h, turnSide, dif_neg h]

/-- The turn of the side as a homeomorphism of the model. -/
def turnHomeomorph (g : ℕ) : modelSurface g g ≃ₜ modelSurface g g where
  toFun := turnSide 1
  invFun := turnSide (-1)
  left_inv p := by simpa using turnSide_turnSide (-1) p
  right_inv := turnSide_turnSide 1
  continuous_toFun := continuous_turnSide 1
  continuous_invFun := continuous_turnSide (-1)

/-! ### The winding that tells the turned product apart -/

/-- The angle round the core of handle `i`, cut along the negative axis. -/
def cutAngle (i : Fin g) (q : Space) : ℝ :=
  (position i q).arg

theorem exp_cutAngle (i : Fin g) (x : standardSurface g) :
    Circle.exp (cutAngle i x) = angleMap i x := by
  apply Subtype.ext
  show (Circle.exp _ : ℂ) = position i x / ‖position i x‖
  rw [Circle.coe_exp, eq_div_iff (by simp [position_ne_zero i x]), mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I _

theorem continuous_position (i : Fin g) : Continuous (position i) := by
  have h : Continuous fun q : Space => radius i q - 1 / 4 :=
    (Real.continuous_sqrt.comp (((continuous_handleCoord i).pow 2).add
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow 2))).sub continuous_const
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (h.prodMk (EuclideanSpace.proj (1 : Fin 3)).continuous)

/-- The rim point in the direction `β`. -/
def rimPoint (g : ℕ) (β : ℝ) : standardSurface g :=
  ⟨point (toSquare (Circle.exp β : ℂ)) 0, by
    have h : point (toSquare (Circle.exp β : ℂ)) 0 ∈ sideFaces :=
      ⟨by simpa [point, squareNorm] using squareNorm_toSquare (Circle.coe_ne_zero (Circle.exp β)),
        by simp [point]⟩
    simpa [point] using sideFaces_sub_mem g h⟩

theorem continuous_rimPoint (g : ℕ) : Continuous (rimPoint g) := by
  refine Continuous.subtype_mk ?_ _
  have hw : Continuous fun β : ℝ => (Circle.exp β : ℂ) :=
    continuous_subtype_val.comp Circle.exp.continuous
  have hn : Continuous fun β : ℝ => squareNorm (Circle.exp β : ℂ) :=
    ((Complex.continuous_re.comp hw).abs).max (Complex.continuous_im.comp hw).abs
  have hs : Continuous fun β : ℝ => toSquare (Circle.exp β : ℂ) :=
    hw.div (Complex.continuous_ofReal.comp hn) fun β =>
      Complex.ofReal_ne_zero.2 (squareNorm_pos (Circle.coe_ne_zero _)).ne'
  unfold point
  fun_prop

theorem rimPoint_apply_one_nonneg (β : ℝ) :
    0 ≤ (rimPoint g β : Space) 1 ↔ 0 ≤ Real.sin β := by
  simp [rimPoint, point, toSquare, Complex.div_ofReal_im, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im, div_nonneg_iff]
  exact ⟨fun h => h.elim (·.1) fun h' => absurd h'.2
    (squareNorm_pos (Complex.exp_ne_zero _)).not_ge,
    fun h => Or.inl ⟨h, (squareNorm_pos (Complex.exp_ne_zero _)).le⟩⟩

theorem one_le_abs_handleCoord_of_rim (i : Fin g) {q : Space} (h : |q 0| = 1) :
    1 ≤ |handleCoord g i q| ∧ (q 0 = 1 → 1 ≤ handleCoord g i q) ∧
      (q 0 = -1 → handleCoord g i q ≤ -1) := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hp : q 0 = 1 → 1 ≤ handleCoord g i q := fun e => by rw [handleCoord, e]; linarith
  have hm : q 0 = -1 → handleCoord g i q ≤ -1 := fun e => by rw [handleCoord, e]; linarith
  refine ⟨?_, hp, hm⟩
  rcases (abs_eq zero_le_one).1 h with e | e
  · exact (hp e).trans (le_abs_self _)
  · exact le_trans (by linarith [hm e]) (neg_le_abs _)

theorem position_rimPoint_mem_slitPlane (i : Fin g) (β : ℝ) :
    position i (rimPoint g β) ∈ Complex.slitPlane := by
  by_cases h : (rimPoint g β : Space) 1 = 0
  · refine Or.inl ?_
    have hn := squareNorm_toSquare (Circle.coe_ne_zero (Circle.exp β))
    have h0 : |(rimPoint g β : Space) 0| = 1 := by
      have : (toSquare (Circle.exp β : ℂ)).im = 0 := by simpa [rimPoint, point] using h
      have hm : max |(toSquare (Circle.exp β : ℂ)).re| |(toSquare (Circle.exp β : ℂ)).im| = 1 := hn
      rw [this, abs_zero, max_eq_left (abs_nonneg _)] at hm
      simpa [rimPoint, point] using hm
    have h2 : |handleCoord g i (rimPoint g β)| ≤ radius i (rimPoint g β) :=
      Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    show 0 < radius i (rimPoint g β) - 1 / 4
    linarith [(one_le_abs_handleCoord_of_rim i h0).1]
  · exact Or.inr h

/-- The step from `0` to `1` across the band `|X| < 1/10`. -/
def bandStep (X : ℝ) : ℝ :=
  max 0 (min 1 (5 * X + 1 / 2))

theorem exp_bandStep {X : ℝ} (h : 1 / 10 ≤ |X|) : Circle.exp (2 * Real.pi * bandStep X) = 1 := by
  rcases le_abs.1 h with h | h
  · rw [bandStep, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one, Circle.exp_two_pi]
  · rw [bandStep, max_eq_left (min_le_of_right_le (by linarith)), mul_zero, Circle.exp_zero]

/-- Over the band of handle `i` the surface is the square or high on the handle. -/
theorem eq_zero_or_lt_of_band (i : Fin g) {q : Space} (hq : q ∈ standardSurface g)
    (h : |handleCoord g i q| < 1 / 10) : q 2 = 0 ∨ 1 / 10 < q 2 := by
  rcases hq.2.2.2 with ⟨hz, -⟩ | ⟨j, hj⟩
  · exact Or.inl hz
  · refine Or.inr ?_
    by_cases hji : j = i
    · subst hji
      have hr : 1 / 6 ≤ radius j q := by
        rw [coreDistSq_eq] at hj
        nlinarith [sq_nonneg (q 1), Real.sqrt_nonneg (handleCoord g j q ^ 2 + q 2 ^ 2)]
      have hs : radius j q ^ 2 = handleCoord g j q ^ 2 + q 2 ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith [sq_abs (handleCoord g j q), abs_nonneg (handleCoord g j q), hq.2.2.1]
    · have h1 := one_le_abs_handleCoord_add (Ne.symm hji) q
      have h2 := abs_handleCoord_le_of_coreDistSq_le hj.le
      linarith

/-- The step across the band on the sheet where half the lifted angle has non-negative sine. -/
def sheetMap (i : Fin g) (q : Space) (Θ : ℝ) : Circle :=
  open Classical in
  if q 2 ≤ 1 / 10 ∧ 0 ≤ Real.sin (Θ / 2) then
    Circle.exp (2 * Real.pi * bandStep (handleCoord g i q)) else 1

theorem continuous_sheetMap {A : Type*} [TopologicalSpace A] (i : Fin g)
    {H : A → standardSurface g} {Θ : A → ℝ} (hH : Continuous H) (hΘ : Continuous Θ)
    (h : ∀ a, Circle.exp (Θ a) = angleMap i (H a)) :
    Continuous fun a => sheetMap i (H a) (Θ a) := by
  have hq : Continuous fun a => (H a : Space) := continuous_subtype_val.comp hH
  have hz : Continuous fun a => (H a : Space) 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp hq
  have hs : Continuous fun a => Real.sin (Θ a / 2) :=
    Real.continuous_sin.comp (hΘ.div_const 2)
  refine Continuous.if (fun a ha => ?_) ?_ continuous_const
  · refine exp_bandStep (not_lt.1 fun hX => ?_)
    have hX' := eq_zero_or_lt_of_band i (H a).2 hX
    rcases (frontier_inter_subset {a | (H a : Space) 2 ≤ 1 / 10}
      {a | 0 ≤ Real.sin (Θ a / 2)}) ha with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have : (H a : Space) 2 = 1 / 10 := frontier_le_subset_eq hz continuous_const h1
      rcases hX' with e | e <;> linarith
    · have hz' : (H a : Space) 2 ≤ 1 / 10 := (closure_le_eq hz continuous_const) ▸ h1 |>.trans le_rfl
      have hs0 : 0 = Real.sin (Θ a / 2) := frontier_le_subset_eq continuous_const hs h2
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs0.symm
      have he : angleMap i (H a) = 1 := by
        rw [← h a, Circle.exp_eq_one]; exact ⟨n, by linarith⟩
      have hp : 0 ≤ (position i (H a)).re := by
        have hne : ‖position i (H a)‖ ≠ 0 := by simp [position_ne_zero i (H a)]
        have := congrArg Subtype.val he
        rw [Circle.coe_one] at this
        have e : position i (H a) = ‖position i (H a)‖ := by
          refine (div_eq_one_iff_eq ?_).1 this
          exact_mod_cast hne
        rw [e, Complex.ofReal_re]
        exact norm_nonneg _
      change 0 ≤ radius i (H a : Space) - 1 / 4 at hp
      rw [radius, hX'.resolve_right (not_lt.2 hz'), zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq_eq_abs] at hp
      linarith
  · refine Circle.exp.continuous.comp (continuous_const.mul ?_)
    exact continuous_const.max (continuous_const.min
      ((continuous_const.mul ((continuous_handleCoord i).comp hq)).add continuous_const))

/-- The lift along the rim of the step on the sheet over `0 ≤ y`. -/
def rimLift (i : Fin g) (β : ℝ) : ℝ :=
  if β ≤ 0 then 0 else
    if β ≤ Real.pi then 2 * Real.pi * (bandStep (handleCoord g i (rimPoint g β)) - 1)
    else -(2 * Real.pi)

theorem bandStep_rimPoint_zero (i : Fin g) :
    bandStep (handleCoord g i (rimPoint g 0)) = 1 := by
  have h : (rimPoint g 0 : Space) 0 = 1 := by simp [rimPoint, point, toSquare, squareNorm]
  have := (one_le_abs_handleCoord_of_rim i (by rw [h, abs_one])).2.1 h
  rw [bandStep, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem bandStep_rimPoint_pi (i : Fin g) :
    bandStep (handleCoord g i (rimPoint g Real.pi)) = 0 := by
  have h : (rimPoint g Real.pi : Space) 0 = -1 := by
    simp [rimPoint, point, toSquare, squareNorm, Circle.coe_exp, Complex.exp_pi_mul_I]
  have := (one_le_abs_handleCoord_of_rim i (by rw [h, abs_neg, abs_one])).2.2 h
  rw [bandStep, max_eq_left (min_le_of_right_le (by linarith))]

theorem continuous_rimStep (i : Fin g) :
    Continuous fun β => bandStep (handleCoord g i (rimPoint g β)) := by
  have := (continuous_handleCoord i).comp (continuous_subtype_val.comp (continuous_rimPoint g))
  unfold bandStep
  fun_prop

theorem continuous_rimLift (i : Fin g) : Continuous (rimLift i) := by
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun β hβ => ?_
  · refine Continuous.if_le (continuous_const.mul ((continuous_rimStep i).sub continuous_const))
      continuous_const continuous_id continuous_const fun β hβ => ?_
    rw [show β = Real.pi from hβ, bandStep_rimPoint_pi]; ring
  · rw [if_pos ((show β = 0 from hβ).trans_le Real.pi_pos.le), show β = 0 from hβ,
      bandStep_rimPoint_zero]
    ring

/-- The loop at the rim round one foot of handle `i`, avoiding the band. -/
def footLoop (i : Fin g) (θ : ℝ) : standardSurface g :=
  ⟨handlePoint i (1 / 4 + Real.cos θ / 8) (Real.sin θ) 0, by
    have hc := abs_le.1 (Real.abs_cos_le_one θ)
    refine ⟨abs_handlePoint_zero_le i (abs_le.2 ⟨by linarith, by linarith⟩) _ _,
      Real.abs_sin_le_one θ, le_rfl, Or.inl ⟨rfl, fun j => ?_⟩⟩
    rw [coreDistSq, handleCoord_handlePoint]
    show _ ≤ (√(_ ^ 2 + (0 : ℝ) ^ 2) - 1 / 4) ^ 2 + Real.sin θ ^ 2
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rcases eq_or_ne j i with rfl | hj
    · rw [sub_self, add_zero, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 4 + Real.cos θ / 8)]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    · have hd : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := one_le_abs_index_sub hj.symm
      have hx := abs_sub (1 / 4 + Real.cos θ / 8 + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)))
        (1 / 4 + Real.cos θ / 8)
      rw [add_sub_cancel_left, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 4 + Real.cos θ / 8)]
        at hx
      nlinarith [sq_nonneg (Real.sin θ)]⟩

theorem continuous_footLoop (i : Fin g) : Continuous (footLoop i) := by
  refine Continuous.subtype_mk ?_ _
  unfold handlePoint
  fun_prop

theorem exp_footAngle (i : Fin g) : ∃ L : ℝ → ℝ, Continuous L ∧
    (∀ θ, Circle.exp (L θ) = angleMap i (footLoop i θ)) ∧
      ∀ θ, L (θ + 2 * Real.pi) = L θ + 2 * Real.pi := by
  have hp : ∀ θ, position i (footLoop i θ) = ⟨Real.cos θ / 8, Real.sin θ⟩ := fun θ => by
    have hc := abs_le.1 (Real.abs_cos_le_one θ)
    apply Complex.ext
    · show radius i _ - 1 / 4 = Real.cos θ / 8
      rw [radius]
      show √(handleCoord g i (handlePoint i _ _ _) ^ 2 + (0 : ℝ) ^ 2) - _ = _
      rw [handleCoord_handlePoint, sub_self, add_zero, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (by linarith)]
      ring
    · rfl
  let c : ℝ → ℂ := fun θ => ⟨Real.cos θ / 8, Real.sin θ⟩ * (Circle.exp (-θ) : ℂ)
  have hre : ∀ θ, 0 < (c θ).re := fun θ => by
    have e : (c θ).re = Real.cos θ / 8 * Real.cos θ + Real.sin θ * Real.sin θ := by
      show Real.cos θ / 8 * (Circle.exp (-θ) : ℂ).re - Real.sin θ * (Circle.exp (-θ) : ℂ).im = _
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
        Real.sin_neg]
      ring
    rw [e]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  refine ⟨fun θ => θ + (c θ).arg, ?_, fun θ => ?_, fun θ => ?_⟩
  · refine continuous_id.add (continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (f := c) (Complex.continuousAt_arg (Or.inl (hre θ))) ?_)
    refine Continuous.continuousAt (Continuous.mul ?_ ?_)
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((Real.continuous_cos.div_const 8).prodMk Real.continuous_sin)
    · exact continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_neg)
  · apply Subtype.ext
    show (Circle.exp _ : ℂ) = position i (footLoop i θ) / ‖position i (footLoop i θ)‖
    have hn : ‖c θ‖ = ‖(⟨Real.cos θ / 8, Real.sin θ⟩ : ℂ)‖ := by simp [c]
    rw [hp, Circle.exp_add, Circle.coe_mul, ← hn, eq_div_iff (by
      have hc0 : c θ ≠ 0 := fun e => (hre θ).ne' (by simp [e])
      simpa using hc0), mul_assoc, mul_comm _ (‖c θ‖ : ℂ), Circle.coe_exp (c θ).arg,
      Complex.norm_mul_exp_arg_mul_I]
    show _ * (_ * (Circle.exp (-θ) : ℂ)) = _
    rw [mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      Circle.coe_one, mul_one]
  · simp only [c, Real.cos_add_two_pi, Real.sin_add_two_pi, Circle.exp_add,
      Circle.exp_neg, Circle.exp_two_pi, mul_one]
    ring

/-- **No homotopy turns the loop once round the rim**: no map of the square has the loop on two
opposite edges and one turn of the rim on both others. -/
theorem not_exists_square (i : Fin g) {β₀ : ℝ} (h₀ : β₀ ∈ Ioo (-Real.pi) 0) :
    ¬ ∃ H : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, standardSurface g),
      (∀ t, H (0, t) = footLoop i (-(Real.pi / 2) + 2 * Real.pi * t)) ∧
      (∀ t, H (1, t) = footLoop i (-(Real.pi / 2) + 2 * Real.pi * t)) ∧
      (∀ s, H (s, 0) = rimPoint g (β₀ + 2 * Real.pi * s)) ∧
      ∀ s, H (s, 1) = rimPoint g (β₀ + 2 * Real.pi * s) := by
  rintro ⟨H, hbot, htop, hl, hr⟩
  let P : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  let H' : ℝ × ℝ → standardSurface g := fun v => H (P v.1, P v.2)
  have hP : Continuous P := continuous_projIcc
  have hH' : Continuous H' :=
    H.continuous.comp ((hP.comp continuous_fst).prodMk (hP.comp continuous_snd))
  have P0 : P 0 = 0 := projIcc_left zero_le_one
  have P1 : P 1 = 1 := projIcc_right zero_le_one
  obtain ⟨Θ, ⟨hΘ0, hΘ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun v => angleMap i (H' v), (angleMap i).continuous.comp hH'⟩ ((0, 0) : ℝ × ℝ)
    (cutAngle i (rimPoint g β₀)) (by
      rw [exp_cutAngle]
      show _ = angleMap i (H (P 0, P 0))
      rw [P0, hl]; simp)
  replace hΘ : ∀ v, Circle.exp (Θ v) = angleMap i (H' v) := congrFun hΘ
  let β : ℝ → ℝ := fun s => β₀ + 2 * Real.pi * (P s : ℝ)
  have hβ : Continuous β := by fun_prop
  have hβr : ∀ s, -Real.pi < β s ∧ β s < 2 * Real.pi := fun s => by
    have := (P s).2.1; have := (P s).2.2
    constructor <;> nlinarith [h₀.1, h₀.2, Real.pi_pos]
  have hcut : Continuous fun s => cutAngle i (rimPoint g (β s)) :=
    continuous_iff_continuousAt.2 fun s => ContinuousAt.comp
      (f := fun s => position i (rimPoint g (β s)))
      (Complex.continuousAt_arg (position_rimPoint_mem_slitPlane i _))
      ((continuous_position i).comp
        (continuous_subtype_val.comp ((continuous_rimPoint g).comp hβ))).continuousAt
  have hΘl : ∀ s, Θ (s, 0) = cutAngle i (rimPoint g (β s)) := congrFun
    (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s => Θ (s, 0))
      (Θ.continuous.comp (by fun_prop)) hcut (funext fun s => by
        show Circle.exp (Θ (s, 0)) = Circle.exp _
        rw [hΘ, exp_cutAngle]
        show angleMap i (H (P s, P 0)) = _
        rw [P0, hl]) 0 (by simp [hΘ0, β, P0]))
  obtain ⟨L, hL, hLe, hLp⟩ := exp_footAngle i
  let θ : ℝ → ℝ := fun t => -(Real.pi / 2) + 2 * Real.pi * (P t : ℝ)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hΘ (0, 0)).trans (show angleMap i (H' (0, 0)) =
    Circle.exp (L (θ 0)) by
      rw [hLe]; show angleMap i (H (P 0, P 0)) = _; rw [P0, hbot]; simp [θ, P0]))
  have hΘb : ∀ t, Θ (0, t) = L (θ t) + m * (2 * Real.pi) := congrFun
    (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t => Θ (0, t))
      (Θ.continuous.comp (by fun_prop)) ((hL.comp (by fun_prop)).add continuous_const)
      (funext fun t => by
        show Circle.exp (Θ (0, t)) = Circle.exp (L (θ t) + m * (2 * Real.pi))
        rw [hΘ, Circle.exp_add, hLe, Circle.exp_int_mul_two_pi, mul_one]
        show angleMap i (H (P 0, P t)) = _
        rw [P0, hbot]) 0 hm)
  have h01 : Θ (0, 1) = cutAngle i (rimPoint g β₀) + 2 * Real.pi := by
    rw [hΘb, ← hΘ0, hm, show θ 1 = θ 0 + 2 * Real.pi by simp [θ, P0, P1], hLp]
    ring
  have hΘr : ∀ s, Θ (s, 1) = cutAngle i (rimPoint g (β s)) + 2 * Real.pi := congrFun
    (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s => Θ (s, 1))
      (Θ.continuous.comp (by fun_prop)) (hcut.add continuous_const) (funext fun s => by
        show Circle.exp (Θ (s, 1)) = Circle.exp (_ + 2 * Real.pi)
        rw [hΘ, Circle.exp_add, Circle.exp_two_pi, mul_one, exp_cutAngle]
        show angleMap i (H (P s, P 1)) = _
        rw [P1, hr]) 0 (by simp [h01, β, P0]))
  obtain ⟨V, ⟨hV0, hV⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun v => sheetMap i (H' v) (Θ v), continuous_sheetMap i hH' Θ.continuous hΘ⟩
    ((0, 0) : ℝ × ℝ) 0 (by
      rw [Circle.exp_zero]
      show 1 = sheetMap i (H (P 0, P 0)) (Θ (0, 0))
      rw [P0, hbot, sheetMap]
      split_ifs
      · refine (exp_bandStep ?_).symm
        simp [footLoop, handleCoord_handlePoint]
        norm_num
      · rfl)
  replace hV : ∀ v, Circle.exp (V v) = sheetMap i (H' v) (Θ v) := congrFun hV
  have hloop : ∀ (s : ℝ) (u : Icc (0 : ℝ) 1), P s = u →
      (∀ t, H (u, t) = footLoop i (-(Real.pi / 2) + 2 * Real.pi * t)) →
      ∀ t, V (s, t) = V (s, 0) := fun s u hu hH t => by
    refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t => V (s, t))
      (g₂ := fun _ => V (s, 0)) (V.continuous.comp (by fun_prop)) continuous_const
      (funext fun t => ?_) 0 rfl) t
    have hone : ∀ t, sheetMap i (H' (s, t)) (Θ (s, t)) = 1 := fun t => by
      show sheetMap i (H (P s, P t)) _ = 1
      rw [hu, hH, sheetMap]
      split_ifs
      · refine exp_bandStep (le_trans ?_ (le_abs_self _))
        have := Real.neg_one_le_cos (-(Real.pi / 2) + 2 * Real.pi * (P t : ℝ))
        simp [footLoop, handleCoord_handlePoint]
        linarith
      · rfl
    show Circle.exp (V (s, t)) = Circle.exp (V (s, 0))
    rw [hV, hV, hone, hone]
  have hside : ∀ s, 0 ≤ Real.sin (cutAngle i (rimPoint g (β s)) / 2) ↔
      0 ≤ Real.sin (β s) := fun s => by
    refine Iff.trans ?_ (rimPoint_apply_one_nonneg (g := g) (β s))
    rw [show (rimPoint g (β s) : Space) 1 = (position i (rimPoint g (β s))).im from rfl,
      ← Complex.arg_nonneg_iff]
    have hlo := Complex.neg_pi_lt_arg (position i (rimPoint g (β s)))
    have hhi := Complex.arg_le_pi (position i (rimPoint g (β s)))
    refine ⟨fun h => not_lt.1 fun hneg => ?_, fun h => ?_⟩
    · exact absurd h (not_le.2 (Real.sin_neg_of_neg_of_neg_pi_lt
        (show cutAngle i _ / 2 < 0 by unfold cutAngle; linarith)
        (by unfold cutAngle; linarith [Real.pi_pos])))
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (by unfold cutAngle; linarith)
        (by unfold cutAngle; linarith [Real.pi_pos])
  have hA : ∀ s, Circle.exp (rimLift i (β s)) = if 0 ≤ Real.sin (β s) then
      Circle.exp (2 * Real.pi * bandStep (handleCoord g i (rimPoint g (β s)))) else 1 := fun s => by
    unfold rimLift
    split_ifs with h1 h2 h3 h4 h5
    · rcases eq_or_lt_of_le h1 with e | hlt
      · rw [e, bandStep_rimPoint_zero]; simp
      · exact absurd h2 (not_le.2 (Real.sin_neg_of_neg_of_neg_pi_lt hlt (hβr s).1))
    · exact Circle.exp_zero
    · rw [mul_sub, Circle.exp_sub]; simp
    · exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi (not_le.1 h1).le h3) h4
    · refine absurd h5 (not_le.2 ?_)
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [(hβr s).2]) (by linarith [not_le.1 h3])
    · simp [Circle.exp_neg]
  have hA0 : rimLift i (β 0) = 0 := by
    rw [rimLift, if_pos (by simp [β, P0, h₀.2.le])]
  have hA1 : rimLift i (β 1) = -(2 * Real.pi) := by
    rw [rimLift, if_neg (by simp [β, P1]; linarith [h₀.1, Real.pi_pos]),
      if_neg (by simp [β, P1]; linarith [h₀.1])]
  have hz : ∀ β, (rimPoint g β : Space) 2 ≤ 1 / 10 := fun β => by simp [rimPoint, point]
  have hVl : ∀ s, V (s, 0) = rimLift i (β s) := congrFun
    (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s => V (s, 0))
      (V.continuous.comp (by fun_prop)) ((continuous_rimLift i).comp hβ) (funext fun s => by
        show Circle.exp (V (s, 0)) = Circle.exp _
        rw [hV, hA]
        show sheetMap i (H (P s, P 0)) _ = _
        rw [P0, hl, hΘl, sheetMap]
        simp only [show β₀ + 2 * Real.pi * (P s : ℝ) = β s from rfl, hz, true_and, hside]) 0
      (by simpa [hA0] using hV0))
  let B : ℝ → ℝ := fun s =>
    2 * Real.pi * bandStep (handleCoord g i (rimPoint g (β s))) - rimLift i (β s)
  have hB : Continuous B :=
    (continuous_const.mul ((continuous_rimStep i).comp hβ)).sub ((continuous_rimLift i).comp hβ)
  have hBe : ∀ s, Circle.exp (V (s, 1)) = Circle.exp (B s) := fun s => by
    rw [hV, Circle.exp_sub, hA]
    show sheetMap i (H (P s, P 1)) _ = _
    rw [P1, hr, hΘr, sheetMap, add_div, show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_add_pi]
    simp only [show β₀ + 2 * Real.pi * (P s : ℝ) = β s from rfl, hz, true_and]
    by_cases h : 0 ≤ Real.sin (β s)
    · rw [if_pos h, div_self']
      split_ifs with h'
      · have h0 : Real.sin (cutAngle i (rimPoint g (β s)) / 2) = 0 :=
          le_antisymm (by linarith) ((hside s).2 h)
        refine exp_bandStep (le_trans (by norm_num) (one_le_abs_handleCoord_of_rim i ?_).1)
        have hi0 : (rimPoint g (β s) : Space) 1 = 0 := by
          have := (Real.sin_eq_zero_iff_of_lt_of_lt (x := cutAngle i (rimPoint g (β s)) / 2)
            (by have := Complex.neg_pi_lt_arg (position i (rimPoint g (β s)))
                unfold cutAngle; linarith [Real.pi_pos])
            (by have := Complex.arg_le_pi (position i (rimPoint g (β s)))
                unfold cutAngle; linarith [Real.pi_pos])).1 h0
          have h2 : Complex.arg (position i (rimPoint g (β s))) = 0 := by
            unfold cutAngle at this; linarith
          exact (Complex.arg_eq_zero_iff.1 h2).2
        have hn := squareNorm_toSquare (Circle.coe_ne_zero (Circle.exp (β s)))
        have hi1 : (toSquare (Circle.exp (β s) : ℂ)).im = 0 := by
          simpa [rimPoint, point] using hi0
        change max |(toSquare (Circle.exp (β s) : ℂ)).re| |(toSquare (Circle.exp (β s) : ℂ)).im| = 1 at hn
        rw [hi1, abs_zero, max_eq_left (abs_nonneg _)] at hn
        simpa [rimPoint, point] using hn
      · rfl
    · rw [if_neg h, div_one, if_pos]
      have := mt (hside s).1 h
      linarith [not_le.1 this]
  have h11 : V (1, 1) - V (0, 1) = B 1 - B 0 := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hBe 0)
    have := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s => V (s, 1))
      (g₂ := fun s => B s + k * (2 * Real.pi)) (V.continuous.comp (by fun_prop))
      (hB.add continuous_const) (funext fun s => by
        show Circle.exp (V (s, 1)) = Circle.exp _
        rw [hBe, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]) 0 hk) 1
    rw [this, hk]; ring
  have e0 := hloop 0 0 P0 hbot 1
  have e1 := hloop 1 1 P1 htop 1
  have hB01 : B 1 - B 0 = 2 * Real.pi := by
    have hp : rimPoint g (β 1) = rimPoint g (β 0) := by
      apply Subtype.ext
      simp [rimPoint, β, P0, P1, Circle.exp_add]
    simp only [B, hA0, hA1, hp]
    ring
  rw [e0, e1, hVl, hVl, hA0, hA1, hB01] at h11
  linarith [Real.pi_pos]

/-- **No projection turns the side once**: no map of the product to the surface is the projection
on both ends and, on the side, the turn by the angle `π (z + 1)` at height `z`. -/
theorem not_exists_projection (i : Fin g)
    (f : C(standardSurface g × Icc (-1 : ℝ) 1, standardSurface g))
    (h1 : ∀ x, f (x, ⟨1, by norm_num⟩) = x) (h2 : ∀ x, f (x, ⟨-1, by norm_num⟩) = x)
    (hside : ∀ (w : ℂ) (x : standardSurface g) (z : Icc (-1 : ℝ) 1), squareNorm w = 1 →
      (x : Space) = point w 0 → (f (x, z) : Space) =
        point (toSquare (w * (Circle.exp (Real.pi * ((z : ℝ) + 1)) : ℂ))) 0) : False := by
  let x₀ := footLoop i (-(Real.pi / 2))
  let w₀ := planar (x₀ : Space)
  have hw₀im : w₀.im = -1 := by simp [w₀, x₀, planar, footLoop, handlePoint]
  have hs₀ : squareNorm w₀ = 1 := by
    refine le_antisymm (max_le x₀.2.1 x₀.2.2.1) ?_
    refine le_trans ?_ (le_max_right _ _)
    rw [hw₀im, abs_neg, abs_one]
  have hne := ne_zero_of_squareNorm hs₀
  let β₀ := w₀.arg
  have hβ₀ : β₀ ∈ Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 (by rw [hw₀im]; norm_num)⟩
  have hexp : w₀ = (‖w₀‖ : ℂ) * (Circle.exp β₀ : ℂ) := by
    rw [Circle.coe_exp]; exact (Complex.norm_mul_exp_arg_mul_I w₀).symm
  have hpos : 0 < ‖w₀‖ := norm_pos_iff.2 hne
  have hrim : ∀ α, point (toSquare (w₀ * (Circle.exp α : ℂ))) 0 =
      (rimPoint g (β₀ + α) : Space) := fun α => by
    rw [hexp, mul_assoc, toSquare_smul hpos, ← Circle.coe_mul, ← Circle.exp_add]
    rfl
  have hx2 : (x₀ : Space) 2 = 0 := by simp [x₀, footLoop, handlePoint]
  have hx : (x₀ : Space) = point w₀ 0 := by rw [← hx2]; exact (point_planar _).symm
  let z : Icc (0 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun s =>
    ⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.1, s.2.2]⟩
  let γ : Icc (0 : ℝ) 1 → standardSurface g := fun t =>
    footLoop i (-(Real.pi / 2) + 2 * Real.pi * (t : ℝ))
  have hz : Continuous z := by fun_prop
  have hγ : Continuous γ := (continuous_footLoop i).comp (by fun_prop)
  have key : ∀ s t, γ t = x₀ → f (γ t, z s) = rimPoint g (β₀ + 2 * Real.pi * s) := fun s t ht => by
    apply Subtype.ext
    rw [ht, hside w₀ x₀ (z s) hs₀ hx, hrim]
    congr 3
    simp [z]; ring
  refine not_exists_square i hβ₀ ⟨⟨fun v => f (γ v.2, z v.1),
    f.continuous.comp ((hγ.comp continuous_snd).prodMk (hz.comp continuous_fst))⟩,
    fun t => ?_, fun t => ?_, fun s => key s 0 (by simp [γ, x₀]), fun s => key s 1 (by
      apply Subtype.ext
      simp [γ, x₀, footLoop])⟩
  · show f (γ t, z 0) = γ t
    rw [show z 0 = ⟨-1, by norm_num⟩ from Subtype.ext (by simp [z])]
    exact h2 _
  · show f (γ t, z 1) = γ t
    rw [show z 1 = ⟨1, by norm_num⟩ from Subtype.ext (by norm_num [z])]
    exact h1 _

/-- Turning back: the point of the side turned by `σ` turns at height `z` lies at that height,
with planar part turned by the angle `σ π (z + 1)`. -/
theorem turnSide_modelSide (σ : ℤ) {q : Space} (hq : q ∈ sideFaces) :
    ((turnSide σ (modelSide g g ⟨q, hq⟩) : modelSurface g g) : Space) =
      rimTurn ((σ : ℝ) * (Real.pi * (q 2 + 1))) q := by
  rw [turnSide, dif_pos (show ((modelSide g g ⟨q, hq⟩ : modelSurface g g) : Space) ∈ sideFaces
    from hq)]
  rfl

/-- A point of the side of the product lies at its height over its planar part. -/
theorem productParam_side {p : modelSurface g g} (hp : (p : Space) ∈ sideFaces) :
    ((productParam g p).1 : Space) = point (planar (p : Space)) 0 ∧
      ((productParam g p).2 : ℝ) = (p : Space) 2 := by
  rw [productParam_apply_fst, productParam_apply_snd, productHeight_side hp]
  exact ⟨by ext k; fin_cases k <;> simp [point, planar, vertical], rfl⟩

end SideTwist

open SideTwist in
/-- The product with the side turned once: a homology cylinder which is not equivalent to the
product, and whose square is not equivalent to it. -/
theorem exists_sideTurned_square {g : ℕ} (i : Fin g) :
    ∃ N : Cobordism g g, N.IsHomologyCylinder ∧ ¬ N.Equivalent (Cobordism.identity g) ∧
      ∀ P : Cobordism g g, Cobordism.IsComposite N N P → ¬ P.Equivalent N := by
  let M := Cobordism.identity g
  have := M.compactSpace
  let Φ := turnHomeomorph g
  let m : C(modelSurface g g, M.carrier) := M.param.comp (Φ : C(_, _))
  have hrange : range m = TopManifold.manifoldBoundary 3 M.carrier := by
    rw [show ⇑m = M.param ∘ Φ from rfl, range_comp, Φ.surjective.range_eq, image_univ]
    exact M.range_param
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation M.isTopologicalManifold
    (M.isEmbedding_param.comp Φ.isEmbedding : IsEmbedding m) hrange ⟨M.orientation⟩
  let N : Cobordism g g := ⟨M.carrier, M.isTopologicalManifold, M.compactSpace, M.connectedSpace,
    o, m, M.isEmbedding_param.comp Φ.isEmbedding, hrange, ho⟩
  have hfix : ∀ p ∈ endsPart g, Φ p = p := fun p hp => turnSide_of_mem_endsPart 1 hp
  have ht : N.top = M.top := ContinuousMap.ext fun x =>
    congrArg M.param (hfix _ (Or.inl ⟨x.1, x.2, rfl⟩))
  have hb : N.bottom = M.bottom := ContinuousMap.ext fun x =>
    congrArg M.param (hfix _ (Or.inr ⟨x.1, x.2, rfl⟩))
  refine ⟨N, ?_, ?_, ?_⟩
  · show Function.Bijective (firstHomologyMap N.top) ∧ _
    rw [ht, hb]
    exact Cobordism.firstHomologyMap_identity_ends g
  · rintro ⟨F, hF, -⟩
    replace hF : ∀ p, F.symm (M.param p) = M.param (Φ p) := fun p => by
      rw [← hF p]; exact F.symm_apply_apply _
    refine not_exists_projection i ⟨fun y => (F.symm y : standardSurface g × Icc (-1 : ℝ) 1).1,
      continuous_fst.comp F.symm.continuous⟩ (fun x => ?_) (fun x => ?_) (fun w x z hw hx => ?_)
    · have e := hF (modelTop g g x)
      rw [hfix _ (Or.inl ⟨x.1, x.2, rfl⟩)] at e
      rw [show M.param (modelTop g g x) = (x, ⟨1, by norm_num⟩) from productParam_top x] at e
      exact congrArg Prod.fst e
    · have e := hF (modelBottom g g x)
      rw [hfix _ (Or.inr ⟨x.1, x.2, rfl⟩)] at e
      rw [show M.param (modelBottom g g x) = (x, ⟨-1, by norm_num⟩) from productParam_bottom x]
        at e
      exact congrArg Prod.fst e
    let q : Space := point w (z : ℝ)
    have hq : q ∈ sideFaces :=
      ⟨by simpa [q, point, squareNorm] using hw, abs_le.2 (by
        rw [show q 2 = (z : ℝ) by simp [q, point]]; exact z.2)⟩
    have hp : M.param (modelSide g g ⟨q, hq⟩) = (x, z) := by
      obtain ⟨e1, e2⟩ := productParam_side (p := modelSide g g ⟨q, hq⟩) hq
      refine Prod.ext (Subtype.ext (e1.trans ?_)) (Subtype.ext (e2.trans ?_))
      · rw [hx]
        show point (planar q) 0 = _
        rw [planar_point]
      · show q 2 = _
        simp [q, point]
    have e := hF (modelSide g g ⟨q, hq⟩)
    rw [hp] at e
    show ((F.symm (x, z) : standardSurface g × Icc (-1 : ℝ) 1).1 : Space) = _
    rw [e]
    have hmem : ((Φ (modelSide g g ⟨q, hq⟩) : modelSurface g g) : Space) ∈ sideFaces :=
      (turnSide_modelSide (g := g) 1 hq).symm ▸ rimTurn_mem hq _
    refine ((productParam_side hmem).1).trans ?_
    rw [show ((Φ (modelSide g g ⟨q, hq⟩) : modelSurface g g) : Space) = _ from
      turnSide_modelSide 1 hq, rimTurn, planar_point]
    simp [q, point, planar]
  intro P hP hPN
  obtain ⟨F, hF, -⟩ := hPN
  obtain ⟨u, l, hu, hl, hcov, hseam, hPt, hPb, hPu, hPl⟩ := hP
  have := P.isTopologicalManifold.t2Space
  have : CompactSpace N.carrier := N.compactSpace
  -- the projection of the composite
  let src : C(N.carrier ⊕ N.carrier, P.carrier) :=
    ⟨Sum.elim u l, u.continuous.sumElim l.continuous⟩
  let pr : C(N.carrier ⊕ N.carrier, standardSurface g) :=
    ⟨Sum.elim Prod.fst Prod.fst, (continuous_fst (X := standardSurface g)
      (Y := Icc (-1 : ℝ) 1)).sumElim continuous_fst⟩
  have hsurj : Function.Surjective src := fun y => by
    rcases (hcov.ge (mem_univ y) : y ∈ range u ∪ range l) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    exacts [⟨Sum.inl a, rfl⟩, ⟨Sum.inr a, rfl⟩]
  have hq := src.continuous.isClosedMap.isQuotientMap src.continuous hsurj
  have hend : ∀ x, N.bottom x = (x, ⟨-1, by norm_num⟩) ∧ N.top x = (x, ⟨1, by norm_num⟩) :=
    fun x => ⟨(ContinuousMap.congr_fun hb x).trans (productParam_bottom x),
      (ContinuousMap.congr_fun ht x).trans (productParam_top x)⟩
  have hfac : Function.FactorsThrough pr src := by
    rintro (a | a) (b | b) h <;>
      simp only [src, pr, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr] at h ⊢
    · rw [hu.injective h]
    · obtain ⟨x, rfl, rfl⟩ := (hseam a b).1 h
      show (N.bottom x : standardSurface g × Icc (-1 : ℝ) 1).1 = (N.top x :
        standardSurface g × Icc (-1 : ℝ) 1).1
      rw [(hend x).1, (hend x).2]
    · obtain ⟨x, rfl, rfl⟩ := (hseam b a).1 h.symm
      show (N.top x : standardSurface g × Icc (-1 : ℝ) 1).1 = (N.bottom x :
        standardSurface g × Icc (-1 : ℝ) 1).1
      rw [(hend x).1, (hend x).2]
    · rw [hl.injective h]
  let π : C(P.carrier, standardSurface g) := hq.lift pr hfac
  have hπ : ∀ a, π (src a) = pr a := fun a => DFunLike.congr_fun (hq.lift_comp pr hfac) a
  have hF' : ∀ p, F.symm (M.param (Φ p)) = P.param p := fun p => by
    show F.symm (N.param p) = _
    rw [← hF p]; exact F.symm_apply_apply _
  refine not_exists_projection i (π.comp (F.symm : C(N.carrier, P.carrier)))
    (fun x => ?_) (fun x => ?_) (fun w x z hw hx => ?_)
  · show π (F.symm (x, _)) = x
    rw [← (hend x).2, show N.top x = M.param (Φ (modelTop g g x)) from rfl, hF',
      show P.param (modelTop g g x) = u (N.top x) from hPt x]
    exact (hπ (Sum.inl _)).trans (congrArg Prod.fst (hend x).2)
  · show π (F.symm (x, _)) = x
    rw [← (hend x).1, show N.bottom x = M.param (Φ (modelBottom g g x)) from rfl, hF',
      show P.param (modelBottom g g x) = l (N.bottom x) from hPb x]
    exact (hπ (Sum.inr _)).trans (congrArg Prod.fst (hend x).1)
  -- the point of the side of the composite over `(x, z)`
  let q : Space := point w (z : ℝ)
  have hq' : q ∈ sideFaces :=
    ⟨by simpa [q, point, squareNorm] using hw, abs_le.2 (by
      rw [show q 2 = (z : ℝ) by simp [q, point]]; exact z.2)⟩
  let p : Space := rimTurn (-(Real.pi * ((z : ℝ) + 1))) q
  have hp : p ∈ sideFaces := rimTurn_mem hq' _
  have hp2 : p 2 = (z : ℝ) := by rw [show p 2 = q 2 from rimTurn_apply_two _ _]; simp [q, point]
  have hxz : N.param (modelSide g g ⟨p, hp⟩) = (x, z) := by
    have hΦp : ((turnSide 1 (modelSide g g ⟨p, hp⟩) : modelSurface g g) : Space) = q := by
      rw [turnSide_modelSide, hp2, rimTurn_rimTurn hq']
      simpa using rimTurn_two_pi_mul hq' 0
    have hm : ((turnSide 1 (modelSide g g ⟨p, hp⟩) : modelSurface g g) : Space) ∈ sideFaces :=
      hΦp.symm ▸ hq'
    obtain ⟨e1, e2⟩ := productParam_side hm
    refine Prod.ext (Subtype.ext (e1.trans ?_)) (Subtype.ext (e2.trans ?_))
    · rw [hΦp, hx, planar_point]
    · rw [hΦp]; simp [q, point]
  show (π (F.symm (x, z)) : Space) = _
  rw [← hxz, show N.param (modelSide g g ⟨p, hp⟩) = M.param (Φ (modelSide g g ⟨p, hp⟩)) from rfl,
    hF', show P.param (modelSide g g ⟨p, hp⟩) = P.side ⟨p, hp⟩ from rfl]
  -- on either half the planar part is turned by a multiple of a full turn further
  have hval : ∀ (c : ℝ) (n : ℤ) (hc : c ∈ Icc (-1 : ℝ) 1),
      Real.pi * (c + 1) + -(Real.pi * ((z : ℝ) + 1)) =
        Real.pi * ((z : ℝ) + 1) + n * (2 * Real.pi) →
      (((N.param (modelSide g g (sideAt ⟨p, hp⟩ c)) :
          standardSurface g × Icc (-1 : ℝ) 1).1 : standardSurface g) : Space) =
        point (toSquare (w * (Circle.exp (Real.pi * ((z : ℝ) + 1)) : ℂ))) 0 :=
    fun c n hc hcn => by
      obtain ⟨c0, c1, c2⟩ := coe_sideAt ⟨p, hp⟩ hc
      let r := sideAt ⟨p, hp⟩ c
      have hΦr : ((turnSide 1 (modelSide g g r) : modelSurface g g) : Space) =
          rimTurn (Real.pi * (c + 1)) (r : Space) := by
        rw [turnSide_modelSide 1 r.2, c2]; simp
      have hm : ((turnSide 1 (modelSide g g r) : modelSurface g g) : Space) ∈ sideFaces :=
        hΦr.symm ▸ rimTurn_mem r.2 _
      refine (productParam_side hm).1.trans ?_
      rw [hΦr, rimTurn, planar_point, show planar (r : Space) = planar p from
        Complex.ext c0 c1]
      have e := congrArg planar (rimTurn_rimTurn hq' (Real.pi * (c + 1))
        (-(Real.pi * ((z : ℝ) + 1))))
      rw [rimTurn, planar_point, hcn] at e
      rw [show (p : Space) = rimTurn _ q from rfl, e, rimTurn, planar_point, planar_point,
        Circle.exp_add, show Circle.exp ((n : ℝ) * (2 * Real.pi)) = 1 by simp, mul_one]
  by_cases hz : 0 ≤ (z : ℝ)
  · have hc : 2 * (z : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith, by linarith [z.2.2]⟩
    obtain ⟨c0, c1, c2⟩ := coe_sideAt ⟨p, hp⟩ hc
    rw [hPu ⟨p, hp⟩ (sideAt ⟨p, hp⟩ _) c0 c1 (by rw [c2, hp2])]
    exact (congrArg Subtype.val (hπ (Sum.inl _))).trans (hval _ (-1) hc (by push_cast; ring))
  · have hc : 2 * (z : ℝ) + 1 ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [z.2.1], by linarith [not_le.1 hz]⟩
    obtain ⟨c0, c1, c2⟩ := coe_sideAt ⟨p, hp⟩ hc
    rw [hPl ⟨p, hp⟩ (sideAt ⟨p, hp⟩ _) c0 c1 (by rw [c2, hp2])]
    exact (congrArg Subtype.val (hπ (Sum.inr _))).trans (hval _ 0 hc (by push_cast; ring))

/-- **The product with the side turned once** is a homology cylinder which is not equivalent to
the product. -/
theorem exists_sideTurned {g : ℕ} (i : Fin g) :
    ∃ N : Cobordism g g, N.IsHomologyCylinder ∧ ¬ N.Equivalent (Cobordism.identity g) :=
  let ⟨N, hN, hne, _⟩ := exists_sideTurned_square i
  ⟨N, hN, hne⟩

end FiniteTypeFoundations

end
