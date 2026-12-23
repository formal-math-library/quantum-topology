import Canon.Geometry.Manifold.Diffeomorph.DiskBundle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A one-parameter group of diffeomorphisms of the disk

In every dimension at least two, the disk is turned by an angle `t ρ(v)` in the plane of its first
two coordinates, where `ρ` is a bump function of the norm. These twists form a one-parameter group
in `Diff(D^d, ∂)`, smooth in the parameter and the point together, and only the twist by `0` among
the small ones is the identity. With `|t|` in place of `t` the family is still continuous, but it
is no longer smooth in the parameter.
-/

open Set Filter Metric Topology Manifold
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.PlaneTwist

/-- The Euclidean space of dimension `n + 2`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 2))

variable {n : ℕ}

/-- A bump function of the norm: positive for `‖v‖ < 1/2`, zero for `‖v‖ ≥ 1/2`. -/
def bump (v : E n) : ℝ := Real.smoothTransition (1 - 4 * ‖v‖ ^ 2)

/-- The rotation by the angle `a` in the plane of the first two coordinates. -/
def rot (a : ℝ) (v : E n) : E n :=
  WithLp.toLp 2 (Fin.cons (Real.cos a * v 0 - Real.sin a * v 1)
    (Fin.cons (Real.sin a * v 0 + Real.cos a * v 1) fun i ↦ v i.succ.succ))

@[simp] theorem rot_apply_zero (a : ℝ) (v : E n) :
    rot a v 0 = Real.cos a * v 0 - Real.sin a * v 1 := rfl

@[simp] theorem rot_apply_one (a : ℝ) (v : E n) :
    rot a v 1 = Real.sin a * v 0 + Real.cos a * v 1 := rfl

@[simp] theorem rot_apply_succ (a : ℝ) (v : E n) (i : Fin n) :
    rot a v i.succ.succ = v i.succ.succ := rfl

theorem ext_coord {v w : E n} (h0 : v 0 = w 0) (h1 : v 1 = w 1)
    (h2 : ∀ i : Fin n, v i.succ.succ = w i.succ.succ) : v = w := by
  ext i
  refine Fin.cases h0 (fun i ↦ ?_) i
  exact Fin.cases h1 h2 i

theorem norm_sq_eq (v : E n) :
    ‖v‖ ^ 2 = v 0 ^ 2 + (v 1 ^ 2 + ∑ i : Fin n, v i.succ.succ ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

theorem norm_rot (a : ℝ) (v : E n) : ‖rot a v‖ = ‖v‖ := by
  have h : ‖rot a v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [norm_sq_eq, rot_apply_zero, rot_apply_one, rot_apply_succ]
    nlinarith [Real.sin_sq_add_cos_sq a]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem rot_rot (a b : ℝ) (v : E n) : rot b (rot a v) = rot (a + b) v := by
  refine ext_coord ?_ ?_ fun i ↦ rfl
  · simp only [rot_apply_zero, rot_apply_one, Real.cos_add, Real.sin_add]
    ring
  · simp only [rot_apply_zero, rot_apply_one, Real.cos_add, Real.sin_add]
    ring

theorem rot_zero (v : E n) : rot 0 v = v :=
  ext_coord (by simp) (by simp) fun _ ↦ rfl

/-- The twist `v ↦ rot (t ρ(v)) v`. -/
def twistFun (t : ℝ) (v : E n) : E n := rot (t * bump v) v

theorem norm_twistFun (t : ℝ) (v : E n) : ‖twistFun t v‖ = ‖v‖ := norm_rot _ _

theorem bump_twistFun (t : ℝ) (v : E n) : bump (twistFun t v) = bump v := by
  simp only [bump, norm_twistFun]

theorem twistFun_twistFun (a b : ℝ) (v : E n) :
    twistFun b (twistFun a v) = twistFun (a + b) v := by
  rw [twistFun, bump_twistFun, twistFun, rot_rot, twistFun, add_mul]

theorem twistFun_zero (v : E n) : twistFun 0 v = v := by
  rw [twistFun, zero_mul, rot_zero]

theorem contDiff_bump : ContDiff ℝ ∞ (bump : E n → ℝ) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- The twists are smooth in the parameter and the point together. -/
theorem contDiff_twistFun :
    ContDiff ℝ ∞ fun p : ℝ × E n ↦ twistFun p.1 p.2 := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × E n ↦ p.1 * bump p.2 :=
    contDiff_fst.mul (contDiff_bump.comp contDiff_snd)
  have hi : ∀ i, ContDiff ℝ ∞ fun p : ℝ × E n ↦ p.2 i := fun i ↦
    (contDiff_piLp 2).1 contDiff_snd i
  have hc := Real.contDiff_cos.comp ha
  have hs := Real.contDiff_sin.comp ha
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact (hc.mul (hi 0)).sub (hs.mul (hi 1))
  · refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact (hs.mul (hi 0)).add (hc.mul (hi 1))
    · exact hi _

theorem bump_of_half_le {v : E n} (hv : 1 / 2 ≤ ‖v‖) : bump v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg v])

/-- The twists move no point of norm at least `1/2`. -/
theorem twistFun_of_half_le (t : ℝ) {v : E n} (hv : 1 / 2 ≤ ‖v‖) : twistFun t v = v := by
  rw [twistFun, bump_of_half_le hv, mul_zero, rot_zero]

/-- The twist by `t` as a permutation of the space. -/
def twistPerm (t : ℝ) : Equiv.Perm (E n) where
  toFun := twistFun t
  invFun := twistFun (-t)
  left_inv v := by rw [twistFun_twistFun, add_neg_cancel, twistFun_zero]
  right_inv v := by rw [twistFun_twistFun, neg_add_cancel, twistFun_zero]

theorem contMDiff_twistFun (t : ℝ) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ (twistFun (n := n) t) :=
  (contDiff_twistFun.comp (contDiff_const.prodMk contDiff_id)).contMDiff

theorem twistPerm_mem (t : ℝ) : twistPerm (n := n) t ∈ diffDiskBoundary (n + 2) := by
  refine ⟨⟨⟨twistPerm t, contMDiff_twistFun t, contMDiff_twistFun (-t)⟩, rfl⟩, ?_⟩
  have hU : IsOpen {v : E n | 1 / 2 < ‖v‖} := isOpen_lt continuous_const continuous_norm
  have hs : (ball (0 : E n) 1)ᶜ ⊆ {v : E n | 1 / 2 < ‖v‖} := fun v hv ↦ by
    simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at hv
    exact lt_of_lt_of_le (by norm_num) hv
  filter_upwards [hU.mem_nhdsSet.2 hs] with v hv
  exact twistFun_of_half_le t (le_of_lt hv)

/-- The twist by `t`, a diffeomorphism of the disk that is the identity near the boundary. -/
def twist (t : ℝ) : diffDiskBoundary (n + 2) := ⟨twistPerm t, twistPerm_mem t⟩

theorem twist_apply (t : ℝ) (v : E n) :
    (twist (n := n) t : Equiv.Perm (E n)) v = twistFun t v := rfl

theorem twist_mul (a b : ℝ) : twist (n := n) b * twist a = twist (a + b) :=
  Subtype.ext (Equiv.ext fun v ↦ twistFun_twistFun a b v)

theorem twist_zero : twist (n := n) 0 = 1 :=
  Subtype.ext (Equiv.ext fun v ↦ twistFun_zero v)

/-- The point at distance `1/4` on the first axis. -/
def quarter : E n := EuclideanSpace.single 0 (1 / 4)

theorem bump_quarter_pos : 0 < bump (quarter : E n) :=
  Real.smoothTransition.pos_of_pos (by
    rw [quarter, PiLp.norm_single]
    norm_num)

/-- The second coordinate of the image of the point at distance `1/4`. -/
theorem twistFun_quarter_one (t : ℝ) :
    twistFun t (quarter : E n) 1 = Real.sin (t * bump (quarter : E n)) / 4 := by
  rw [twistFun, rot_apply_one]
  simp [quarter]
  ring

/-- No twist by an angle between `0` and `π` is the identity. -/
theorem twist_ne_one {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : twist (n := n) t ≠ 1 := by
  intro h
  have h2 := congrArg (fun g : diffDiskBoundary (n + 2) ↦ (g : Equiv.Perm (E n)) quarter 1) h
  change twistFun t quarter 1 = quarter 1 at h2
  rw [twistFun_quarter_one] at h2
  have h3 : 0 < Real.sin (t * bump (quarter : E n)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos h0 bump_quarter_pos)
      ((mul_le_of_le_one_right h0.le (Real.smoothTransition.le_one _)).trans_lt h1)
  have h4 : (quarter : E n) 1 = 0 := by simp [quarter]
  rw [h4] at h2
  linarith

/-- The family of twists by `|t|` is continuous. -/
theorem continuous_abs_twistFun :
    Continuous fun p : ℝ × E n ↦ twistFun |p.1| p.2 := by
  have h0 : Continuous fun p : ℝ × E n ↦ twistFun p.1 p.2 := contDiff_twistFun.continuous
  have h1 : Continuous fun p : ℝ × E n ↦ ((|p.1|, p.2) : ℝ × E n) := by fun_prop
  have h2 := h0.comp h1
  simpa only [Function.comp_def] using h2

/-- The function `sin (|t| c)` is not differentiable at `0` unless `c = 0`. -/
theorem not_differentiableAt_sin_abs {c : ℝ} (hc : c ≠ 0) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ Real.sin (|t| * c)) 0 := by
  intro h
  have hr : HasDerivAt (fun t : ℝ ↦ Real.sin (t * c)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).sin
  have hl : HasDerivAt (fun t : ℝ ↦ Real.sin (-t * c)) (-c) 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).mul_const c).sin
  have h1 : deriv (fun t : ℝ ↦ Real.sin (|t| * c)) 0 = c :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt
      (hr.hasDerivWithinAt.congr (fun t ht ↦ by rw [abs_of_nonneg ht]) (by simp))
  have h2 : deriv (fun t : ℝ ↦ Real.sin (|t| * c)) 0 = -c :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt
      (hl.hasDerivWithinAt.congr (fun t ht ↦ by rw [abs_of_nonpos ht]) (by simp))
  exact hc (by linarith)

/-- The family of twists by `|t|` is not differentiable in `t` at `t = 0`. -/
theorem not_differentiableAt_abs_twistFun :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ twistFun |t| (quarter : E n)) 0 := by
  intro h
  refine not_differentiableAt_sin_abs (bump_quarter_pos (n := n)).ne' ?_
  have h2 := ((differentiableAt_piLp 2).1 h 1).const_mul 4
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  simp only [twistFun_quarter_one]
  ring

end ComplementaryLemmas.PlaneTwist
