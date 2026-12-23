/-
A function that vanishes on a knot and on radii of its tube.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalRightInverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A function on a tube which vanishes on radii

For points `a j` of a knot and directions `v j`, a smooth function on a tube around the knot
vanishes exactly on the knot and on the radii over `a j` in the direction `v j`, and grows along all
other radii of the meridian discs.

## Main definitions and results

* `Checks.Tunnels.spokeFn a v`, `Checks.Tunnels.spokeLevel a v T`: the function in the coordinates
  of the tube and on the manifold.
* `Checks.Tunnels.spokeFn_eq_zero_iff`, `Checks.Tunnels.exists_hasDerivAt_spokeFn`: its zeros and
  its growth.
-/

open Set Function Filter Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Checks.Tunnels

/-- A smooth function of the plane that vanishes exactly at the real numbers from zero on. -/
def rayFn (u : ℂ) : ℝ := u.im ^ 2 + -u.re * Real.smoothTransition (-u.re)

/-- The product of a number and the transition is not negative. -/
theorem mul_smoothTransition_nonneg (x : ℝ) : 0 ≤ x * Real.smoothTransition x := by
  rcases le_or_gt x 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]
  · exact mul_nonneg h.le (Real.smoothTransition.nonneg x)

/-- The function is not negative. -/
theorem rayFn_nonneg (u : ℂ) : 0 ≤ rayFn u :=
  add_nonneg (sq_nonneg _) (mul_smoothTransition_nonneg _)

/-- The zeros of the function. -/
theorem rayFn_eq_zero_iff {u : ℂ} : rayFn u = 0 ↔ 0 ≤ u.re ∧ u.im = 0 := by
  rw [rayFn, add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_smoothTransition_nonneg _),
    sq_eq_zero_iff, mul_eq_zero, Real.smoothTransition.zero_iff_nonpos, neg_nonpos, neg_eq_zero,
    and_comm]
  exact and_congr_left' ⟨fun h => h.elim ge_of_eq id, Or.inr⟩

/-- The function is smooth. -/
theorem contDiff_rayFn : ContDiff ℝ ∞ rayFn := by
  have hr : ContDiff ℝ ∞ fun u : ℂ => -u.re := reCLM.contDiff.neg
  exact (imCLM.contDiff.pow 2).add (hr.mul (Real.smoothTransition.contDiff.comp hr))

/-- The function does not decrease along the half lines from the origin. -/
theorem rayFn_mul_le (u : ℂ) {r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') :
    rayFn (r * u) ≤ rayFn (r' * u) := by
  simp only [rayFn, re_ofReal_mul, im_ofReal_mul]
  refine add_le_add ?_ ?_
  · rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h 2) (sq_nonneg _)
  · rcases le_or_gt 0 u.re with hu | hu
    · rw [Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 (mul_nonneg hr hu)), mul_zero]
      exact mul_smoothTransition_nonneg _
    · have h1 : -(r * u.re) ≤ -(r' * u.re) := neg_le_neg (mul_le_mul_of_nonpos_right h hu.le)
      have h2 : 0 ≤ -(r * u.re) := neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hr hu.le)
      exact mul_le_mul h1 (Real.smoothTransition.monotone h1) (Real.smoothTransition.nonneg _)
        (h2.trans h1)

variable {J : Type*} [Fintype J] (a : J → ℝ) (v : J → ℂ)

/-- A function on the parameters of a tube that vanishes exactly on the core and the half lines from
its points `a j` in the directions `v j`. -/
def spokeFn (p : ℝ × ℂ) : ℝ :=
  ‖p.2‖ ^ 2 * ∏ j, (1 - Real.cos (p.1 - a j) + rayFn (p.2 * conj (v j)))

/-- The factors of the function are not negative. -/
theorem factor_nonneg (s b : ℝ) (u : ℂ) : 0 ≤ 1 - Real.cos (s - b) + rayFn u :=
  add_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (rayFn_nonneg u)

/-- The function is not negative. -/
theorem spokeFn_nonneg (p : ℝ × ℂ) : 0 ≤ spokeFn a v p :=
  mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => factor_nonneg _ _ _)

/-- The zeros of the function. -/
theorem spokeFn_eq_zero_iff {p : ℝ × ℂ} : spokeFn a v p = 0 ↔ p.2 = 0 ∨
    ∃ j, Real.cos (p.1 - a j) = 1 ∧ 0 ≤ (p.2 * conj (v j)).re ∧ (p.2 * conj (v j)).im = 0 := by
  simp only [spokeFn, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and,
    add_eq_zero_iff_of_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (rayFn_nonneg _),
    rayFn_eq_zero_iff, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- The function is smooth. -/
theorem contDiff_spokeFn : ContDiff ℝ ∞ (spokeFn a v) := by
  refine ((contDiff_norm_sq ℝ).comp contDiff_snd).mul (contDiff_prod fun j _ => ?_)
  exact (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_fst.sub contDiff_const))).add
    (contDiff_rayFn.comp (contDiff_snd.mul contDiff_const))

/-- The function has the period of the tube. -/
theorem spokeFn_add_int_mul (s : ℝ) (k : ℤ) (w : ℂ) :
    spokeFn a v (s + k * (2 * Real.pi), w) = spokeFn a v (s, w) := by
  simp only [spokeFn, add_sub_right_comm, Real.cos_add_int_mul_two_pi]

/-- The function grows along the radii of the meridian discs. -/
theorem exists_hasDerivAt_spokeFn (s : ℝ) (w : ℂ) : ∃ d, 2 * spokeFn a v (s, w) ≤ d ∧
    HasDerivAt (fun r : ℝ => spokeFn a v (s, r * w)) d 1 := by
  set β : ℝ → ℝ := fun r => ∏ j, (1 - Real.cos (s - a j) + rayFn (r * w * conj (v j)))
  have hβ : ContDiff ℝ ∞ β := contDiff_prod fun j _ => contDiff_const.add
    (contDiff_rayFn.comp ((ofRealCLM.contDiff.mul contDiff_const).mul contDiff_const))
  have hm : MonotoneOn β (Ici 0) := fun r hr r' _ h => Finset.prod_le_prod
    (fun _ _ => factor_nonneg _ _ _) fun j _ => by
      simp only [mul_assoc]
      exact (add_le_add_iff_left _).2 (rayFn_mul_le _ hr h)
  have hd : 0 ≤ deriv β 1 :=
    hm.derivWithin_nonneg.trans_eq (derivWithin_of_mem_nhds (Ici_mem_nhds one_pos))
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 * ‖w‖ ^ 2) (2 * ‖w‖ ^ 2) 1 :=
    ((hasDerivAt_pow 2 (1 : ℝ)).mul_const _).congr_deriv (by simp)
  refine ⟨_, ?_, (h1.mul ((hβ.differentiable (by simp)) 1).hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun r => ?_)⟩
  · have h2 : spokeFn a v (s, w) = ‖w‖ ^ 2 * β 1 := by simp [spokeFn, β]
    rw [h2, mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · simp [spokeFn, β, mul_pow]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The function `spokeFn` as a function on the manifold, zero off the tube. -/
def spokeLevel : M → ℝ := extend (T 0) (spokeFn a v) 0

/-- The value of the function at a point of the tube. -/
theorem spokeLevel_apply (p : ℝ × ℂ) : spokeLevel a v T (T 0 p) = spokeFn a v p := by
  refine FactorsThrough.extend_apply (fun p q h => ?_) _ p
  obtain ⟨-, hw, k, hk⟩ := T.injective (s := p.1) (t := q.1) (w := p.2) (w' := q.2) h
  rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), hw, ← spokeFn_add_int_mul a v q.1 k, ← hk,
    add_sub_cancel]

/-- The function is smooth at the points of the tube. -/
theorem contMDiffAt_spokeLevel [IsManifold (𝓡 3) ∞ M] (p : ℝ × ℂ) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (spokeLevel a v T) (T 0 p) :=
  Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (T.contMDiff_self 0 p)
    (T.mfderiv_self_bijective 0 p) (contDiff_spokeFn a v).contMDiff.contMDiffAt
    (Eventually.of_forall (spokeLevel_apply a v T))

end Checks.Tunnels
