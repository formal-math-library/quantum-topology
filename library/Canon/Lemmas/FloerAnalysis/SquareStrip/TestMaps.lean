/-
Bounded linear maps of smooth functions on a wide strip.
-/
import Canon.Lemmas.Analysis.DominatedMaps
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths

/-!
# Linear maps of test functions

Lemmas only.  A linear map that is defined for smooth functions with compact support on the plane
which are real on the edges of the strip `[α, β] × ℝ`, and is bounded by the square integral over
the strip, extends to a continuous linear map of square integrable paths of functions on `[α, β]`.

## Main results

* `FloerAnalysis.IsPlanePath.norm_sq_eq_integral`: the norms of paths.
* `FloerAnalysis.exists_pathMap`: functions as paths, linearly.
* `FloerAnalysis.exists_clm_of_isStripTest`
-/

open MeasureTheory Set
open FurtherProofs.InstantonKnot (SquarePaths)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ}

/-- A function on the plane gives one path. -/
theorem IsPlanePath.unique {f : ℂ → EuclideanSpace ℂ (Fin d)}
    {u v : SquarePaths (IntervalFunctions d α β)} (hu : IsPlanePath f u) (hv : IsPlanePath f v) :
    u = v :=
  Lp.ext (by filter_upwards [hu, hv] with t h h' using Lp.ext (h.trans h'.symm))

/-- Combinations of functions give combinations of paths. -/
theorem IsPlanePath.add_smul {f g : ℂ → EuclideanSpace ℂ (Fin d)}
    {u v : SquarePaths (IntervalFunctions d α β)} (hu : IsPlanePath f u) (hv : IsPlanePath g v)
    (x y : ℝ) : IsPlanePath (x • f + y • g) (x • u + y • v) := by
  filter_upwards [hu, hv, Lp.coeFn_add (x • u) (y • v), Lp.coeFn_smul x u, Lp.coeFn_smul y v]
    with t h h' h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply]
  filter_upwards [h, h', Lp.coeFn_add (x • u t) (y • v t), Lp.coeFn_smul x (u t),
    Lp.coeFn_smul y (v t)] with s h h' h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h, h']
  rfl

/-- The norms of paths of functions with supports in the strip. -/
theorem IsPlanePath.norm_sq_eq_integral {f : ℂ → EuclideanSpace ℂ (Fin d)}
    {u : SquarePaths (IntervalFunctions d α β)} (hu : IsPlanePath f u) (hf : Continuous f)
    (h : ∀ z : ℂ, z.re ∉ Icc α β → f z = 0) : ‖u‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hu.inner_eq hu hf.aestronglyMeasurable hf.aestronglyMeasurable]
  simp only [real_inner_self_eq_norm_sq]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [h z hz]

/-- **Functions as paths**, for a linear space of continuous functions with compact support. -/
theorem exists_pathMap {M : Submodule ℝ (ℂ → EuclideanSpace ℂ (Fin d))}
    (hM : ∀ a ∈ M, Continuous a ∧ HasCompactSupport a) :
    ∃ e : M →ₗ[ℝ] SquarePaths (IntervalFunctions d α β), ∀ a : M, IsPlanePath a (e a) := by
  choose p hp using fun a : M => exists_isPlanePath (α := α) (β := β) (hM a a.2).1 (hM a a.2).2
  exact ⟨{ toFun := p
           map_add' := fun a b => (hp (a + b)).unique (by
            simpa using (hp a).add_smul (hp b) 1 1)
           map_smul' := fun c a => (hp (c • a)).unique (by
            simpa using (hp a).add_smul (hp a) c 0) }, hp⟩

/-- Combinations of test functions. -/
private theorem isStripTest_add_smul {a b : ℂ → EuclideanSpace ℂ (Fin d)} (ha : IsStripTest α β a)
    (hb : IsStripTest α β b) (x y : ℝ) : IsStripTest α β (x • a + y • b) where
  contDiff := (ha.contDiff.const_smul x).add (hb.contDiff.const_smul y)
  hasCompactSupport := .add (ha.hasCompactSupport.smul_left (f := fun _ => x))
    (hb.hasCompactSupport.smul_left (f := fun _ => y))
  left t := by
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, ha.left, hb.left]
  right t := by
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, ha.right, hb.right]

variable (d α β) in
/-- The space of the test functions. -/
private def stripTests : Submodule ℝ (ℂ → EuclideanSpace ℂ (Fin d)) where
  carrier := {a | IsStripTest α β a}
  add_mem' {a b} ha hb := by simpa using isStripTest_add_smul ha hb 1 1
  zero_mem' := ⟨contDiff_const, .zero, fun _ => map_zero _, fun _ => map_zero _⟩
  smul_mem' c a ha := by simpa using isStripTest_add_smul ha ha c 0

/-- **Maps of test functions** that are linear and bounded by the square integral over the strip
come from continuous linear maps of square integrable paths. -/
theorem exists_clm_of_isStripTest {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : (ℂ → EuclideanSpace ℂ (Fin d)) → H} {C : ℝ}
    (hT : ∀ a b : ℂ → EuclideanSpace ℂ (Fin d), IsStripTest α β a → IsStripTest α β b → ∀ x y : ℝ,
      T (fun z => x • a z + y • b z) = x • T a + y • T b)
    (hC : ∀ a, IsStripTest α β a → ‖T a‖ ^ 2 ≤ C * ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖a z‖ ^ 2) :
    ∃ N : SquarePaths (IntervalFunctions d α β) →L[ℝ] H, (∀ x, ‖N x‖ ^ 2 ≤ |C| * ‖x‖ ^ 2) ∧
      ∀ a u, IsStripTest α β a → IsPlanePath a u → N u = T a := by
  obtain ⟨e, he⟩ := exists_pathMap (α := α) (β := β) (M := stripTests d α β)
    fun a ha => ⟨ha.contDiff.continuous, ha.hasCompactSupport⟩
  have hT' (a b : stripTests d α β) (x y : ℝ) :
      T (x • (a : ℂ → EuclideanSpace ℂ (Fin d)) + y • (b : ℂ → EuclideanSpace ℂ (Fin d))) =
        x • T a + y • T b := hT a b a.2 b.2 x y
  let f : stripTests d α β →ₗ[ℝ] H :=
    { toFun := fun a => T a
      map_add' := fun a b => by simpa using hT' a b 1 1
      map_smul' := fun c a => by simpa using hT' a a c 0 }
  obtain ⟨N, hN, hNe⟩ := e.exists_clm_apply_eq f (Real.sqrt_nonneg |C|) fun a => by
    refine le_of_sq_le_sq ?_ (by positivity)
    have ha := a.2.contDiff.continuous.aestronglyMeasurable (μ := volume)
    have h1 := (he a).inner_eq (he a) ha ha
    simp only [real_inner_self_eq_norm_sq] at h1
    rw [mul_pow, Real.sq_sqrt (abs_nonneg C), h1]
    exact (hC a a.2).trans (by gcongr; exact le_abs_self C)
  refine ⟨N, fun x => ?_, fun a u ha hu => ?_⟩
  · refine (pow_le_pow_left₀ (norm_nonneg _) (hN x) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (abs_nonneg C)]
  · rw [hu.unique (he ⟨a, ha⟩), hNe]
    rfl

end FloerAnalysis
