/-
Tests of `Knot.IsSingularKnot` and `Knot.HasOnlyDoublePoints`.
-/
import Canon.Knot.SingularKnot
import Canon.Lemmas.Knot.SingularKnotCircle
import Canon.Lemmas.Knot.SingularKnotExamples

/-!
# Tests of singular knots

The singular knots are the smooth maps of the circle that are not parametrized knots
(`Knot.Link`), equivalently not smooth embeddings in the sense of Mathlib; the smooth maps with
only double points are the singular links with one component (`Knot.MarkedSingularLink`), and those
that are moreover singular knots are the ones with at least one double point.

Maps of the circle are given by periodic curves through `Manifold.circleDescent`.  The plane
figure-eight and the two curves with two double points (in the orders `1 1 2 2` and `1 2 1 2`
along the circle) are singular knots with only double points; the round circle is not a
singular knot; the astroid and the circle run through twice are singular knots that do not
have only double points.
-/

namespace Knot.SingularKnotSanity

open scoped Manifold ContDiff
open Manifold (circleDescent IsDoublePoint)
open BasicSingular

/-! ### Knots, smooth embeddings and singular links -/

/-- A map of the circle to `ℝ³` is a singular knot exactly when it is smooth and the periodic
curve `t ↦ f (exp (i t))` is not a parametrized knot. -/
theorem isSingularKnot_iff_not_link (f : Circle → EuclideanSpace ℝ (Fin 3)) :
    IsSingularKnot f ↔ ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧
      ¬ ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        ∀ t, K 0 t = f (Circle.exp t) :=
  isSingularKnot_iff_not_exists_link f

/-- A map of the circle to `ℝ³` is a singular knot exactly when it is smooth and is not a smooth
embedding in the sense of Mathlib. -/
theorem isSingularKnot_iff_not_smoothEmbedding (f : Circle → EuclideanSpace ℝ (Fin 3)) :
    IsSingularKnot f ↔ ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧
      ¬ Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f :=
  isSingularKnot_iff_not_isSmoothEmbedding f

/-- A smooth map of the circle to `ℝ³` has only double points exactly when the periodic curve
`t ↦ f (exp (i t))` is a singular link with one component and some number of double points. -/
theorem hasOnlyDoublePoints_iff_singularLink {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f) :
    HasOnlyDoublePoints f ↔
      ∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) 1 k),
        ∀ t, K 0 t = f (Circle.exp t) :=
  hasOnlyDoublePoints_iff_exists_singularLink hf

/-- A smooth map of the circle to `ℝ³` is a singular knot with only double points exactly when
the periodic curve `t ↦ f (exp (i t))` is a singular link with one component and at least one
double point. -/
theorem isSingularKnot_and_hasOnlyDoublePoints_iff_singularLink
    {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f) :
    IsSingularKnot f ∧ HasOnlyDoublePoints f ↔
      ∃ (k : ℕ)
        (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (k + 1)),
        ∀ t, K 0 t = f (Circle.exp t) :=
  isSingularKnot_and_hasOnlyDoublePoints_iff hf

/-! ### The figure-eight -/

/-- The plane figure-eight curve `t ↦ (sin t, sin t cos t, 0)` is a singular knot. -/
theorem isSingularKnot_lemniscate : IsSingularKnot (circleDescent lemniscateCurve) :=
  (isSingularKnot_circleDescent_iff contDiff_lemniscateCurve periodic_lemniscateCurve).2
    fun h => lemniscateCurve_not_injective h.1

/-- The figure-eight has only double points. -/
theorem hasOnlyDoublePoints_lemniscate : HasOnlyDoublePoints (circleDescent lemniscateCurve) :=
  lemniscateKnot.hasOnlyDoublePoints_circleDescent

/-- The only double point of the figure-eight is the origin. -/
theorem isDoublePoint_lemniscate_iff (p : EuclideanSpace ℝ (Fin 3)) :
    IsDoublePoint (𝓡 1) (circleDescent lemniscateCurve) p ↔ p = 0 := by
  have h := lemniscateKnot.isDoublePoint_circleDescent_iff p
  constructor
  · intro hp
    obtain ⟨j, hj⟩ := h.1 hp
    rw [← hj]
    exact lemniscateCurve_zero
  · rintro rfl
    exact h.2 ⟨0, lemniscateCurve_zero⟩

/-! ### The two singular knots with two double points -/

/-- The curve `t ↦ (sin t, cos 3t, 0)` is a singular knot. -/
theorem isSingularKnot_parallel : IsSingularKnot (circleDescent parallelCurve) :=
  MarkedSingularLink.isSingularKnot_circleDescent (k := 1) parallelKnot

/-- The curve `t ↦ (sin t, cos 3t, 0)` has only double points. -/
theorem hasOnlyDoublePoints_parallel : HasOnlyDoublePoints (circleDescent parallelCurve) :=
  parallelKnot.hasOnlyDoublePoints_circleDescent

/-- The curve `t ↦ (sin t, cos 3t, 0)` has exactly two double points. -/
theorem ncard_isDoublePoint_parallel :
    {p | IsDoublePoint (𝓡 1) (circleDescent parallelCurve) p}.ncard = 2 :=
  parallelKnot.ncard_isDoublePoint_circleDescent

/-- The space curve `t ↦ (sin 2t (cos t + 1), sin 2t (sin t + 1), cos 2t)` is a singular
knot. -/
theorem isSingularKnot_crossed : IsSingularKnot (circleDescent crossedCurve) :=
  MarkedSingularLink.isSingularKnot_circleDescent (k := 1) crossedKnot

/-- The space curve `t ↦ (sin 2t (cos t + 1), sin 2t (sin t + 1), cos 2t)` has only double
points. -/
theorem hasOnlyDoublePoints_crossed : HasOnlyDoublePoints (circleDescent crossedCurve) :=
  crossedKnot.hasOnlyDoublePoints_circleDescent

/-- The space curve `t ↦ (sin 2t (cos t + 1), sin 2t (sin t + 1), cos 2t)` has exactly two
double points. -/
theorem ncard_isDoublePoint_crossed :
    {p | IsDoublePoint (𝓡 1) (circleDescent crossedCurve) p}.ncard = 2 :=
  crossedKnot.ncard_isDoublePoint_circleDescent

/-- The source's first example.  The map of the circle `exp (i t) ↦ (sin t, cos 3t, 0)` is a
singular knot with only double points, it has exactly two double points, and their four
preimages are met in the order `1 1 2 2` along the circle: the parameters `π/6 < 5π/6` have the
same image, the parameters `7π/6 < 11π/6` have the same image, and the two images are
different. -/
theorem parallel_order :
    (∀ t, circleDescent parallelCurve (Circle.exp t) = !₂[Real.sin t, Real.cos (3 * t), 0]) ∧
      IsSingularKnot (circleDescent parallelCurve) ∧
      HasOnlyDoublePoints (circleDescent parallelCurve) ∧
      {p | IsDoublePoint (𝓡 1) (circleDescent parallelCurve) p}.ncard = 2 ∧
      circleDescent parallelCurve (Circle.exp (Real.pi / 6)) =
        circleDescent parallelCurve (Circle.exp (5 * Real.pi / 6)) ∧
      circleDescent parallelCurve (Circle.exp (7 * Real.pi / 6)) =
        circleDescent parallelCurve (Circle.exp (11 * Real.pi / 6)) ∧
      circleDescent parallelCurve (Circle.exp (Real.pi / 6)) ≠
        circleDescent parallelCurve (Circle.exp (7 * Real.pi / 6)) := by
  refine ⟨fun t => Manifold.circleDescent_exp periodic_parallelCurve t, isSingularKnot_parallel,
    hasOnlyDoublePoints_parallel, ncard_isDoublePoint_parallel, ?_⟩
  simp only [Manifold.circleDescent_exp periodic_parallelCurve]
  refine ⟨parallelKnot.apply_branch 0, parallelKnot.apply_branch 1, fun h => ?_⟩
  have h1 := (parallelKnot.apply_branch_eq_iff (j := 0) (j' := 1) (b := true) (b' := true)).1 h
  exact absurd h1 (by decide)

/-- The two double points of `t ↦ (sin t, cos 3t, 0)` are `(1/2, 0, 0)` and `(-1/2, 0, 0)`. -/
theorem isDoublePoint_parallel_iff (p : EuclideanSpace ℝ (Fin 3)) :
    IsDoublePoint (𝓡 1) (circleDescent parallelCurve) p ↔
      p = !₂[1 / 2, 0, 0] ∨ p = !₂[-(1 / 2), 0, 0] := by
  have h3 := sqrt_three_sq
  have e1 : parallelCurve (Real.pi / 6) = !₂[1 / 2, 0, 0] := by
    rw [parallelCurve_of_cos_sq (by rw [Real.cos_pi_div_six, div_pow, h3]; norm_num),
      Real.sin_pi_div_six]
  have e2 : parallelCurve (7 * Real.pi / 6) = !₂[-(1 / 2), 0, 0] := by
    rw [parallelCurve_of_cos_sq (by rw [cos_seven_pi_div_six, neg_sq, div_pow, h3]; norm_num),
      sin_seven_pi_div_six]
  have h := parallelKnot.isDoublePoint_circleDescent_iff p
  constructor
  · intro hp
    obtain ⟨j, hj⟩ := h.1 hp
    fin_cases j
    · have hj' : parallelCurve (Real.pi / 6) = p := hj
      exact Or.inl (hj'.symm.trans e1)
    · have hj' : parallelCurve (7 * Real.pi / 6) = p := hj
      exact Or.inr (hj'.symm.trans e2)
  · rintro (rfl | rfl)
    · exact h.2 ⟨0, e1⟩
    · exact h.2 ⟨1, e2⟩

/-- The source's second example.  The map of the circle
`exp (i t) ↦ (sin 2t (cos t + 1), sin 2t (sin t + 1), cos 2t)` is a singular knot with only
double points, it has exactly two double points, and their four preimages are met in the order
`1 2 1 2` along the circle: the parameters `0 < π` have the same image, the parameters
`π/2 < 3π/2` have the same image, and the two images are different. -/
theorem crossed_order :
    (∀ t, circleDescent crossedCurve (Circle.exp t) =
        !₂[Real.sin (2 * t) * (Real.cos t + 1), Real.sin (2 * t) * (Real.sin t + 1),
          Real.cos (2 * t)]) ∧
      IsSingularKnot (circleDescent crossedCurve) ∧
      HasOnlyDoublePoints (circleDescent crossedCurve) ∧
      {p | IsDoublePoint (𝓡 1) (circleDescent crossedCurve) p}.ncard = 2 ∧
      circleDescent crossedCurve (Circle.exp 0) = circleDescent crossedCurve (Circle.exp Real.pi) ∧
      circleDescent crossedCurve (Circle.exp (Real.pi / 2)) =
        circleDescent crossedCurve (Circle.exp (3 * Real.pi / 2)) ∧
      circleDescent crossedCurve (Circle.exp 0) ≠
        circleDescent crossedCurve (Circle.exp (Real.pi / 2)) := by
  refine ⟨fun t => Manifold.circleDescent_exp periodic_crossedCurve t, isSingularKnot_crossed,
    hasOnlyDoublePoints_crossed, ncard_isDoublePoint_crossed, ?_⟩
  simp only [Manifold.circleDescent_exp periodic_crossedCurve]
  refine ⟨crossedKnot.apply_branch 0, crossedKnot.apply_branch 1, fun h => ?_⟩
  have h1 := (crossedKnot.apply_branch_eq_iff (j := 0) (j' := 1) (b := true) (b' := true)).1 h
  exact absurd h1 (by decide)

/-! ### The round circle, the astroid and the circle run through twice -/

/-- The round circle is not a singular knot: it is an embedding. -/
theorem not_isSingularKnot_circle : ¬ IsSingularKnot (circleDescent unknotCurve) := fun h =>
  (isSingularKnot_circleDescent_iff contDiff_unknotCurve periodic_unknotCurve).1 h
    ⟨fun _ _ hst => unknotCurve_injective hst, deriv_unknotCurve_ne_zero⟩

/-- The round circle has only double points: it has no multiple point at all. -/
theorem hasOnlyDoublePoints_circle : HasOnlyDoublePoints (circleDescent unknotCurve) :=
  (hasOnlyDoublePoints_circleDescent_iff contDiff_unknotCurve periodic_unknotCurve).2
    ⟨deriv_unknotCurve_ne_zero, fun _ _ hst hne => absurd (unknotCurve_injective hst) hne⟩

/-- The astroid `t ↦ (cos³ t, sin³ t, 0)` is a singular knot: it is injective, but its
derivative vanishes at the cusps. -/
theorem isSingularKnot_astroid : IsSingularKnot (circleDescent astroidCurve) :=
  (isSingularKnot_circleDescent_iff contDiff_astroidCurve periodic_astroidCurve).2
    fun h => h.2 0 deriv_astroidCurve_zero

/-- The astroid does not have only double points: its derivative vanishes at the cusps. -/
theorem not_hasOnlyDoublePoints_astroid : ¬ HasOnlyDoublePoints (circleDescent astroidCurve) :=
  fun h => ((hasOnlyDoublePoints_circleDescent_iff contDiff_astroidCurve
    periodic_astroidCurve).1 h).1 0 deriv_astroidCurve_zero

/-- The circle run through twice is a singular knot. -/
theorem isSingularKnot_doubledCircle : IsSingularKnot (circleDescent doubledCircleCurve) :=
  (isSingularKnot_circleDescent_iff contDiff_doubledCircleCurve periodic_doubledCircleCurve).2
    fun h => not_exists_zero_sub_pi (h.1 0 Real.pi doubledCircleCurve_zero_eq_pi)

/-- The circle run through twice does not have only double points, although its derivative
vanishes nowhere: at each of its points the two branches are tangent. -/
theorem not_hasOnlyDoublePoints_doubledCircle :
    ¬ HasOnlyDoublePoints (circleDescent doubledCircleCurve) := by
  intro h
  obtain ⟨hli, -⟩ := ((hasOnlyDoublePoints_circleDescent_iff contDiff_doubledCircleCurve
    periodic_doubledCircleCurve).1 h).2 0 Real.pi doubledCircleCurve_zero_eq_pi
      not_exists_zero_sub_pi
  rw [deriv_doubledCircleCurve_zero_eq_pi, LinearIndependent.pair_iff] at hli
  exact one_ne_zero (hli 1 (-1) (by simp)).1

/-! ### Maps that are constant or not smooth -/

/-- A constant map of the circle is a singular knot. -/
theorem isSingularKnot_const (p : EuclideanSpace ℝ (Fin 3)) :
    IsSingularKnot fun _ : Circle => p :=
  ⟨contMDiff_const, fun h =>
    circleExp_ne_one Real.pi_pos (by linarith [Real.pi_pos]) (h.1 rfl)⟩

/-- A constant map of the circle does not have only double points. -/
theorem not_hasOnlyDoublePoints_const (p : EuclideanSpace ℝ (Fin 3)) :
    ¬ HasOnlyDoublePoints fun _ : Circle => p := fun h => h.1 1 mfderiv_const

/-- The map with the value `(1, 0, 0)` at one point and `0` elsewhere is not a singular knot,
although it is not injective: it is not smooth. -/
theorem not_isSingularKnot_jumpMap : ¬ IsSingularKnot jumpMap := fun h =>
  not_continuous_jumpMap h.1.continuous

/-! ### First properties -/

/-- A singular knot with only double points is not injective. -/
theorem not_injective_of_hasOnlyDoublePoints {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (h : IsSingularKnot f) (h' : HasOnlyDoublePoints f) : ¬ Function.Injective f :=
  fun hinj => h.2 ⟨hinj, h'.1⟩

/-- A singular knot with only double points has a double point. -/
theorem exists_isDoublePoint {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (h : IsSingularKnot f) (h' : HasOnlyDoublePoints f) : ∃ p, IsDoublePoint (𝓡 1) f p := by
  have hinj := not_injective_of_hasOnlyDoublePoints h h'
  rw [Function.Injective] at hinj
  push Not at hinj
  obtain ⟨z, w, hzw, hne⟩ := hinj
  exact ⟨f z, h'.2 (f z) ⟨z, w, hne, rfl, hzw.symm⟩⟩

/-- A smooth map of the circle with only double points has finitely many double points. -/
theorem finite_isDoublePoint {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f) (h : HasOnlyDoublePoints f) :
    {p | IsDoublePoint (𝓡 1) f p}.Finite :=
  h.finite_doublePoints hf

/-- An injective map of the circle has only double points exactly when its differential
vanishes nowhere. -/
theorem hasOnlyDoublePoints_iff_of_injective {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hinj : Function.Injective f) :
    HasOnlyDoublePoints f ↔ ∀ z, mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f z ≠ 0 :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ ⟨_, _, hzw, hz, hw⟩ => absurd (hinj (hz.trans hw.symm)) hzw⟩⟩

/-- A smooth map of the circle with only double points is a singular knot exactly when it is
not injective. -/
theorem isSingularKnot_iff_not_injective {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f) (h : HasOnlyDoublePoints f) :
    IsSingularKnot f ↔ ¬ Function.Injective f :=
  ⟨fun hs => not_injective_of_hasOnlyDoublePoints hs h, fun hinj => ⟨hf, fun hemb => hinj hemb.1⟩⟩

end Knot.SingularKnotSanity
