/-
Tests of the saddle-point decomposition.
-/
import Canon.Geometry.Manifold.ChernSimons.SaddlePoint
import Canon.Lemmas.Gauge.ChernSimons.TorusLines
import Canon.Gauge.HolonomyRepresentation.Sanity

/-!
# Tests for `ChernSimons.SaddlePointExpansion`

* The meridian condition: the phase is `-1` at `a = 1`; the trivial connection has the meridian
  holonomy of `a = 0` and not that of `a = 1`, and it is in the fixed gauge for `a = 0`.
* Decompositions with any coefficients exist for every knot, tube and `a`.
* The classical action is `∫ trace`: on the torus a connection with action `-π / 2` at level one
  has `S = -2π²`, so that `exp (ik S / 4π)` is the weight of the level-`k` action.
* A summand: `exp (ik S / 4π)` at order zero, `exp (i c₁ / 2)` from the first coefficient.
-/

noncomputable section

namespace ChernSimons.SaddlePointSanity

set_option maxSynthPendingDepth 3

open SaddlePointExpansion TorusLines Manifold
open scoped Manifold ContDiff Real Matrix.Norms.L2Operator

/-- The unit sphere of `ℝ⁴`. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The knot complement is locally compact, being open in the sphere. -/
local instance : LocallyCompactSpace K.complement := K.complement.isOpen.locallyCompactSpace

/-- At `a = 1` the phase is the central element `-1`, at `a = 1/2` it is `diag (i, -i)`. -/
theorem meridianPhase_values :
    meridianPhase 1 = -1 ∧ meridianPhase (1 / 2) = Matrix.diagonal ![Complex.I, -Complex.I] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [meridianPhase, Complex.exp_neg, Complex.exp_pi_mul_I]
  · have e : Complex.exp ((π : ℂ) * (1 / 2 : ℂ) * Complex.I) = Complex.I := by
      rw [show (π : ℂ) * (1 / 2 : ℂ) = (π : ℂ) / 2 by ring]
      exact exp_half_pi
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [meridianPhase, Complex.exp_neg, e, -one_div]

/-- Around the core the form of the fixed gauge has the period `π a diag (i, -i)`, and along the
core it is `b diag (i, -i)`. -/
theorem boundaryForm_values (a b : ℝ) :
    boundaryForm a b 1 (0, 2 * π * Complex.I) =
        (π * a) • Matrix.diagonal ![Complex.I, -Complex.I] ∧
      boundaryForm a b 1 (1, 0) = b • Matrix.diagonal ![Complex.I, -Complex.I] := by
  refine ⟨?_, by simp [boundaryForm]⟩
  rw [boundaryForm, show a / 2 * ((2 * π * Complex.I : ℂ) / 1).im + b * 0 = π * a by simp; ring]

/-- The punctured disc has the small radii and not the large ones or the centre. -/
theorem puncturedDisc_values :
    (1 / 2 : ℂ) ∈ puncturedDisc ∧ (0 : ℂ) ∉ puncturedDisc ∧ (2 : ℂ) ∉ puncturedDisc := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun h => h.1 rfl, fun h => ?_⟩
  have := h.2
  norm_num at this

/-- The meridian is a smooth loop of the complement. -/
theorem contMDiff_meridianLoop (T : Knot.Tube K) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (meridianLoop T) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  refine (T.contMDiff 0).comp (contMDiff_const.prodMk ?_)
  exact ((((contDiff_const (c := (2 * π : ℂ))).mul Complex.ofRealCLM.contDiff).mul
    contDiff_const).cexp).contMDiff

/-- The trivial connection has the meridian holonomy of `a = 0`, and not that of `a = 1`. -/
theorem hasMeridianHolonomy_trivial (T : Knot.Tube K) :
    HasMeridianHolonomy T 0 (Gauge.Connection.trivial (𝓡 3) K.complement _) ∧
      ¬ HasMeridianHolonomy T 1 (Gauge.Connection.trivial (𝓡 3) K.complement _) := by
  have h1 := Gauge.HolonomyRepresentationSanity.hasHolonomyAlong_trivial
    (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) (contMDiff_meridianLoop T).contMDiffOn
  refine ⟨⟨1, ?_⟩, ?_⟩
  · convert h1 using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [meridianPhase]
  · rintro ⟨h, hh⟩
    have e := Gauge.HolonomyRepresentationSanity.hasHolonomyAlong_unique hh h1
    rw [meridianPhase_values.1] at e
    have hs : (h : Matrix (Fin 2) (Fin 2) ℂ) * star (h : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 h.2).1
    rw [mul_neg_one, neg_mul, hs] at e
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => (X 0 0).re) e
    norm_num at this

/-- The trivial connection is in the fixed gauge for `a = 0`. -/
theorem isInBoundaryGauge_trivial (T : Knot.Tube K) :
    IsInBoundaryGauge T 0 (Gauge.Connection.trivial (𝓡 3) K.complement _) :=
  ⟨0, fun t w _ v => by simp [boundaryForm, Gauge.Connection.trivial]⟩

/-- The trivial connection gives a saddle point for `a = 0`. -/
theorem nonempty_saddle (T : Knot.Tube K) : Nonempty (Saddle T 0) :=
  ⟨Saddle.mk ⟨Gauge.Connection.trivial (𝓡 3) K.complement _,
    Gauge.ConnectionSanity.isFlat_trivial, (hasMeridianHolonomy_trivial T).1⟩⟩

/-- Decompositions with any coefficients exist. -/
theorem exists_expansion (T : Knot.Tube K) (a : ℝ) (c : Saddle T a → ℕ → ℂ) :
    ∃ E : SaddlePointExpansion T a, E.loop = c := by
  classical
  refine ⟨⟨fun α => if h : ∃ A, IsInBoundaryGauge T a A.1 ∧ Saddle.mk A = α then
    classicalAction ((Manifold.sphereOrientation 3).restrictOpens K.complement) h.choose.1
    else 0, c, fun α h => ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩⟩, rfl⟩
  rw [dif_pos h]

/-- The classical value at the trivial class is the action of a connection gauge equivalent to
the trivial one and in the fixed gauge. -/
theorem classicalValue_trivial (T : Knot.Tube K) (E : SaddlePointExpansion T 0)
    (h0 : (Gauge.Connection.trivial (𝓡 3) K.complement
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)).IsFlat ∧
      HasMeridianHolonomy T 0 (Gauge.Connection.trivial (𝓡 3) K.complement _)) :
    ∃ A, IsInBoundaryGauge T 0 A.1 ∧ Saddle.mk A = Saddle.mk ⟨_, h0⟩ ∧
      E.classicalValue (Saddle.mk ⟨_, h0⟩) =
        classicalAction ((Manifold.sphereOrientation 3).restrictOpens K.complement) A.1 :=
  E.classicalValue_eq _ ⟨⟨_, h0⟩, isInBoundaryGauge_trivial T, rfl⟩

/-- The classical action is the integral of the trace form: `-2π²` for the torus connection
whose action at level one is `-π / 2`. -/
theorem classicalAction_torus :
    classicalAction (FlatTorus.orientation 3)
      (Gauge.Connection.flatTorusLinear phaseCoeff phaseCoeff_mem) = -(2 * π ^ 2) := by
  have h := action_phaseCoeff
  unfold Gauge.chernSimonsActionAtLevel at h
  unfold classicalAction
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e : Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
      (Gauge.chernSimons.form (Gauge.Connection.flatTorusLinear phaseCoeff phaseCoeff_mem)) =
        ((-(2 * π ^ 2) : ℝ) : ℂ) := by
    change _ * Manifold.integral (𝓡 3) (FlatTorus.orientation 3) (Gauge.chernSimons.form _) = _ at h
    field_simp at h
    push_cast
    linear_combination (1 / 2 : ℂ) * h
  rw [e, Complex.ofReal_re]

/-- A summand at order zero: `exp (ik S / 4π)`; at level `2` with `S = 2π²` it is `-1`. -/
theorem term_zero_two (c : ℕ → ℂ) : term 2 (2 * π ^ 2) c 0 = -1 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [term, ← Complex.exp_pi_mul_I, show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide]
  congr 1
  rw [Finset.sum_empty]
  push_cast
  field_simp
  ring

/-- The first coefficient enters through `exp (i c₁ / 2)`, whatever the level. -/
theorem term_one (k : ℤ) (hk : k ≠ 0) (c : ℕ → ℂ) :
    term k 0 c 1 = Complex.exp (Complex.I / 2 * c 1) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
  rw [term, Finset.Icc_self, Finset.sum_singleton]
  congr 1
  push_cast
  field_simp
  ring

/-- The sum adds the contributions of the classes: with one class it is that contribution. -/
theorem partialSum_of_unique (T : Knot.Tube K) (a : ℝ) [Unique (Saddle T a)]
    (E : SaddlePointExpansion T a) (k : ℤ) (n : ℕ) :
    E.partialSum k n = term k (E.classicalValue default) (E.loop default) n :=
  finsum_unique _

end ChernSimons.SaddlePointSanity

end
