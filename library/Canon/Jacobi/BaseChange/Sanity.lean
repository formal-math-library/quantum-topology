import Canon.Jacobi.BaseChange
import Canon.Jacobi.Truncation.Sanity
import Canon.Lemmas.Jacobi.BaseChange
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Tests for the extension of the coefficients of formal series of trivalent graphs

The extension of the coefficients along a ring homomorphism `φ : R → S` sends a graph, read as a
formal series, to the same graph, and a multiple `r • x` to `φ r • x'`, where `x'` is the image
of `x`. It is applied to every term, so it carries the infinite series `1 + θ + θ² + ⋯` over `R`
to the same series over `S`. Along the identity it is the identity, and the extension along a
composite is the composite of the extensions. From the rational to the complex numbers it is
injective, so a series with rational coefficients is determined by the series with complex
coefficients that it gives, and it is not surjective: the series `i • 1` has no rational form.
-/

noncomputable section

namespace Jacobi.Space.BaseChangeSanity

open Jacobi Jacobi.Space

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T)

/-- Property. The extension of the coefficients is applied to every term of a formal series. -/
theorem component_baseChange (d : ℕ) (x : Completed R) :
    GradedCompletion.component (degreePart S) d (Completed.baseChange φ x) =
      Space.baseChange φ Empty (GradedCompletion.component (degreePart R) d x) :=
  PowerSeries.coeff_mk d fun d =>
    Space.baseChange φ Empty (PowerSeries.coeff d (x : PowerSeries (Space R Empty)))

/-- Value. The extension of the coefficients sends a graph, read as a formal series, to the same
graph. -/
theorem baseChange_graphSeries {V : Type*} [Fintype V] (D : Diagram V Empty) {d : ℕ}
    (hV : Fintype.card V = 2 * d) :
    Completed.baseChange φ (TruncationSanity.graphSeries R D hV) =
      TruncationSanity.graphSeries S D hV := by
  refine GradedCompletion.ext fun e => ?_
  rw [component_baseChange, TruncationSanity.component_graphSeries,
    TruncationSanity.component_graphSeries]
  split_ifs
  · exact baseChange_cls φ D
  · exact map_zero _

/-- Value. The extension of the coefficients sends the multiple `r • x` of a formal series to
`φ r • x'`, where `x'` is the image of `x`: it is applied to the coefficients. -/
theorem baseChange_smul (r : R) (x : Completed R) :
    Completed.baseChange φ (r • x) = φ r • Completed.baseChange φ x := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_baseChange, LinearMap.map_smul, map_smulₛₗ, LinearMap.map_smul,
    component_baseChange]

/-- Value. The extension of the coefficients carries the infinite series `1 + θ + θ² + ⋯` of the
powers of the theta graph over `R` to the same series over `S`. -/
theorem baseChange_thetaGeometric :
    Completed.baseChange φ (TruncationSanity.thetaGeometric R) =
      TruncationSanity.thetaGeometric S := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_baseChange, TruncationSanity.component_thetaGeometric,
    TruncationSanity.component_thetaGeometric]
  have h : ∀ j : ℕ, Space.baseChange φ Empty (Diagram.theta.cls R ^ j) =
      Diagram.theta.cls S ^ j := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, baseChange_one]
    | succ j ih => rw [pow_succ, pow_succ, baseChange_mul, ih, baseChange_cls]
  exact h _

/-- Property. The extension of the coefficients along the identity is the identity. -/
theorem baseChange_id (x : Completed R) : Completed.baseChange (RingHom.id R) x = x := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_baseChange]
  generalize GradedCompletion.component (degreePart R) d x = y
  induction y using Space.induction_on with
  | h0 => rw [map_zero]
  | hof n D => rw [baseChange_of]
  | hadd y z hy hz => rw [map_add, hy, hz]
  | hsmul r y hy => rw [map_smulₛₗ, hy, RingHom.id_apply]

/-- Property. The extension of the coefficients along a composite `R → S → T` is the composite
of the extensions. -/
theorem baseChange_comp (x : Completed R) :
    Completed.baseChange (ψ.comp φ) x = Completed.baseChange ψ (Completed.baseChange φ x) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_baseChange, component_baseChange, component_baseChange]
  generalize GradedCompletion.component (degreePart R) d x = y
  induction y using Space.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hof n D => rw [baseChange_of, baseChange_of, baseChange_of]
  | hadd y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | hsmul r y hy => rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, hy, RingHom.comp_apply]

/-- Property. A formal series with rational coefficients is determined by the series with
complex coefficients that it gives: the extension of the coefficients from the rational to the
complex numbers is injective. -/
theorem baseChange_rat_complex_injective :
    Function.Injective (Completed.baseChange (algebraMap ℚ ℂ)) := by
  intro x y h
  refine GradedCompletion.ext fun d => ?_
  apply Space.baseChange_rat_complex_injective (L := Empty)
  rw [← component_baseChange, ← component_baseChange, h]

/-- The coefficient of the empty graph commutes with the extension of the coefficients. -/
theorem aug_baseChange (x : Space R Empty) :
    TruncationSanity.aug S (Space.baseChange φ Empty x) = φ (TruncationSanity.aug R x) := by
  induction x using Space.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero, map_zero]
  | hof n D =>
    rw [baseChange_of, TruncationSanity.aug_of, TruncationSanity.aug_of]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  | hadd y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  | hsmul r y hy => rw [map_smulₛₗ, map_smul, map_smul, hy, smul_eq_mul, smul_eq_mul, map_mul]

/-- Non-example. Not every formal series with complex coefficients comes from one with rational
coefficients: the series `i • 1`, the empty graph with the coefficient `i`, does not. -/
theorem I_smul_one_notMem_range :
    (Complex.I • (1 : Completed ℂ)) ∉ Set.range (Completed.baseChange (algebraMap ℚ ℂ)) := by
  rintro ⟨x, hx⟩
  have h0 := congrArg (fun z => TruncationSanity.aug ℂ
    (GradedCompletion.component (degreePart ℂ) 0 z)) hx
  simp only [component_baseChange, aug_baseChange, map_smul, GradedCompletion.component_zero_one,
    TruncationSanity.aug_one, smul_eq_mul, mul_one] at h0
  have him := congrArg Complex.im h0
  rw [Complex.I_im] at him
  have : ((algebraMap ℚ ℂ) (TruncationSanity.aug ℚ
      (GradedCompletion.component (degreePart ℚ) 0 x))).im = 0 := by
    rw [eq_ratCast]
    exact Complex.ratCast_im _
  rw [this] at him
  exact zero_ne_one him

end Jacobi.Space.BaseChangeSanity

end
