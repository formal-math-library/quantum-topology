import Canon.Algebra.Lie.BakerCampbellHausdorff
import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The exponential and the logarithm of the completed free associative algebra

The completed free associative algebra `FreeAlgebra.powerSeriesCompletion R X` is the graded
completion of the free algebra for the degree of words. Under this identification the value
`FreeAlgebra.completion.subst c y` of a power series `c` with rational coefficients at a series
`y` without constant term is the value `GradedCompletion.evalSeries`, and
`FreeAlgebra.completion.exp` and `FreeAlgebra.completion.log` are the exponential and the
logarithm of the graded completion. This file carries the properties of the latter over:
substitution respects sums, products and composition, the exponential maps the augmentation
ideal into `1 +` the augmentation ideal and the logarithm maps back, the two are inverse to
each other, and their values on a letter and the first terms of `log (exp y * exp z)` are
computed.
-/

open PowerSeries

namespace FreeAlgebra.completion

variable {R : Type*} [CommRing R] {X : Type*}

/-- A series of the augmentation ideal has no constant term. -/
theorem constantCoeff_coe (y : augmentationIdeal R X) :
    constantCoeff (((y : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) = 0 :=
  mem_augmentationIdeal.1 y.2

/-- A series of the augmentation ideal, as an element of the graded completion, has no term of
degree `0`. -/
theorem component_zero_coe (y : augmentationIdeal R X) :
    GradedCompletion.component (gradedPart R X) 0 (y : powerSeriesCompletion R X) = 0 :=
  (coeff_zero_eq_constantCoeff_apply _).trans (constantCoeff_coe y)

/-- A series `u` with `u - 1` in the augmentation ideal, as an element of the graded
completion, has the term `1` of degree `0`. -/
theorem component_zero_of_sub_one_mem {u : powerSeriesCompletion R X}
    (hu : u - 1 ∈ augmentationIdeal R X) :
    GradedCompletion.component (gradedPart R X) 0 u = 1 := by
  have h := mem_augmentationIdeal.1 hu
  rw [Subalgebra.coe_sub, Subalgebra.coe_one, map_sub, map_one, sub_eq_zero] at h
  exact (coeff_zero_eq_constantCoeff_apply _).trans h

variable [Algebra ℚ R]

/-- The coefficients of the value of a power series at a series of the augmentation ideal. -/
theorem coeff_subst (c : PowerSeries ℚ) (y : augmentationIdeal R X) (k : ℕ) :
    coeff k ((subst c y : powerSeriesCompletion R X) : PowerSeries (FreeAlgebra R X)) =
      ∑ n ∈ Finset.range (k + 1), algebraMap ℚ R (coeff n c) •
        coeff k ((((y : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) ^ n) := by
  simp only [subst, coeff_mk]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Subalgebra.coe_smul, SubmonoidClass.coe_pow]
  rfl

/-- The value of a power series at a series of the augmentation ideal is its value in the
graded completion. -/
theorem coe_subst (c : PowerSeries ℚ) (y : augmentationIdeal R X) :
    ((subst c y : powerSeriesCompletion R X) : PowerSeries (FreeAlgebra R X)) =
      GradedCompletion.evalSeries R
        (((y : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) c := by
  ext k
  rw [coeff_subst, GradedCompletion.coeff_evalSeries]

/-- The exponential of the completed free algebra is the exponential of the graded
completion. -/
theorem exp_eq_gradedCompletion_exp (y : augmentationIdeal R X) :
    exp y = GradedCompletion.exp (𝒜 := gradedPart R X) (y : powerSeriesCompletion R X) :=
  Subtype.ext ((coe_subst _ y).trans (GradedCompletion.coe_exp _).symm)

/-- The series `∑ (-1) ^ (n - 1) t ^ n / n`, over `n ≥ 1`, is the formal series
`PowerSeries.log ℚ` of `log (1 + t)`. -/
theorem mk_log_coeff_eq_log :
    (PowerSeries.mk fun n : ℕ => if n = 0 then (0 : ℚ) else (-1) ^ (n - 1) / n) =
      PowerSeries.log ℚ := by
  ext n
  rw [coeff_mk, PowerSeries.coeff_log]
  rcases n with _ | n
  · rfl
  · rw [if_neg (Nat.succ_ne_zero n), if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, pow_succ,
      pow_succ, mul_neg_one, mul_neg_one, neg_neg, Algebra.algebraMap_self, RingHom.id_apply]

/-- The logarithm of the completed free algebra is the logarithm of the graded completion. -/
theorem log_eq_gradedCompletion_log
    (u : {u : powerSeriesCompletion R X // u - 1 ∈ augmentationIdeal R X}) :
    log u = GradedCompletion.log (𝒜 := gradedPart R X) (u : powerSeriesCompletion R X) := by
  have h : log u = subst (PowerSeries.log ℚ) ⟨u.1 - 1, u.2⟩ :=
    congrArg (fun c => subst c (⟨u.1 - 1, u.2⟩ : augmentationIdeal R X)) mk_log_coeff_eq_log
  exact h.trans (Subtype.ext ((coe_subst _ _).trans (GradedCompletion.coe_log _).symm))

/-! ### Substitution -/

/-- The value of the constant series `1` is `1`. -/
theorem subst_one (y : augmentationIdeal R X) : subst 1 y = 1 :=
  Subtype.ext ((coe_subst 1 y).trans (GradedCompletion.evalSeries_one _))

/-- The value of the variable at `y` is `y`. -/
theorem subst_X (y : augmentationIdeal R X) :
    subst PowerSeries.X y = (y : powerSeriesCompletion R X) :=
  Subtype.ext ((coe_subst _ y).trans (GradedCompletion.evalSeries_X (constantCoeff_coe y)))

/-- Substitution respects sums. -/
theorem subst_add (c c' : PowerSeries ℚ) (y : augmentationIdeal R X) :
    subst (c + c') y = subst c y + subst c' y :=
  Subtype.ext <| by
    rw [Subalgebra.coe_add, coe_subst, coe_subst, coe_subst, GradedCompletion.evalSeries_add]

/-- Substitution respects products. -/
theorem subst_mul (c c' : PowerSeries ℚ) (y : augmentationIdeal R X) :
    subst (c * c') y = subst c y * subst c' y :=
  Subtype.ext <| by
    rw [Subalgebra.coe_mul, coe_subst, coe_subst, coe_subst,
      GradedCompletion.evalSeries_mul (constantCoeff_coe y)]

/-- The value at a series of the augmentation ideal of a power series without constant term
lies in the augmentation ideal. -/
theorem subst_mem {c : PowerSeries ℚ} (hc : constantCoeff c = 0) (y : augmentationIdeal R X) :
    subst c y ∈ augmentationIdeal R X := by
  rw [mem_augmentationIdeal, coe_subst]
  exact GradedCompletion.constantCoeff_evalSeries _ hc

/-- Substitution respects composition: the value of `c(c'(t))` at `y` is the value of `c` at
`c'(y)`, for `c'` without constant term. -/
theorem subst_subst (c : PowerSeries ℚ) {c' : PowerSeries ℚ} (hc' : constantCoeff c' = 0)
    (y : augmentationIdeal R X) :
    subst (c.subst c') y = subst c ⟨subst c' y, subst_mem hc' y⟩ :=
  Subtype.ext <| by
    rw [coe_subst, coe_subst, coe_subst,
      GradedCompletion.evalSeries_subst (constantCoeff_coe y) c hc']

/-! ### The exponential and the logarithm -/

/-- The exponential of a series of the augmentation ideal lies in `1 +` the augmentation
ideal. -/
theorem exp_sub_one_mem (y : augmentationIdeal R X) : exp y - 1 ∈ augmentationIdeal R X := by
  rw [mem_augmentationIdeal, Subalgebra.coe_sub, Subalgebra.coe_one, map_sub, map_one,
    sub_eq_zero, exp_eq_gradedCompletion_exp]
  exact (coeff_zero_eq_constantCoeff_apply _).symm.trans (GradedCompletion.component_zero_exp _)

/-- The logarithm of a series of `1 +` the augmentation ideal lies in the augmentation
ideal. -/
theorem log_mem (u : {u : powerSeriesCompletion R X // u - 1 ∈ augmentationIdeal R X}) :
    log u ∈ augmentationIdeal R X := by
  rw [mem_augmentationIdeal, log_eq_gradedCompletion_log]
  exact (coeff_zero_eq_constantCoeff_apply _).symm.trans (GradedCompletion.component_zero_log _)

/-- The formal identity `log (exp y) = y`. -/
theorem log_exp (y : augmentationIdeal R X) :
    log ⟨exp y, exp_sub_one_mem y⟩ = (y : powerSeriesCompletion R X) := by
  rw [log_eq_gradedCompletion_log]
  simp only
  rw [exp_eq_gradedCompletion_exp]
  exact GradedCompletion.log_exp (component_zero_coe y)

/-- The formal identity `exp (log u) = u`. -/
theorem exp_log (u : {u : powerSeriesCompletion R X // u - 1 ∈ augmentationIdeal R X}) :
    exp ⟨log u, log_mem u⟩ = (u : powerSeriesCompletion R X) := by
  rw [exp_eq_gradedCompletion_exp]
  simp only
  rw [log_eq_gradedCompletion_log]
  exact GradedCompletion.exp_log (component_zero_of_sub_one_mem u.2)

/-- The exponential of `0` is `1`. -/
theorem exp_zero : exp (0 : augmentationIdeal R X) = 1 := by
  rw [exp_eq_gradedCompletion_exp]
  exact GradedCompletion.exp_zero

/-- The logarithm of `1` is `0`. -/
theorem log_one (h : (1 : powerSeriesCompletion R X) - 1 ∈ augmentationIdeal R X) :
    log ⟨1, h⟩ = 0 := by
  rw [log_eq_gradedCompletion_log]
  exact GradedCompletion.log_one

/-- The exponential of a sum of two commuting series is the product of their exponentials. -/
theorem exp_add (y z : augmentationIdeal R X)
    (h : Commute (y : powerSeriesCompletion R X) (z : powerSeriesCompletion R X)) :
    exp (y + z) = exp y * exp z := by
  rw [exp_eq_gradedCompletion_exp, exp_eq_gradedCompletion_exp, exp_eq_gradedCompletion_exp]
  exact GradedCompletion.exp_add (component_zero_coe y) (component_zero_coe z) h

/-! ### Terms of low degree -/

/-- The term of degree one of `exp y` is that of `y`. -/
theorem coeff_one_exp (y : augmentationIdeal R X) :
    coeff 1 ((exp y : powerSeriesCompletion R X) : PowerSeries (FreeAlgebra R X)) =
      coeff 1 (((y : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) := by
  rw [exp_eq_gradedCompletion_exp]
  exact GradedCompletion.component_one_exp _

/-- The term of degree two of `exp y` is that of `y + y ^ 2 / 2`. -/
theorem coeff_two_exp (y : augmentationIdeal R X) :
    coeff 2 ((exp y : powerSeriesCompletion R X) : PowerSeries (FreeAlgebra R X)) =
      coeff 2 (((y : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) +
        algebraMap ℚ R 2⁻¹ •
          (coeff 1 (((y : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) *
            coeff 1 (((y : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X))) := by
  rw [exp_eq_gradedCompletion_exp]
  exact GradedCompletion.component_two_exp (component_zero_coe y)

/-- The term of degree one of `log u` is that of `u`. -/
theorem coeff_one_log (u : {u : powerSeriesCompletion R X // u - 1 ∈ augmentationIdeal R X}) :
    coeff 1 ((log u : powerSeriesCompletion R X) : PowerSeries (FreeAlgebra R X)) =
      coeff 1 (((u : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) := by
  rw [log_eq_gradedCompletion_log]
  exact GradedCompletion.component_one_log _

/-- The term of degree two of `log u` is that of `(u - 1) - (u - 1) ^ 2 / 2`. -/
theorem coeff_two_log (u : {u : powerSeriesCompletion R X // u - 1 ∈ augmentationIdeal R X}) :
    coeff 2 ((log u : powerSeriesCompletion R X) : PowerSeries (FreeAlgebra R X)) =
      coeff 2 (((u : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) -
        algebraMap ℚ R 2⁻¹ •
          (coeff 1 (((u : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) *
            coeff 1 (((u : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X))) := by
  rw [log_eq_gradedCompletion_log]
  exact GradedCompletion.component_two_log (component_zero_of_sub_one_mem u.2)

/-- A product of two exponentials lies in `1 +` the augmentation ideal. -/
theorem exp_mul_exp_sub_one_mem (y z : augmentationIdeal R X) :
    exp y * exp z - 1 ∈ augmentationIdeal R X := by
  have hy := mem_augmentationIdeal.1 (exp_sub_one_mem y)
  have hz := mem_augmentationIdeal.1 (exp_sub_one_mem z)
  rw [Subalgebra.coe_sub, Subalgebra.coe_one, map_sub, map_one, sub_eq_zero] at hy hz
  rw [mem_augmentationIdeal, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one,
    map_sub, map_mul, hy, hz, map_one, mul_one, sub_self]

/-- The beginning of the Campbell–Hausdorff series: the term of degree two of
`log (exp y * exp z)` is that of `y + z + (y z - z y) / 2`. -/
theorem coeff_two_log_exp_mul_exp (y z : augmentationIdeal R X) :
    coeff 2 ((log ⟨exp y * exp z, exp_mul_exp_sub_one_mem y z⟩ : powerSeriesCompletion R X) :
        PowerSeries (FreeAlgebra R X)) =
      coeff 2 (((y : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) +
        coeff 2 (((z : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) +
          algebraMap ℚ R 2⁻¹ •
            (coeff 1 (((y : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) *
                coeff 1 (((z : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) -
              coeff 1 (((z : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X)) *
                coeff 1 (((y : powerSeriesCompletion R X)) : PowerSeries (FreeAlgebra R X))) := by
  rw [log_eq_gradedCompletion_log]
  simp only
  rw [exp_eq_gradedCompletion_exp, exp_eq_gradedCompletion_exp]
  exact GradedCompletion.component_two_log_exp_mul_exp (component_zero_coe y)
    (component_zero_coe z)

/-! ### Values on a letter -/

omit [Algebra ℚ R] in
/-- The class of a letter lies in the augmentation ideal. -/
theorem toCompletion_ι_mem (x : X) : toCompletion R X (ι R x) ∈ augmentationIdeal R X := by
  rw [mem_augmentationIdeal, toCompletion_ι, ← coeff_zero_eq_constantCoeff_apply,
    coeff_monomial, if_neg (by norm_num)]

/-- The exponential of a letter `x` is the series `∑ x ^ d / d!`. -/
theorem coeff_exp_toCompletion_ι (x : X) (d : ℕ) :
    coeff d ((exp ⟨toCompletion R X (ι R x), toCompletion_ι_mem x⟩ : powerSeriesCompletion R X) :
        PowerSeries (FreeAlgebra R X)) =
      algebraMap ℚ R ((d.factorial : ℚ)⁻¹) • ι R x ^ d := by
  have hx : ι R x ∈ gradedPart R X 1 := by
    rw [gradedPart, pow_one]
    exact Submodule.subset_span ⟨x, rfl⟩
  have h : toCompletion R X (ι R x) =
      GradedCompletion.ofHomogeneous (gradedPart R X) 1 ⟨ι R x, hx⟩ :=
    Subtype.ext (toCompletion_ι R X x)
  rw [exp_eq_gradedCompletion_exp]
  simp only
  rw [h]
  exact GradedCompletion.component_exp_ofHomogeneous_one _ d

/-- The logarithm of `1 + x`, for a letter `x`, is the series `∑ (-1) ^ (n - 1) x ^ n / n`:
its term of degree `d + 1` is `(-1) ^ d x ^ (d + 1) / (d + 1)`. -/
theorem coeff_succ_log_one_add_toCompletion_ι (x : X) (d : ℕ)
    (h : 1 + toCompletion R X (ι R x) - 1 ∈ augmentationIdeal R X) :
    coeff (d + 1) ((log ⟨1 + toCompletion R X (ι R x), h⟩ : powerSeriesCompletion R X) :
        PowerSeries (FreeAlgebra R X)) =
      algebraMap ℚ R ((-1) ^ d / (d + 1)) • ι R x ^ (d + 1) := by
  have key : ∀ k : ℕ, coeff (d + 1)
      ((((1 + toCompletion R X (ι R x) : powerSeriesCompletion R X) :
        PowerSeries (FreeAlgebra R X)) - 1) ^ (k + 1)) =
      if d = k then ι R x ^ (k + 1) else 0 := by
    intro k
    rw [Subalgebra.coe_add, Subalgebra.coe_one, toCompletion_ι, add_sub_cancel_left,
      GradedCompletion.monomial_one_pow, coeff_monomial]
    simp
  rw [log_eq_gradedCompletion_log]
  refine (GradedCompletion.coeff_log _ (d + 1)).trans ?_
  rw [Finset.sum_eq_single d]
  · exact congrArg (algebraMap ℚ R ((-1) ^ d / (d + 1)) • ·) ((key d).trans (if_pos rfl))
  · intro k _ hk
    exact (congrArg (algebraMap ℚ R ((-1) ^ k / (k + 1)) • ·)
      ((key k).trans (if_neg (Ne.symm hk)))).trans (smul_zero _)
  · intro hd
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

end FreeAlgebra.completion
