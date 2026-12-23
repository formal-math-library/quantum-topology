/-
Tests for the Chern–Simons action at level `k`.
-/
import Canon.Gauge.ChernSimonsActionAtLevel
import Canon.Gauge.ChernSimons.Sanity
import Canon.Lemmas.Gauge.Inclusion
import Canon.Lemmas.Gauge.ChernSimons.SpecialLinear

/-!
# Tests for `Gauge.chernSimonsActionAtLevel`

* The three-form: its value on three tangent vectors in terms of the gauge field and its
  exterior derivative.
* The action at level `k` is `2 π k` times the Chern–Simons functional `Gauge.chernSimons`, so
  that `exp (i CS(A))` is `exp (2 π i k · )` of that functional.
* The level: the action is additive in `k`, it is `k` times the action at level one, and it
  vanishes at level zero.
* It vanishes on the trivial gauge field, changes sign with the orientation, is invariant under
  constant gauge transformations, is real for groups of unitary matrices, and for a flat gauge
  field it is `-k / (12 π) ∫ trace (A ∧ A ∧ A)`.
* The term `A dA`: the gauge field `χ (dx₀ + x₂ dx₁) I` over `ℝ³`, whose values commute, has the
  action `k / (2 π) ∫ χ²`.
* A closed three-manifold and the semisimple Lie algebras `su(2)` and `sl(2, ℂ)`: on the flat
  torus the gauge field `c (I dx₀ + J dx₁ + K dx₂)` has the action `-2 k c³ / π`, a real number
  for real `c` and not a real number for `c = i`.
* Why the level is an integer: on the three-sphere the Maurer–Cartan gauge field `x⁻¹ dx` is
  gauge equivalent to the trivial one, its action is `2 π k` and not `0`, and `exp (i CS)` is
  `1` for both.
-/

namespace Gauge.ChernSimonsActionAtLevelSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The three-form on tangent vectors.**  On `u`, `v`, `w` the integrand has the value
`trace (A u dA (v, w) - A v dA (u, w) + A w dA (u, v)) + 2 trace (A u (A v A w - A w A v))`:
the first summand is `A dA`, and the second is `(2 / 3) A³`, a sum over the six orders of the
three vectors. -/
theorem chernSimonsActionAtLevel_form_apply (A : Connection I M G) (x : M)
    (u v w : TangentSpace I x) :
    chernSimonsActionAtLevel.form A x ![u, v, w] =
      (A x ![u] * Manifold.extDeriv I A.toFun x ![v, w] -
          A x ![v] * Manifold.extDeriv I A.toFun x ![u, w] +
          A x ![w] * Manifold.extDeriv I A.toFun x ![u, v]).trace +
        2 * (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])).trace :=
  chernSimons_form_apply A x u v w

/-- **The link with the Chern–Simons functional.**  The action at level `k` is `2 π k` times
the Chern–Simons functional `Gauge.chernSimons`, which has the factor `1 / (8 π²)`. -/
theorem chernSimonsActionAtLevel_eq_mul_chernSimons (o : Manifold.Orientation I M) (k : ℕ)
    (A : Connection I M G) :
    chernSimonsActionAtLevel o k A = 2 * Real.pi * k * chernSimons o A := by
  unfold chernSimonsActionAtLevel chernSimons
  have h : chernSimonsActionAtLevel.form A = chernSimons.form A := rfl
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [h]
  field_simp
  ring

/-- **The weight of the path integral.**  With the action at level `k`, the number
`exp (i CS(A))` is `exp (2 π i k c)` for the Chern–Simons functional `c` of `A`. -/
theorem exp_I_mul_chernSimonsActionAtLevel (o : Manifold.Orientation I M) (k : ℕ)
    (A : Connection I M G) :
    Complex.exp (Complex.I * chernSimonsActionAtLevel o k A) =
      Complex.exp (2 * Real.pi * Complex.I * k * chernSimons o A) := by
  rw [chernSimonsActionAtLevel_eq_mul_chernSimons]
  congr 1
  ring

/-- Convention: the action at level zero is zero. -/
theorem chernSimonsActionAtLevel_zero (o : Manifold.Orientation I M) (A : Connection I M G) :
    chernSimonsActionAtLevel o 0 A = 0 := by
  rw [chernSimonsActionAtLevel_eq_mul_chernSimons]
  simp

/-- **The level.**  The action at level `k` is `k` times the action at level one. -/
theorem chernSimonsActionAtLevel_eq_mul_one (o : Manifold.Orientation I M) (k : ℕ)
    (A : Connection I M G) :
    chernSimonsActionAtLevel o k A = k * chernSimonsActionAtLevel o 1 A := by
  rw [chernSimonsActionAtLevel_eq_mul_chernSimons, chernSimonsActionAtLevel_eq_mul_chernSimons]
  push_cast
  ring

/-- The action is additive in the level. -/
theorem chernSimonsActionAtLevel_add (o : Manifold.Orientation I M) (k l : ℕ)
    (A : Connection I M G) :
    chernSimonsActionAtLevel o (k + l) A =
      chernSimonsActionAtLevel o k A + chernSimonsActionAtLevel o l A := by
  rw [chernSimonsActionAtLevel_eq_mul_chernSimons, chernSimonsActionAtLevel_eq_mul_chernSimons,
    chernSimonsActionAtLevel_eq_mul_chernSimons]
  push_cast
  ring

/-- The action of the trivial gauge field is zero. -/
theorem chernSimonsActionAtLevel_trivial (o : Manifold.Orientation I M) (k : ℕ) :
    chernSimonsActionAtLevel o k (Connection.trivial I M G) = 0 := by
  rw [chernSimonsActionAtLevel_eq_mul_chernSimons, chernSimons_trivial, mul_zero]

/-- The action depends on the orientation: reversing the orientation changes its sign. -/
theorem chernSimonsActionAtLevel_neg_orientation (o : Manifold.Orientation I M) (k : ℕ)
    (A : Connection I M G) :
    chernSimonsActionAtLevel (-o) k A = -chernSimonsActionAtLevel o k A := by
  rw [chernSimonsActionAtLevel_eq_mul_chernSimons, chernSimonsActionAtLevel_eq_mul_chernSimons,
    chernSimons_neg_orientation, mul_neg]

/-- Convention: on a manifold whose dimension is not three the action is zero. -/
theorem chernSimonsActionAtLevel_of_finrank_ne (o : Manifold.Orientation I M) (k : ℕ)
    (A : Connection I M G) (h : Module.finrank ℝ E ≠ 3) :
    chernSimonsActionAtLevel o k A = 0 := by
  rw [chernSimonsActionAtLevel_eq_mul_chernSimons, chernSimons_of_finrank_ne o A h, mul_zero]

/-- **Flat gauge fields.**  The action of a flat gauge field is
`-k / (12 π) ∫_M trace (A ∧ A ∧ A)`. -/
theorem chernSimonsActionAtLevel_of_isFlat (o : Manifold.Orientation I M) (k : ℕ)
    {A : Connection I M G} (hA : A.IsFlat) :
    chernSimonsActionAtLevel o k A =
      -(k / (12 * Real.pi)) * Manifold.integral I o (fun x =>
        (LinearMap.toContinuousLinearMap
            (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
          (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
            (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
              A.toFun A.toFun) x)) := by
  rw [chernSimonsActionAtLevel_eq_mul_chernSimons, chernSimons_of_isFlat o hA]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- **Unitary groups.**  For a group of unitary matrices, such as `SU(n)`, the action is a real
number. -/
theorem im_chernSimonsActionAtLevel_of_le_unitaryGroup
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (o : Manifold.Orientation I M) (k : ℕ)
    (A : Connection I M G) : (chernSimonsActionAtLevel o k A).im = 0 := by
  rw [chernSimonsActionAtLevel_eq_mul_chernSimons,
    chernSimons_eq_ofReal_of_le_unitaryGroup hG o A]
  have h : (2 * (Real.pi : ℂ) * (k : ℂ) * ((1 / (8 * Real.pi ^ 2) *
      Manifold.integral I o (A.csForm (2 / 3)) : ℝ) : ℂ)) =
      ((2 * Real.pi * k * (1 / (8 * Real.pi ^ 2) *
        Manifold.integral I o (A.csForm (2 / 3))) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h]
  exact Complex.ofReal_im _

/-- **Constant gauge transformations.**  The action is invariant under the gauge
transformations with a constant invertible value `a`: the gauge fields `A` and `a⁻¹ A a` have
the same action. -/
theorem chernSimonsActionAtLevel_eq_of_carries_const (o : Manifold.Orientation I M) (k : ℕ)
    {a : Matrix (Fin n) (Fin n) ℂ} (ha : IsUnit a) (g : GaugeTransformation I M G)
    (hg : ∀ x, g x = a) {A A' : Connection I M G} (h : g.Carries A A') :
    chernSimonsActionAtLevel o k A' = chernSimonsActionAtLevel o k A := by
  rw [chernSimonsActionAtLevel_eq_mul_chernSimons, chernSimonsActionAtLevel_eq_mul_chernSimons,
    chernSimons_eq_of_carries_const o ha g hg h]

end General

section Euclidean

/-- **The quadratic term.**  For the gauge field `A = χ (dx₀ + x₂ dx₁) I` over `ℝ³`, where `I`
is the diagonal matrix with entries `i`, `-i`, an element of `sl(2, ℂ)`, and `χ` is smooth of
compact support, the action at level `k` is `k / (2 π) ∫ χ²`.  The values of `A` commute, so
that the term `A³` does not contribute. -/
theorem chernSimonsActionAtLevel_abelian (k : ℕ) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hA : ∀ x v : EuclideanSpace ℝ (Fin 3),
      A x ![v] = χ x • ((v 0 + x 2 * v 1) • !![Complex.I, 0; 0, -Complex.I])) :
    chernSimonsActionAtLevel (Manifold.Orientation.euclidean 3) k A =
      ((k / (2 * Real.pi) * ∫ x, χ x ^ 2 : ℝ) : ℂ) := by
  have hAe : A = Connection.abelianSL2 χ hχ :=
    Connection.ext_of_apply fun x v =>
      (hA x v).trans (Connection.abelianSL2_apply χ hχ x v).symm
  subst hAe
  unfold chernSimonsActionAtLevel
  have h : chernSimonsActionAtLevel.form (Connection.abelianSL2 χ hχ) =
      (Connection.abelianSL2 χ hχ).csFormOf (traceCLM 2) (2 / 3) :=
    rfl
  rw [h, integral_csFormOf_abelianSL2 χ hχ hc]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

end Euclidean

section Torus

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- **A closed three-manifold.**  For every group of matrices and the gauge field
`A = X₀ dx₀ + X₁ dx₁ + X₂ dx₂` with constant coefficients on the flat torus `ℝ³ / ℤ³`, with its
standard orientation, the action at level `k` is `k / (2 π) trace (X₀ (X₁ X₂ - X₂ X₁))`. -/
theorem chernSimonsActionAtLevel_flatTorus_of_apply_eq_linear (k : ℕ)
    (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (A : Connection (𝓡 3) (FlatTorus 3) G)
    (hA : ∀ (q : FlatTorus 3) (v : TangentSpace (𝓡 3) q), A q ![v] = Λ v) :
    chernSimonsActionAtLevel (FlatTorus.orientation 3) k A =
      k / (2 * Real.pi) *
        (Λ (EuclideanSpace.single 0 1) *
          (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
            Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))).trace := by
  rw [chernSimonsActionAtLevel_eq_mul_chernSimons,
    chernSimons_flatTorus_of_apply_eq_linear Λ A hA]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- **The Lie algebra `sl(2, ℂ)`.**  For the gauge field `A = c (I dx₀ + J dx₁ + K dx₂)` on the
flat torus `ℝ³ / ℤ³`, where `c` is a complex number and `I`, `J`, `K` are the matrices with rows
`(i, 0), (0, -i)`, `(0, 1), (-1, 0)` and `(0, i), (i, 0)`, the action at level `k` is
`-2 k c³ / π`. -/
theorem chernSimonsActionAtLevel_flatTorus (k : ℕ) (c : ℂ)
    (A : Connection (𝓡 3) (FlatTorus 3)
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = c •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimonsActionAtLevel (FlatTorus.orientation 3) k A = -(2 * k * c ^ 3 / Real.pi) := by
  rw [chernSimonsActionAtLevel_flatTorus_of_apply_eq_linear k (c • su2Linear) A hA]
  simp only [smul_apply]
  rw [trace_cubic_smul, trace_su2Linear_single]
  ring

/-- **The Lie algebra `su(2)`.**  For the `SU(2)` gauge field `A = t (I dx₀ + J dx₁ + K dx₂)` on
the flat torus, with `t` real, the action at level `k` is the real number `-2 k t³ / π`. -/
theorem chernSimonsActionAtLevel_flatTorus_su2 (k : ℕ) (t : ℝ)
    (A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = t •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimonsActionAtLevel (FlatTorus.orientation 3) k A =
      ((-(2 * k * t ^ 3 / Real.pi) : ℝ) : ℂ) := by
  rw [chernSimonsActionAtLevel_flatTorus_of_apply_eq_linear k ((t : ℂ) • su2Linear) A
    (fun q v => (hA q v).trans (Complex.coe_smul t _).symm)]
  simp only [smul_apply]
  rw [trace_cubic_smul, trace_su2Linear_single]
  push_cast
  ring

/-- **The action is not real in general.**  For the gauge field `i (I dx₀ + J dx₁ + K dx₂)` with
values in `sl(2, ℂ)` the action at level `k ≥ 1` is `2 i k / π`, which is not a real number: the
trace is not replaced by its real part. -/
theorem im_chernSimonsActionAtLevel_flatTorus_I (k : ℕ)
    (A : Connection (𝓡 3) (FlatTorus 3)
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = Complex.I •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    (chernSimonsActionAtLevel (FlatTorus.orientation 3) k A).im = 2 * k / Real.pi := by
  rw [chernSimonsActionAtLevel_flatTorus k Complex.I A hA]
  have hI : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  have h : -(2 * (k : ℂ) * Complex.I ^ 3 / (Real.pi : ℂ)) =
      ((2 * k / Real.pi : ℝ) : ℂ) * Complex.I := by
    rw [hI]
    push_cast
    ring
  rw [h, Complex.mul_I_im, Complex.ofReal_re]

end Torus

section ThreeSphere

open Metric
open scoped Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- **Why the level is an integer.**  On the three-sphere of unit quaternions with the standard
orientation, the Maurer–Cartan gauge field `x⁻¹ dx` with values in `su(2)` is flat and gauge
equivalent to the trivial gauge field.  Its action at level `k` is `2 π k`, that of the trivial
gauge field is `0`, and `exp (i CS)` is `1` for both. -/
theorem chernSimonsActionAtLevel_sphere (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
    (ho : IsStandardSphereOrientation o) (k : ℕ) :
    MaurerCartan.form.IsFlat ∧
      GaugeEquivalent (Connection.trivial (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)) MaurerCartan.form ∧
      chernSimonsActionAtLevel o k MaurerCartan.form = 2 * Real.pi * k ∧
      Complex.exp (Complex.I * chernSimonsActionAtLevel o k MaurerCartan.form) = 1 := by
  have h1 : chernSimonsActionAtLevel o k MaurerCartan.form = 2 * Real.pi * k := by
    rw [chernSimonsActionAtLevel_eq_mul_chernSimons,
      MaurerCartan.chernSimons_form_of_det_pos o ho, mul_one]
  refine ⟨MaurerCartan.isFlat_form, MaurerCartan.gaugeEquivalent_trivial_form, h1, ?_⟩
  rw [h1]
  have h2 : Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [h2]
  exact Complex.exp_nat_mul_two_pi_mul_I k

end ThreeSphere

end Gauge.ChernSimonsActionAtLevelSanity
