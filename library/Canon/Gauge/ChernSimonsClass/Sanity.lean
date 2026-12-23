/-
Tests for the Chern–Simons class of an `SL(2, ℂ)`-connection.
-/
import Canon.Gauge.ChernSimonsClass
import Canon.Gauge.ChernSimons.Sanity
import Canon.Lemmas.Gauge.Inclusion
import Canon.Lemmas.Gauge.ChernSimons.Classes
import Canon.Lemmas.Gauge.ChernSimons.SpecialLinear

/-!
# Tests for `Gauge.chernSimonsClass`

* The three-form: its value on three tangent vectors in terms of the connection form and its
  exterior derivative.
* The class is the class modulo the integers of the functional `Gauge.chernSimons` for
  arbitrary matrix groups, taken for the group `SL(2, ℂ)`; two connections have the same class
  exactly when their functionals differ by an integer.
* It vanishes on the trivial connection, changes sign with the orientation, is invariant under
  constant gauge transformations, and for a flat connection it is the class of
  `-1 / (24 π²) ∫ trace (A ∧ A ∧ A)`.
* The term `A ∧ dA`: the connection `χ (dx₀ + x₂ dx₁) I` over `ℝ³`, whose values commute, has
  the class of `1 / (4 π²) ∫ χ²`.
* A closed three-manifold, the flat torus: the connection `i t (I dx₀ + J dx₁ + K dx₂)` has the
  class of `i t³ / π²`, which for `t ≠ 0` is not the class of a real number; the classes of all
  purely imaginary numbers are values, and they are pairwise different.
* Gauge transformations on the three-sphere: the Maurer–Cartan connection `x⁻¹ dx` is gauge
  equivalent to the trivial connection, its functional is `1` and not `0`, and the two
  connections have the same class.
* A closed three-manifold with a flat connection whose class is not zero: on real projective
  three-space the connection whose pull-back to the sphere is `x⁻¹ dx` has the class of `1 / 2`
  for every orientation.
-/

namespace Gauge.ChernSimonsClassSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The three-form on tangent vectors.**  On `u`, `v`, `w` the integrand has the value
`trace (A u dA (v, w) - A v dA (u, w) + A w dA (u, v)) + 2 trace (A u (A v A w - A w A v))`:
the first summand is `A ∧ dA`, and the second is `(2 / 3) A ∧ A ∧ A`, a sum over the six
orders of the three vectors. -/
theorem chernSimonsClass_form_apply
    (A : Connection I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (x : M) (u v w : TangentSpace I x) :
    chernSimonsClass.form A x ![u, v, w] =
      (A x ![u] * Manifold.extDeriv I A.toFun x ![v, w] -
          A x ![v] * Manifold.extDeriv I A.toFun x ![u, w] +
          A x ![w] * Manifold.extDeriv I A.toFun x ![u, v]).trace +
        2 * (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])).trace :=
  chernSimons_form_apply A x u v w

/-- **The link with the functional for all matrix groups.**  The Chern–Simons class of an
`SL(2, ℂ)`-connection is the class modulo the integers of its Chern–Simons functional
`Gauge.chernSimons`, a complex number. -/
theorem chernSimonsClass_eq_coe_chernSimons (o : Manifold.Orientation I M)
    (A : Connection I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))) :
    chernSimonsClass o A = (chernSimons o A : AddCircle (1 : ℂ)) :=
  rfl

/-- **Modulo the integers, and no more.**  Two connections, on any two oriented manifolds, have
the same Chern–Simons class exactly when their Chern–Simons functionals differ by an
integer. -/
theorem chernSimonsClass_eq_iff (o : Manifold.Orientation I M)
    (A B : Connection I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))) :
    chernSimonsClass o A = chernSimonsClass o B ↔
      ∃ k : ℤ, chernSimons o B = chernSimons o A + k := by
  rw [chernSimonsClass_eq_coe_chernSimons, chernSimonsClass_eq_coe_chernSimons,
    QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_eq_mul, mul_one]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    rw [h]
    ring

/-- The class of the trivial connection is zero. -/
theorem chernSimonsClass_trivial (o : Manifold.Orientation I M) :
    chernSimonsClass o (Connection.trivial I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))) = 0 := by
  rw [chernSimonsClass_eq_coe_chernSimons, chernSimons_trivial]
  rfl

/-- The class depends on the orientation: reversing the orientation changes its sign. -/
theorem chernSimonsClass_neg_orientation (o : Manifold.Orientation I M)
    (A : Connection I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))) :
    chernSimonsClass (-o) A = -chernSimonsClass o A := by
  rw [chernSimonsClass_eq_coe_chernSimons, chernSimonsClass_eq_coe_chernSimons,
    chernSimons_neg_orientation]
  rfl

/-- Convention: on a manifold whose dimension is not three the class is zero. -/
theorem chernSimonsClass_of_finrank_ne (o : Manifold.Orientation I M)
    (A : Connection I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (h : Module.finrank ℝ E ≠ 3) : chernSimonsClass o A = 0 := by
  rw [chernSimonsClass_eq_coe_chernSimons, chernSimons_of_finrank_ne o A h]
  rfl

/-- **Flat connections.**  The Chern–Simons class of a flat connection is the class of
`-1 / (24 π²) ∫_M trace (A ∧ A ∧ A)`. -/
theorem chernSimonsClass_of_isFlat (o : Manifold.Orientation I M)
    {A : Connection I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))}
    (hA : A.IsFlat) :
    chernSimonsClass o A =
      ((-(1 / (24 * Real.pi ^ 2)) * Manifold.integral I o (fun x =>
        (LinearMap.toContinuousLinearMap
            (Matrix.traceLinearMap (Fin 2) ℝ ℂ)).compContinuousAlternatingMap
          (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) A.toFun
            (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
              A.toFun A.toFun) x)) : ℂ) : AddCircle (1 : ℂ)) := by
  rw [chernSimonsClass_eq_coe_chernSimons, chernSimons_of_isFlat o hA]

/-- The class of a flat connection whose values commute is zero. -/
theorem chernSimonsClass_of_isFlat_of_commute (o : Manifold.Orientation I M)
    {A : Connection I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))}
    (hA : A.IsFlat)
    (hcomm : ∀ (x : M) (u v : TangentSpace I x), A x ![u] * A x ![v] = A x ![v] * A x ![u]) :
    chernSimonsClass o A = 0 := by
  rw [chernSimonsClass_eq_coe_chernSimons, chernSimons_of_isFlat_of_commute o hA hcomm]
  rfl

/-- **Constant gauge transformations.**  The class is invariant under the gauge transformations
with a constant value `a` in `SL(2, ℂ)`: the connections `A` and `a⁻¹ A a` have the same
class. -/
theorem chernSimonsClass_eq_of_carries_const (o : Manifold.Orientation I M)
    {a : Matrix (Fin 2) (Fin 2) ℂ} (ha : IsUnit a)
    (g : GaugeTransformation I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hg : ∀ x, g x = a)
    {A A' : Connection I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))}
    (h : g.Carries A A') : chernSimonsClass o A' = chernSimonsClass o A := by
  rw [chernSimonsClass_eq_coe_chernSimons, chernSimonsClass_eq_coe_chernSimons,
    chernSimons_eq_of_carries_const o ha g hg h]

end General

section Euclidean

/-- **The quadratic term.**  For the connection `A = χ (dx₀ + x₂ dx₁) I` over `ℝ³`, where `I` is
the diagonal matrix with entries `i`, `-i` and `χ` is smooth of compact support, the
Chern–Simons class is the class of `1 / (4 π²) ∫ χ²`.  The values of `A` commute, so that the
term `A ∧ A ∧ A` does not contribute. -/
theorem chernSimonsClass_abelian (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ)
    (A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hA : ∀ x v : EuclideanSpace ℝ (Fin 3),
      A x ![v] = χ x • ((v 0 + x 2 * v 1) • !![Complex.I, 0; 0, -Complex.I])) :
    chernSimonsClass (Manifold.Orientation.euclidean 3) A =
      (((1 / (4 * Real.pi ^ 2) * ∫ x, χ x ^ 2 : ℝ) : ℂ) : AddCircle (1 : ℂ)) := by
  have hAe : A = Connection.abelianSL2 χ hχ :=
    Connection.ext_of_apply fun x v =>
      (hA x v).trans (Connection.abelianSL2_apply χ hχ x v).symm
  subst hAe
  rw [chernSimonsClass_eq_coe_chernSimons]
  unfold chernSimons
  have h : chernSimons.form (Connection.abelianSL2 χ hχ) =
      (Connection.abelianSL2 χ hχ).csFormOf (traceCLM 2) (2 / 3) :=
    rfl
  rw [h, integral_csFormOf_abelianSL2 χ hχ hc]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

end Euclidean

section Torus

/-- **A closed three-manifold.**  For the `SL(2, ℂ)`-connection
`A = i t (I dx₀ + J dx₁ + K dx₂)` on the flat torus `ℝ³ / ℤ³`, where `t` is real and `I`, `J`,
`K` are the matrices with rows `(i, 0), (0, -i)`, `(0, 1), (-1, 0)` and `(0, i), (i, 0)`, the
Chern–Simons class is the class of `i t³ / π²`. -/
theorem chernSimonsClass_flatTorus (t : ℝ)
    (A : Connection (𝓡 3) (FlatTorus 3)
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = (t * Complex.I) •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimonsClass (FlatTorus.orientation 3) A =
      ((Complex.I * t ^ 3 / Real.pi ^ 2 : ℂ) : AddCircle (1 : ℂ)) := by
  rw [chernSimonsClass_eq_coe_chernSimons, chernSimons_flatTorus_specialLinear t A hA]

/-- The classes of two purely imaginary numbers are equal only if the numbers are equal: the
imaginary part of a complex number is determined by its class modulo the integers. -/
theorem coe_mul_I_injective :
    Function.Injective fun c : ℝ => ((c * Complex.I : ℂ) : AddCircle (1 : ℂ)) := by
  intro c c' h
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, mul_one] at hk
  have h1 := congrArg Complex.im hk
  simp at h1
  linarith

/-- **The class is not real.**  For `t ≠ 0` the class of the connection
`i t (I dx₀ + J dx₁ + K dx₂)` on the flat torus is not the class of a real number; in particular
it is not zero, and the trace is not replaced by its real part. -/
theorem chernSimonsClass_flatTorus_ne_coe_ofReal {t : ℝ} (ht : t ≠ 0)
    (A : Connection (𝓡 3) (FlatTorus 3)
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = (t * Complex.I) •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)])
    (r : ℝ) :
    chernSimonsClass (FlatTorus.orientation 3) A ≠ ((r : ℂ) : AddCircle (1 : ℂ)) := by
  rw [chernSimonsClass_flatTorus t A hA]
  intro h
  obtain ⟨y, hy, -⟩ := (coe_eq_coe_ofReal_iff _ r).1 h
  have h1 := congrArg Complex.im hy
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : (Complex.I * (t : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2).im = t ^ 3 / Real.pi ^ 2 := by
    have h3 : Complex.I * (t : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2 =
        ((t ^ 3 / Real.pi ^ 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h3, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  rw [h2, Complex.ofReal_im] at h1
  have h4 : t ^ 3 = 0 := by
    have h5 := (div_eq_zero_iff.1 h1).resolve_right (pow_ne_zero 2 hpi)
    exact h5
  exact ht (pow_eq_zero_iff (by norm_num) |>.1 h4)

/-- On the `SL(2, ℂ)`-connections over the three-torus the class of every purely imaginary
number `i c` is a value of the Chern–Simons class. -/
theorem exists_connection_flatTorus_chernSimonsClass_eq (c : ℝ) :
    ∃ A : Connection (𝓡 3) (FlatTorus 3)
        (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)),
      chernSimonsClass (FlatTorus.orientation 3) A =
        ((c * Complex.I : ℂ) : AddCircle (1 : ℂ)) := by
  obtain ⟨A, hA⟩ := exists_connection_flatTorus_chernSimons_eq_mul_I c
  exact ⟨A, by rw [chernSimonsClass_eq_coe_chernSimons, hA]⟩

end Torus

section ThreeSphere

open Metric
open scoped Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- **A gauge transformation which changes the functional and keeps the class.**  On the
three-sphere of unit quaternions with the standard orientation, the Maurer–Cartan connection
`x⁻¹ dx`, an `SU(2)`-connection read as an `SL(2, ℂ)`-connection, is flat and gauge equivalent
to the trivial connection.  Its Chern–Simons functional is `1`, that of the trivial connection
is `0`, and both have the Chern–Simons class zero. -/
theorem chernSimonsClass_sphere (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
    (ho : IsStandardSphereOrientation o) :
    (MaurerCartan.form.ofLE specialUnitaryGroup_le_mker_det).IsFlat ∧
      GaugeEquivalent (Connection.trivial (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)
          (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
        (MaurerCartan.form.ofLE specialUnitaryGroup_le_mker_det) ∧
      chernSimons o (MaurerCartan.form.ofLE specialUnitaryGroup_le_mker_det) = 1 ∧
      chernSimonsClass o (MaurerCartan.form.ofLE specialUnitaryGroup_le_mker_det) = 0 := by
  have h1 : chernSimons o (MaurerCartan.form.ofLE specialUnitaryGroup_le_mker_det) = 1 :=
    MaurerCartan.chernSimons_form_of_det_pos o ho
  refine ⟨MaurerCartan.isFlat_form,
    MaurerCartan.gaugeEquivalent_trivial_form.ofLE specialUnitaryGroup_le_mker_det, h1, ?_⟩
  rw [chernSimonsClass_eq_coe_chernSimons, h1, AddCircle.coe_period]

end ThreeSphere

section ProjectiveSpace

open Metric
open scoped Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- **A flat connection on a closed three-manifold whose class is not zero.**  On real
projective three-space `S³ / {±1}` the connection whose pull-back to the three-sphere is
`x⁻¹ dx`, an `SU(2)`-connection read as an `SL(2, ℂ)`-connection, is flat, and for every
orientation its Chern–Simons class is the class of `1 / 2`, which is not zero. -/
theorem chernSimonsClass_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) :
    ((MaurerCartan.quotientForm Quaternion.signSubgroup).ofLE
        specialUnitaryGroup_le_mker_det).IsFlat ∧
      chernSimonsClass o ((MaurerCartan.quotientForm Quaternion.signSubgroup).ofLE
        specialUnitaryGroup_le_mker_det) = ((1 / 2 : ℂ) : AddCircle (1 : ℂ)) ∧
      ((1 / 2 : ℂ) : AddCircle (1 : ℂ)) ≠ 0 :=
  ⟨MaurerCartan.isFlat_quotientForm _,
    MaurerCartan.coe_chernSimons_quotientForm_signSubgroup o, MaurerCartan.coe_half_ne_zero⟩

end ProjectiveSpace

end Gauge.ChernSimonsClassSanity
