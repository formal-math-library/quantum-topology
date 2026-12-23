/-
Tests for Givental's action.
-/
import Canon.AlgebraicGeometry.Moduli.GiventalAction
import Canon.AlgebraicGeometry.Moduli.IntersectionData.Sanity
import Canon.Lemmas.FurtherTheory.GiventalAction.ActionGluing
import Canon.Lemmas.FurtherTheory.GiventalAction.Intertwining
import Canon.Lemmas.FurtherTheory.GiventalAction.NodeValue
import Canon.Lemmas.FurtherTheory.GiventalAction.SmallGraphs
import Canon.Lemmas.FurtherNotions.GiventalAction.Potential
import Canon.Lemmas.FurtherNotions.GiventalAction.Projectors
import Canon.Lemmas.FurtherNotions.GiventalAction.RationalLimit
import Canon.Lemmas.AlgebraicGeometry.Moduli.ActionLaw
import Canon.Lemmas.AlgebraicGeometry.Moduli.CutOffs
import Canon.Lemmas.AlgebraicGeometry.Moduli.DeligneMumfordLaws
import Canon.Lemmas.AlgebraicGeometry.Moduli.GraphTermBasis
import Canon.Lemmas.AlgebraicGeometry.Moduli.RMatrixLaws
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.ActionFamily
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Target
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.NoncommRing

/-!
# Tests for Givental's action

* the identity and `1 + zN`, with `N` a self-adjoint square-zero operator of the hyperbolic
  plane, are `R`-matrices (`idMatrix`, `nilMatrix`), as is `exp z` on a line (`expMatrix`,
  `exists_coeff_one_series_eq_one`), and `1 + z` and `-1` are not
  (`not_exists_rMatrix_one_add_X`, `not_exists_rMatrix_neg_one`);
* a series with constant term `1` is an `R`-matrix exactly when `R(z) R^*(-z) = 1`, exactly when
  it preserves the residue form of `V((z))`, and exactly when the numerator of the edge series
  vanishes at `z' = -z''`; products and inverses of `R`-matrices are `R`-matrices
  (`exists_series_eq_iff`, `exists_series_eq_iff_residue`, `exists_series_eq_iff_defect`,
  `exists_series_mul_and_inv`);
* `R⁻¹` inverts `R`, is `1 - zN` for the example and `(RR')⁻¹ = R'⁻¹R⁻¹`
  (`sum_invCoeff_mul_coeff`, `invCoeff_nilMatrix`, `invCoeff_of_series_mul`);
* the inverse bivector inverts `η` (`lid_map_copairing`, `copairing_eq_sum`);
* the edge series is the only quotient of `η⁻¹ - (R⁻¹ ⊗ R⁻¹)η⁻¹` by `z' + z''`, the division is
  exact, the quotient is symmetric, has the sign of `-W` and is `e₁ ⊗ e₁` for the example, and
  `E_{RR'} = E_{R'} + (R'⁻¹ ⊗ R'⁻¹)E_R` (`edgeCoeff_quotient`, `edgeCoeff_zero_left`,
  `lid_map_edgeCoeff_zero_right`, `edgeCoeff_nilMatrix_zero_zero`, `edgeCoeff_of_series_mul`);
* `1 - T/z = R⁻¹(z)1 = R^*(-z)1`; `T` starts in degree two, is `e₁ z²` for the example and
  `z - z exp(-z)` for `exp z`, there it gives the flat identity on `M(0, 4)` with the legs and
  the edges, and `T_{RR'} = T_{R'} + R'⁻¹T_R`; with the argument `-z` the equation
  `R(z)(1 - T/z) = 1` fails (`sum_coeff_translationCoeff`, `translationCoeff_eq_leftAdjoint`,
  `translationCoeff_nilMatrix`, `translationCoeff_expMatrix`, `flatIdentity_zero_four`,
  `translationCoeff_of_series_mul`, `translationCoeff_expMatrix_three`,
  `not_sum_coeff_invCoeff_neg`);
* the translated families are multilinear and natural in the points, as those of a theory are, and
  the series of translations have no constant term (`omega_mem_naturalFamilies`,
  `not_isTranslation_constant`, `not_isTranslation_asymmetric`, `exists_isTranslation_iff`);
* a translation inserts `T(ψ)` at the forgotten points and divides by `m!`: by `z²` it adds `κ₁`, by
  zero it changes nothing, by `-a` it is the source's translate, it does not move top classes, and a
  convergent sum has its usual value (`translationTerm_psi`, `exists_isTranslation_integral_eq_one`,
  `exists_isTranslation_half`, `isTranslation_zero_iff`, `isTranslation_neg_iff`,
  `eq_of_isTranslation_of_top`, `isTranslation_firstOrder`, `integral_of_isTranslation`);
* a linear term gives a binomial series: the translate of the trivial theory of a line by `cz` has
  the factor `(1 - c)^(2 - 2g - n)`, and that of a semisimple theory of degree zero by `-ζz` has its
  projectors multiplied by `1 + ζ` (`isTranslation_line_iff`, `isTranslation_trivial_iff`,
  `exists_isTranslation_projectors`);
* the translate of a semisimple theory of degree zero by `-ζ` is the source's exponential of the
  classes `κ`, and there is none where `1 + ζ₁` is not invertible (`isTranslation_degreeZero_iff`);
* a family has at most one translate, and exactly one by a series that starts in degree two: there
  the sum ends at the dimension, and the classes on `M(0, 3)` are kept (`isTranslation_unique`,
  `isTranslation_iff_eq`, `existsUnique_translate`, `isTranslation_iff_sum_le`,
  `isTranslation_zero_three`);
* translations add and commute with `exp Δ`, the potential is shifted by `-a`, and forgetting a
  point of the translate fixed by `R` gives that point `R⁻¹(ψ)1` (`isTranslation_neg_add_iff`,
  `isTranslation_iff_isGraphSum`, `coeff_potential_of_isTranslation`, `potential_of_isTranslation`,
  `integral_translate_psi`, `pullback_forget_translate`);
* on the Deligne–Mumford spaces a multilinear family has one image under every `R`-matrix, itself
  under the identity; the image adds half the loop in type `(1, 1)` and each of the three divisors
  once in type `(0, 4)`, with the values `1/2 - ∫ψ` and `3 - 4` for `exp z` and the trivial theory
  (`existsUnique_isRMatrixAction`, `isRMatrixAction_idMatrix_iff`,
  `exists_not_isRMatrixAction_delta`, `isRMatrixAction_one_one`, `isRMatrixAction_zero_four`,
  `exists_isRMatrixAction_integral_one_one`, `integral_isRMatrixAction_expMatrix`);
* there `(RR')Θ = R(R'Θ)`, the translate of `RΘ` by `T` is the image of that of `Θ` by `R⁻¹T`, so
  that the `R`-matrices with their translations compose, and the image of a theory obeys the
  gluing laws (`isRMatrixAction_mul_deligneMumford`, `isTranslation_iff_isRMatrixAction`,
  `isRMatrixAction_translationCoeff_mul`, `isRMatrixAction_gluing`,
  `exists_isRMatrixAction_gluing`);
* the legs carry `R⁻¹(ψ)`: so they do on the smooth curves, and on `M(0, 4)` the class of the
  sphere with four legs is `∏ (1 - ψ_i)` for `exp z` (`pullback_smooth_of_isRMatrixAction`,
  `graphTerm_sphereGraph`, `exists_graphTerm_sphereGraph`);
* the basis and the bounds on the exponents are harmless, and where the intersection pairings are
  nondegenerate the action has at most one value (`isRMatrixAction_iff_of_multilinear`,
  `graphTerm_bound_harmless`, `isRMatrixAction_unique`).
-/

noncomputable section

namespace GiventalAction.Sanity

open Finset TensorProduct AlgebraicTopology

open ModuliIntersectionData

universe u

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V}

/-- The identity is an `R`-matrix. -/
def idMatrix (η : LinearMap.BilinForm ℂ V) : RMatrix η where
  series := 1
  constantCoeff_series := map_one _
  symplectic k u w := by
    rcases k with _ | k
    · simp
    · rw [if_neg (Nat.succ_ne_zero k)]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' : p.1 + p.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rcases Nat.eq_zero_or_pos p.1 with h | h
      · have : p.2 ≠ 0 := by omega
        simp [PowerSeries.coeff_one, this]
      · simp [PowerSeries.coeff_one, h.ne']

/-- The hyperbolic pairing of the plane. -/
def hyperbolic : LinearMap.BilinForm ℂ (Fin 2 → ℂ) :=
  Matrix.toBilin' !![0, 1; 1, 0]

/-- The formula for the hyperbolic pairing. -/
theorem hyperbolic_apply (u w : Fin 2 → ℂ) : hyperbolic u w = u 0 * w 1 + u 1 * w 0 := by
  simp [hyperbolic, Matrix.toBilin'_apply, Fin.sum_univ_two]

/-- The hyperbolic pairing is nondegenerate. -/
theorem hyperbolic_nondegenerate : hyperbolic.Nondegenerate := by
  refine ⟨fun u hu => ?_, fun w hw => ?_⟩
  · funext i
    fin_cases i
    · simpa [hyperbolic_apply] using hu (Pi.single 1 1)
    · simpa [hyperbolic_apply] using hu (Pi.single 0 1)
  · funext i
    fin_cases i
    · simpa [hyperbolic_apply] using hw (Pi.single 1 1)
    · simpa [hyperbolic_apply] using hw (Pi.single 0 1)

/-- The operator `e₂ ↦ e₁ ↦ 0`. -/
def shift : Module.End ℂ (Fin 2 → ℂ) :=
  Matrix.toLin' !![0, 1; 0, 0]

/-- The formula for the shift. -/
theorem shift_apply (u : Fin 2 → ℂ) : shift u = ![u 1, 0] := by
  ext i; fin_cases i <;> simp [shift, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- The shift squares to zero. -/
theorem shift_mul_shift : shift * shift = 0 := by
  refine LinearMap.ext fun u => ?_
  ext i; fin_cases i <;> simp [shift_apply]

/-- The series `1 + zN`. -/
def nilSeries : PowerSeries (Module.End ℂ (Fin 2 → ℂ)) :=
  PowerSeries.mk fun k => if k = 0 then 1 else if k = 1 then shift else 0

/-- `1 + zN` is an `R`-matrix of the hyperbolic plane. -/
def nilMatrix : RMatrix hyperbolic where
  series := nilSeries
  constantCoeff_series := by
    simp [nilSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  symplectic k u w := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    match k with
    | 0 => simp [nilSeries]
    | 1 =>
      simp [nilSeries, Finset.sum_range_succ, hyperbolic_apply, shift_apply]
    | 2 => simp [nilSeries, Finset.sum_range_succ, hyperbolic_apply, shift_apply]
    | k + 3 =>
      rw [if_neg (by omega)]
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases (show 2 ≤ i ∨ 2 ≤ k + 3 - i by omega) with h | h
      · simp [nilSeries, show i ≠ 0 by omega, show i ≠ 1 by omega]
      · simp [nilSeries, show k + 3 - i ≠ 0 by omega, show k + 3 - i ≠ 1 by omega]

/-- `1 + z` is not an `R`-matrix: its coefficient of `z²` fails the condition. -/
theorem not_exists_rMatrix_one_add_X :
    ¬ ∃ R : RMatrix hyperbolic,
      R.series = PowerSeries.mk fun k => if k ≤ 1 then (1 : Module.End ℂ (Fin 2 → ℂ)) else 0 := by
  rintro ⟨R, hR⟩
  have h := R.symplectic 2 (Pi.single 0 1) (Pi.single 1 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hR] at h
  simp [Finset.sum_range_succ, hyperbolic_apply] at h

omit [FiniteDimensional ℂ V] in
/-- The inverse series inverts on the left. -/
theorem invOfUnit_mul (R : RMatrix η) :
    PowerSeries.invOfUnit R.series 1 * R.series = 1 := by
  set S := PowerSeries.invOfUnit R.series 1
  have h1 : R.series * S = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [R.constantCoeff_series, Units.val_one])
  have h2 : S * PowerSeries.invOfUnit S 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [PowerSeries.constantCoeff_invOfUnit]; simp)
  have h3 : R.series = PowerSeries.invOfUnit S 1 :=
    calc R.series = R.series * (S * PowerSeries.invOfUnit S 1) := by rw [h2, mul_one]
      _ = (R.series * S) * PowerSeries.invOfUnit S 1 := (mul_assoc _ _ _).symm
      _ = _ := by rw [h1, one_mul]
  conv_lhs => rw [h3]
  exact h2

omit [FiniteDimensional ℂ V] in
/-- `R⁻¹(z) R(z) = 1`. -/
theorem sum_invCoeff_mul_coeff (R : RMatrix η) (k : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      R.invCoeff p.1 * PowerSeries.coeff p.2 R.series = if k = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff k) (invOfUnit_mul R)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
  exact h

/-- The inverse of `1 + zN` is `1 - zN`. -/
theorem invCoeff_nilMatrix (k : ℕ) :
    nilMatrix.invCoeff k = if k = 0 then 1 else if k = 1 then -shift else 0 := by
  have hc : ∀ j, PowerSeries.coeff j nilMatrix.series =
      if j = 0 then 1 else if j = 1 then shift else 0 := fun j => by
    simp [nilMatrix, nilSeries]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h := sum_invCoeff_mul_coeff nilMatrix k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at h
    rcases k with _ | k
    · simpa [hc] using h
    · rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => ?_)] at h
      · rw [ih k (by omega)] at h
        rcases k with _ | _ | k
        · simp [hc] at h
          simpa [eq_neg_iff_add_eq_zero, add_comm] using h
        · simp [hc] at h
          refine LinearMap.ext fun u => ?_
          have h' := LinearMap.congr_fun h u
          ext i
          have hi := congrFun h' i
          fin_cases i <;> simpa [shift_apply] using hi
        · simp [hc] at h
          simpa using h
      · have := Finset.mem_range.1 hi
        simp [hc, show k + 1 - i ≠ 0 by omega, show k + 1 - i ≠ 1 by omega]

/-- The inverse bivector of a symmetric pairing in a basis and its dual basis. -/
theorem copairing_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι] (hη : η.Nondegenerate)
    (b : Module.Basis ι ℂ V) :
    η.copairing hη = ∑ i, η.dualBasis hη b i ⊗ₜ[ℂ] b i := by
  have h : (dualTensorHomEquiv ℂ V V).symm LinearMap.id = ∑ i, b.coord i ⊗ₜ[ℂ] b i := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun v => ?_
    simp [dualTensorHomEquiv, b.sum_repr]
  rw [LinearMap.BilinForm.copairing, h, map_sum]
  simp [LinearMap.BilinForm.dualBasis]

/-- The inverse bivector inverts the pairing: `∑ η(v, x_i) y_i = v`. -/
theorem lid_map_copairing (hη : η.Nondegenerate) (hs : η.IsSymm) (v : V) :
    TensorProduct.lid ℂ V (TensorProduct.map (η v) LinearMap.id (η.copairing hη)) = v := by
  classical
  let b := Module.finBasis ℂ V
  rw [copairing_eq_sum hη b, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply]
  conv_rhs => rw [← b.sum_repr v]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • b i) ?_
  rw [hs.eq]
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, LinearMap.BilinForm.apply_dualBasis_left, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, LinearMap.BilinForm.apply_dualBasis_left, if_neg hj, smul_zero]
  · simp

/-- `(z' + z'')E = η⁻¹ - (R⁻¹ ⊗ R⁻¹)η⁻¹` away from the first column. -/
theorem edgeCoeff_add (hη : η.Nondegenerate) (R : RMatrix η) (a b : ℕ) :
    R.edgeCoeff hη a (b + 1) + R.edgeCoeff hη (a + 1) b = R.defectCoeff hη (a + 1) (b + 1) := by
  rw [RMatrix.edgeCoeff, Finset.sum_range_succ']
  have e : ∀ j, (-1 : ℂ) ^ (j + 1) • R.defectCoeff hη (a + 1 + (j + 1)) (b + 1 - (j + 1)) =
      -((-1 : ℂ) ^ j • R.defectCoeff hη (a + 1 + 1 + j) (b - j)) := fun j => by
    rw [pow_succ, mul_neg_one, neg_smul, Nat.succ_sub_succ, add_right_comm (a + 1) 1 j]
    rfl
  simp only [e, Finset.sum_neg_distrib, RMatrix.edgeCoeff, pow_zero, one_smul, add_zero,
    tsub_zero]
  abel

/-- `(z' + z'')E = η⁻¹ - (R⁻¹ ⊗ R⁻¹)η⁻¹` in the first row. -/
theorem edgeCoeff_zero_right (hη : η.Nondegenerate) (R : RMatrix η) (a : ℕ) :
    R.edgeCoeff hη a 0 = R.defectCoeff hη (a + 1) 0 := by
  simp [RMatrix.edgeCoeff]

/-- The inverse series is `R^*(-z)`, with the adjoint for `η`. -/
theorem invCoeff_eq_leftAdjoint (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η) (k : ℕ) :
    R.invCoeff k =
      (-1 : ℂ) ^ k • η.leftAdjointOfNondegenerate hη (PowerSeries.coeff k R.series) := by
  let A := fun p => η.leftAdjointOfNondegenerate hη (PowerSeries.coeff p R.series)
  let P : PowerSeries (Module.End ℂ V) := PowerSeries.mk fun p => (-1 : ℂ) ^ p • A p
  have hA : ∀ p x y, η (A p x) y = η x (PowerSeries.coeff p R.series y) := fun p =>
    η.isAdjointPairLeftAdjointOfNondegenerate hη _
  have hP : P * R.series = 1 := by
    refine PowerSeries.ext fun n => LinearMap.ext fun w => ?_
    refine (η.toDual hη).injective (LinearMap.ext fun u => ?_)
    rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def, PowerSeries.coeff_mul,
      PowerSeries.coeff_one]
    have h := R.symplectic n u w
    simp only [P, PowerSeries.coeff_mk, LinearMap.sum_apply, map_sum, Module.End.mul_apply,
      LinearMap.smul_apply, map_smul, smul_eq_mul, hA]
    calc ∑ p ∈ antidiagonal n, (-1 : ℂ) ^ p.1 *
          η (PowerSeries.coeff p.2 R.series w) (PowerSeries.coeff p.1 R.series u)
        = (-1 : ℂ) ^ n * ∑ p ∈ antidiagonal n, (-1 : ℂ) ^ p.2 *
          η (PowerSeries.coeff p.1 R.series u) (PowerSeries.coeff p.2 R.series w) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hs.eq (PowerSeries.coeff p.2 R.series w), ← mem_antidiagonal.1 hp, pow_add,
            ← mul_assoc, mul_assoc ((-1 : ℂ) ^ p.1), ← mul_pow, neg_one_mul, neg_neg, one_pow,
            mul_one]
      _ = _ := by
          rw [h]
          rcases n with _ | n
          · simp [hs.eq w u]
          · simp
  have h1 : R.series * PowerSeries.invOfUnit R.series 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [R.constantCoeff_series, Units.val_one])
  rw [RMatrix.invCoeff, ← left_inv_eq_right_inv hP h1, PowerSeries.coeff_mk]

/-- The symplectic condition in operator form: `R(z) R^*(-z) = 1`. -/
theorem sum_mul_leftAdjoint (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η) (k : ℕ) :
    ∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 R.series * ((-1 : ℂ) ^ p.2 •
      η.leftAdjointOfNondegenerate hη (PowerSeries.coeff p.2 R.series)) =
      if k = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff k) (PowerSeries.mul_invOfUnit R.series 1
    (by rw [R.constantCoeff_series, Units.val_one]))
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun p _ =>
    congrArg _ (invCoeff_eq_leftAdjoint hη hs R p.2).symm

/-- A series with constant term `1` is an `R`-matrix exactly when `R(z) R^*(-z) = 1`, with the
adjoint for `η`. -/
theorem exists_series_eq_iff (hη : η.Nondegenerate) (hs : η.IsSymm)
    (S : PowerSeries (Module.End ℂ V)) (h0 : PowerSeries.constantCoeff S = 1) :
    (∃ R : RMatrix η, R.series = S) ↔ ∀ k, ∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 S *
      ((-1 : ℂ) ^ p.2 • η.leftAdjointOfNondegenerate hη (PowerSeries.coeff p.2 S)) =
        if k = 0 then 1 else 0 := by
  refine ⟨fun ⟨R, hR⟩ => hR ▸ sum_mul_leftAdjoint hη hs R, fun h => ⟨⟨S, h0, fun k u w => ?_⟩, rfl⟩⟩
  let P : PowerSeries (Module.End ℂ V) := PowerSeries.mk fun p =>
    (-1 : ℂ) ^ p • η.leftAdjointOfNondegenerate hη (PowerSeries.coeff p S)
  have hSP : S * P = 1 := PowerSeries.ext fun n => by
    simp only [P, PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one, h n]
  have hPS : P * S = 1 := by
    have hl := PowerSeries.invOfUnit_mul S 1 (by rw [h0, Units.val_one])
    rw [← left_inv_eq_right_inv hl hSP, hl]
  have e := congrArg (fun f : PowerSeries (Module.End ℂ V) => η (PowerSeries.coeff k f u) w) hPS
  simp only [P, PowerSeries.coeff_mul, PowerSeries.coeff_mk, LinearMap.sum_apply, map_sum,
    Module.End.mul_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
    η.isAdjointPairLeftAdjointOfNondegenerate hη _ _ w, PowerSeries.coeff_one] at e
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [e]
  split_ifs <;> simp

/-- The series `exp z` is an `R`-matrix of the line with the product as pairing. -/
def expMatrix : RMatrix (LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ) where
  series := PowerSeries.map (algebraMap ℂ (Module.End ℂ ℂ)) (PowerSeries.exp ℂ)
  constantCoeff_series := by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  symplectic k u w := by
    have hk := congrArg (PowerSeries.coeff k) (PowerSeries.exp_mul_exp_neg_eq_one (A := ℂ))
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at hk
    calc _ = (∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 (PowerSeries.exp ℂ) *
          PowerSeries.coeff p.2 (PowerSeries.evalNegHom (PowerSeries.exp ℂ))) * (u * w) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [PowerSeries.evalNegHom]
          simp only [Rat.smul_def]
          push_cast
          ring
      _ = _ := by rw [hk]; split_ifs <;> simp

/-- An `R`-matrix may have a nonzero first coefficient that is self-adjoint: `exp z` on a line.
The condition is on `R(z)` against `R^*(-z)`, not against `R^*(z)`. -/
theorem exists_coeff_one_series_eq_one :
    ∃ R : RMatrix (LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ),
      PowerSeries.coeff 1 R.series = 1 :=
  ⟨expMatrix, by simp [expMatrix]⟩

/-- As an operator the numerator of the edge series is `1 - R⁻¹(z'')R(-z')`, minus the numerator
of `W_R`. -/
theorem lid_map_defectCoeff (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η) (a b : ℕ)
    (v : V) :
    TensorProduct.lid ℂ V (TensorProduct.map (η v) LinearMap.id (R.defectCoeff hη a b)) =
      (if a = 0 ∧ b = 0 then v else 0) -
        (-1 : ℂ) ^ a • R.invCoeff b (PowerSeries.coeff a R.series v) := by
  have hv : ∀ x, η v (R.invCoeff a x) = (-1 : ℂ) ^ a * η (PowerSeries.coeff a R.series v) x :=
    fun x => by
      rw [invCoeff_eq_leftAdjoint hη hs, LinearMap.smul_apply, map_smul, smul_eq_mul, hs.eq v,
        η.isAdjointPairLeftAdjointOfNondegenerate hη _ x v, hs.eq x]
  have key : ∀ t, TensorProduct.lid ℂ V (TensorProduct.map (η v) LinearMap.id
      (TensorProduct.map (R.invCoeff a) (R.invCoeff b) t)) =
      (-1 : ℂ) ^ a • R.invCoeff b (TensorProduct.lid ℂ V
        (TensorProduct.map (η (PowerSeries.coeff a R.series v)) LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hv, smul_smul]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  rw [RMatrix.defectCoeff, map_sub, map_sub, key, lid_map_copairing hη hs]
  split_ifs <;> simp [lid_map_copairing hη hs]

/-- The edge series with `z'' = 0` is `(1 - R(-z'))/z'`: the sign is that of `-W_R`. -/
theorem lid_map_edgeCoeff_zero_right (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η)
    (a : ℕ) (v : V) :
    TensorProduct.lid ℂ V (TensorProduct.map (η v) LinearMap.id (R.edgeCoeff hη a 0)) =
      (-1 : ℂ) ^ a • PowerSeries.coeff (a + 1) R.series v := by
  rw [edgeCoeff_zero_right, lid_map_defectCoeff hη hs, if_neg (by simp), zero_sub,
    RMatrix.invCoeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]
  simp [pow_succ]

/-- The inverse bivector of the hyperbolic plane is `e₁ ⊗ e₂ + e₂ ⊗ e₁`. -/
theorem copairing_hyperbolic :
    hyperbolic.copairing hyperbolic_nondegenerate =
      Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 0 1 + Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 1 1 := by
  classical
  have hd : ∀ i, hyperbolic.dualBasis hyperbolic_nondegenerate (Pi.basisFun ℂ (Fin 2)) i =
      Pi.single (1 - i) 1 := by
    intro i
    refine (hyperbolic.toDual hyperbolic_nondegenerate).injective (LinearMap.ext fun v => ?_)
    rw [← (Pi.basisFun ℂ (Fin 2)).sum_repr v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def,
      LinearMap.BilinForm.apply_dualBasis_left, hyperbolic_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [copairing_eq_sum hyperbolic_nondegenerate (Pi.basisFun ℂ (Fin 2)), Fin.sum_univ_two, hd, hd]
  simp

/-- The edge series of `1 + zN` has constant term `e₁ ⊗ e₁`. -/
theorem edgeCoeff_nilMatrix_zero_zero :
    nilMatrix.edgeCoeff hyperbolic_nondegenerate 0 0 = Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1 := by
  have h0 : shift (Pi.single 0 1) = 0 := by
    ext i; fin_cases i <;> simp [shift_apply]
  have h1 : shift (Pi.single 1 1) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [shift_apply]
  rw [edgeCoeff_zero_right, RMatrix.defectCoeff, copairing_hyperbolic, invCoeff_nilMatrix,
    invCoeff_nilMatrix]
  simp [h0, h1, TensorProduct.neg_tmul]

omit [FiniteDimensional ℂ V] in
/-- `T` has no terms of degree zero or one. -/
theorem translationCoeff_zero_one (R : RMatrix η) (one : V) :
    R.translationCoeff one 0 = 0 ∧ R.translationCoeff one 1 = 0 := by
  refine ⟨rfl, ?_⟩
  show one - R.invCoeff 0 one = 0
  rw [RMatrix.invCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_invOfUnit]
  simp

omit [FiniteDimensional ℂ V] in
/-- `R(z)(1 - T(z)/z) = 1`, that is `1 - T/z = R⁻¹(z)1`. -/
theorem sum_coeff_translationCoeff (R : RMatrix η) (one : V) (k : ℕ) :
    ∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 R.series
        ((if p.2 = 0 then one else 0) - R.translationCoeff one (p.2 + 1)) =
      if k = 0 then one else 0 := by
  have h := congrArg (fun f : PowerSeries (Module.End ℂ V) => PowerSeries.coeff k f one)
    (PowerSeries.mul_invOfUnit R.series 1 (by rw [R.constantCoeff_series, Units.val_one]))
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_one, LinearMap.sum_apply,
    Module.End.mul_apply] at h
  simp only [RMatrix.translationCoeff, sub_sub_cancel]
  refine h.trans ?_
  split_ifs <;> simp

/-- For `1 + zN` and the unit `e₂`, `T(z) = e₁ z²`. -/
theorem translationCoeff_nilMatrix :
    nilMatrix.translationCoeff (Pi.single 1 1) 2 = Pi.single 0 1 ∧
      nilMatrix.translationCoeff (Pi.single 1 1) 3 = 0 := by
  constructor
  · show (if (1 : ℕ) = 0 then (Pi.single 1 1 : Fin 2 → ℂ) else 0) -
      nilMatrix.invCoeff 1 (Pi.single 1 1) = _
    rw [invCoeff_nilMatrix]
    ext i; fin_cases i <;> simp [shift_apply]
  · show (if (2 : ℕ) = 0 then (Pi.single 1 1 : Fin 2 → ℂ) else 0) -
      nilMatrix.invCoeff 2 (Pi.single 1 1) = _
    rw [invCoeff_nilMatrix]
    simp

omit [Module ℂ V] [FiniteDimensional ℂ V] in
/-- **The translation term inserts `T(ψ)` at the forgotten points**: for `T = t z` the term with one
new point is `Θ(v, t) ψ_{n+1}`. -/
theorem translationTerm_psi (M : ModuliIntersectionData.{u}) (Θ : M.ClassFamily V)
    (hΘ : ∀ g n (v : Fin n → V), (∃ i, v i = 0) → Θ g n v = 0) (t : V) {g n : ℕ}
    (h : 2 < 2 * g + n) (v : Fin n → V) :
    M.translationTerm (fun k => if k = 1 then t else 0) Θ g n 1 v =
      Θ g (n + 1) (Fin.snoc v t) * M.psiClass (Fin.last n) := by
  have e : Fin.append v (fun _ : Fin 1 => t) = Fin.snoc v t := Fin.append_right_eq_snoc v _
  rw [translationTerm, Fintype.sum_eq_single (fun _ => ⟨1, by omega⟩)]
  · simp only [↓reduceIte, e, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      pow_one, mul_one]
    rfl
  · intro k hk
    rw [hΘ, zero_mul]
    refine ⟨Fin.natAdd n 0, ?_⟩
    rw [Fin.append_right, if_neg]
    exact fun h => hk (funext fun j => by rw [Subsingleton.elim j 0]; exact Fin.ext h)

omit [FiniteDimensional ℂ V] in
/-- The inverse of the identity series is the identity. -/
theorem invCoeff_idMatrix (k : ℕ) : (idMatrix η).invCoeff k = if k = 0 then 1 else 0 := by
  have h := sum_invCoeff_mul_coeff (idMatrix η) k
  rw [Finset.sum_eq_single (k, 0) (fun p hp hne => ?_) (fun h => absurd (by simp) h)] at h
  · simpa [idMatrix] using h
  · have hp' : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have : p.2 ≠ 0 := fun h0 => hne (Prod.ext (by simp; omega) h0)
    simp [idMatrix, PowerSeries.coeff_one, this]

/-- The edge series of the identity vanishes. -/
theorem edgeCoeff_idMatrix (hη : η.Nondegenerate) (a b : ℕ) :
    (idMatrix η).edgeCoeff hη a b = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [RMatrix.defectCoeff, if_neg (by omega), invCoeff_idMatrix, if_neg (by omega)]
  simp

/-- When the intersection pairing of every `M(g, n)` is nondegenerate, as it is for the
Deligne–Mumford spaces, a family has at most one image under the action of an `R`-matrix. -/
theorem isRMatrixAction_unique : ∀ (M : ModuliIntersectionData.{1}),
    (∀ g n, ∀ β : ComplexCohomology (M.space g n), (∀ γ, M.integral g n (β * γ) = 0) → β = 0) →
    ∀ (hη : η.Nondegenerate) (R : RMatrix η) (Θ Ω Ω' : M.ClassFamily V),
      M.IsRMatrixAction hη R Θ Ω → M.IsRMatrixAction hη R Θ Ω' →
        ∀ g n, 2 < 2 * g + n → ∀ v, Ω g n v = Ω' g n v := by
  intro M hM hη R Θ Ω Ω' h h' g n hs v
  obtain ⟨β, hβ, e⟩ := h g n hs v _ (Module.finBasis ℂ V)
  obtain ⟨β', hβ', e'⟩ := h' g n hs v _ (Module.finBasis ℂ V)
  rw [e, e']
  refine Finset.sum_congr rfl fun Γ _ => congrArg ((Γ.weight : ℂ) • ·) ?_
  refine sub_eq_zero.1 (hM g n _ fun γ => ?_)
  rw [sub_mul, map_sub, hβ Γ γ, hβ' Γ γ, sub_self]

/-! ### The residue form, the constraint and the edge series -/

/-- The constant series `-1` of a line is not an `R`-matrix, although it preserves the pairing. -/
theorem not_exists_rMatrix_neg_one : ¬ ∃ R : RMatrix (LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ),
    R.series = PowerSeries.C (-1) := by
  rintro ⟨R, hR⟩
  have h := R.constantCoeff_series
  rw [hR, PowerSeries.constantCoeff_C] at h
  have h1 := LinearMap.congr_fun h 1
  norm_num at h1

/-- The residue at `z = 0` of `η((S u z^i)(-z), (S w z^j)(z))`, for integers `i`, `j`. -/
def residue (η : LinearMap.BilinForm ℂ V) (S : PowerSeries (Module.End ℂ V)) (i j : ℤ)
    (u w : V) : ℂ :=
  if i + j < 0 then ∑ p ∈ antidiagonal (-1 - i - j).toNat,
    (-1 : ℂ) ^ ((p.1 : ℤ) + i) * η (PowerSeries.coeff p.1 S u) (PowerSeries.coeff p.2 S w)
  else 0

omit [FiniteDimensional ℂ V] in
/-- **The `R`-matrices preserve the symplectic form of `V((z))`**, and among the series with
constant term `1` only they do: on monomials the residue form is `(-1)^i η(u, w)` for `i + j = -1`
and zero otherwise. -/
theorem exists_series_eq_iff_residue (S : PowerSeries (Module.End ℂ V))
    (h0 : PowerSeries.constantCoeff S = 1) :
    (∃ R : RMatrix η, R.series = S) ↔ ∀ (i j : ℤ) (u w : V),
      residue η S i j u w = if i + j = -1 then (-1 : ℂ) ^ i * η u w else 0 := by
  refine ⟨fun ⟨R, hR⟩ i j u w => ?_, fun h => RMatrix.exists_series_eq_of_sum S h0
    fun k u w => ?_⟩
  · subst hR
    unfold residue
    by_cases hij : i + j < 0
    · rw [if_pos hij, Finset.sum_congr rfl fun p _ => by
        rw [zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num), zpow_natCast,
          mul_comm ((-1 : ℂ) ^ p.1) ((-1 : ℂ) ^ i), mul_assoc],
        ← Finset.mul_sum, R.sum_neg_one_pow_pairing]
      by_cases h1 : i + j = -1
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega), mul_zero]
    · rw [if_neg hij, if_neg (by omega)]
  · have e := h 0 (-1 - k) u w
    rw [residue, if_pos (by omega), show (-1 - (0 : ℤ) - (-1 - k)).toNat = k by omega] at e
    simp only [add_zero, zero_add, zpow_natCast, zpow_zero, one_mul] at e
    rw [e]
    simp only [sub_eq_self, Nat.cast_eq_zero]

omit [FiniteDimensional ℂ V] in
/-- **Group law.** Products and inverses of `R`-matrices are `R`-matrices. -/
theorem exists_series_mul_and_inv (R R' : RMatrix η) :
    (∃ R'' : RMatrix η, R''.series = R.series * R'.series) ∧
      ∃ R'' : RMatrix η, R''.series = PowerSeries.invOfUnit R.series 1 :=
  ⟨R.exists_series_mul R', R.exists_series_inv⟩

/-- The contraction of the first factor of `(A ⊗ B)η⁻¹` with `v`. -/
theorem lid_map_map_copairing (hη : η.Nondegenerate) (hs : η.IsSymm) (A B : Module.End ℂ V)
    (v : V) : TensorProduct.lid ℂ V (TensorProduct.map (η v) LinearMap.id
      (TensorProduct.map A B (η.copairing hη))) =
      B (η.leftAdjointOfNondegenerate hη A v) := by
  have key : ∀ t, TensorProduct.lid ℂ V (TensorProduct.map (η v) LinearMap.id
      (TensorProduct.map A B t)) = B (TensorProduct.lid ℂ V
        (TensorProduct.map (η (η.leftAdjointOfNondegenerate hη A v)) LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [η.isAdjointPairLeftAdjointOfNondegenerate hη A v x]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [key, lid_map_copairing hη hs]

/-- **The constraint of a cohomological field theory**: for a series `S` with constant term `1`,
the numerator `η⁻¹ - (S⁻¹(z') ⊗ S⁻¹(z''))η⁻¹` vanishes at `z' = -z''`, so that the edge series
exists, exactly when `S` is an `R`-matrix. -/
theorem exists_series_eq_iff_defect (hη : η.Nondegenerate) (hs : η.IsSymm)
    (S : PowerSeries (Module.End ℂ V)) (h0 : PowerSeries.constantCoeff S = 1) :
    (∃ R : RMatrix η, R.series = S) ↔ ∀ k : ℕ, ∑ p ∈ antidiagonal k, (-1 : ℂ) ^ p.1 •
      TensorProduct.map (PowerSeries.coeff p.1 (PowerSeries.invOfUnit S 1))
        (PowerSeries.coeff p.2 (PowerSeries.invOfUnit S 1)) (η.copairing hη) =
      if k = 0 then η.copairing hη else 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨R, rfl⟩ k
    have e := R.sum_neg_one_pow_smul_defectCoeff hη hs k
    simp only [RMatrix.defectCoeff, RMatrix.invCoeff, smul_sub, Finset.sum_sub_distrib,
      sub_eq_zero] at e
    rw [← e]
    rcases k with _ | k
    · simp
    · rw [if_neg k.succ_ne_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [if_neg (by omega), smul_zero]
  · set T := PowerSeries.invOfUnit S 1
    obtain ⟨R, hR⟩ := (exists_series_eq_iff hη hs T (by simp [T])).2 fun k => by
      refine LinearMap.ext fun v => ?_
      have e := congrArg
        (fun t => TensorProduct.lid ℂ V (TensorProduct.map (η v) LinearMap.id t)) (h k)
      simp only [map_sum, map_smul, lid_map_map_copairing hη hs] at e
      rw [← Finset.Nat.sum_antidiagonal_swap]
      simp only [Prod.fst_swap, Prod.snd_swap, LinearMap.sum_apply, Module.End.mul_apply,
        LinearMap.smul_apply, map_smul]
      rw [e]
      split_ifs <;> simp [lid_map_copairing hη hs]
    obtain ⟨R', hR'⟩ := R.exists_series_inv
    refine ⟨R', hR'.trans ?_⟩
    rw [hR]
    exact (left_inv_eq_right_inv (PowerSeries.mul_invOfUnit S 1 (by rw [h0, Units.val_one]))
      (PowerSeries.mul_invOfUnit T 1 (by simp [T]))).symm

omit [FiniteDimensional ℂ V] in
/-- The inverse of a product: `(RR')⁻¹ = R'⁻¹ R⁻¹`. -/
theorem invCoeff_of_series_mul (R R' R'' : RMatrix η) (h : R''.series = R.series * R'.series)
    (k : ℕ) : R''.invCoeff k = ∑ p ∈ antidiagonal k, R'.invCoeff p.1 * R.invCoeff p.2 := by
  have hl : PowerSeries.invOfUnit R'.series 1 * PowerSeries.invOfUnit R.series 1 *
      R''.series = 1 := by
    rw [h, mul_assoc, ← mul_assoc (PowerSeries.invOfUnit R.series 1), invOfUnit_mul R, one_mul,
      invOfUnit_mul R']
  have hr : R''.series * PowerSeries.invOfUnit R''.series 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [R''.constantCoeff_series, Units.val_one])
  rw [RMatrix.invCoeff, ← left_inv_eq_right_inv hl hr, PowerSeries.coeff_mul]
  rfl

omit [FiniteDimensional ℂ V] in
/-- The vectors of a product: `T_{RR'} = T_{R'} + R'⁻¹T_R`, so that the `R`-matrices followed by
their translations compose. -/
theorem translationCoeff_of_series_mul (R R' R'' : RMatrix η)
    (h : R''.series = R.series * R'.series) (one : V) (k : ℕ) :
    R''.translationCoeff one k = R'.translationCoeff one k +
      ∑ p ∈ antidiagonal k, R'.invCoeff p.1 (R.translationCoeff one p.2) := by
  cases k with
  | zero => simp [RMatrix.translationCoeff]
  | succ k =>
    have h1 : ∑ p ∈ antidiagonal k, R'.invCoeff p.1 (if p.2 = 0 then one else 0) =
        R'.invCoeff k one := by
      rw [Finset.sum_eq_single (k, 0) (fun p hp hne => ?_) fun hk => absurd (by simp) hk]
      · simp
      · rw [if_neg, map_zero]
        rintro h0
        exact hne (Prod.ext (by have := mem_antidiagonal.1 hp; omega) h0)
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [RMatrix.translationCoeff, map_zero, zero_add, map_sub, Finset.sum_sub_distrib, h1,
      invCoeff_of_series_mul R R' R'' h k, LinearMap.sum_apply, Module.End.mul_apply]
    abel

/-- The convolution of a series in `z'`, `z''` with `S⁻¹(z') ⊗ S⁻¹(z'')`. -/
def convolve (S : RMatrix η) (X : ℕ → ℕ → V ⊗[ℂ] V) (a c : ℕ) : V ⊗[ℂ] V :=
  ∑ p ∈ antidiagonal a, ∑ q ∈ antidiagonal c,
    TensorProduct.map (S.invCoeff p.1) (S.invCoeff q.1) (X p.2 q.2)

/-- **The edge series of a product**: `E_{RR'} = E_{R'} + (R'⁻¹ ⊗ R'⁻¹)E_R`, which is what the
action law asks of the edges, as an edge of `R` is met by the `R'⁻¹(ψ)` of the two vertices. -/
theorem edgeCoeff_of_series_mul (hη : η.Nondegenerate) (hs : η.IsSymm) (R R' R'' : RMatrix η)
    (h : R''.series = R.series * R'.series) (a c : ℕ) :
    R''.edgeCoeff hη a c = R'.edgeCoeff hη a c + ∑ p ∈ antidiagonal a, ∑ q ∈ antidiagonal c,
      TensorProduct.map (R'.invCoeff p.1) (R'.invCoeff q.1) (R.edgeCoeff hη p.2 q.2) := by
  refine (RMatrix.eq_edgeCoeff hη hs R''
    (fun a c => R'.edgeCoeff hη a c + convolve R' (R.edgeCoeff hη) a c) (fun a c => ?_) a c).symm
  have h1 : (if a = 0 then 0 else convolve R' (R.edgeCoeff hη) (a - 1) c) =
      convolve R' (fun i j => if i = 0 then 0 else R.edgeCoeff hη (i - 1) j) a c := by
    rcases a with _ | a
    · simp [convolve]
    · simp [convolve, Finset.Nat.sum_antidiagonal_succ']
  have h2 : (if c = 0 then 0 else convolve R' (R.edgeCoeff hη) a (c - 1)) =
      convolve R' (fun i j => if j = 0 then 0 else R.edgeCoeff hη i (j - 1)) a c := by
    rcases c with _ | c
    · simp [convolve]
    · simp [convolve, Finset.Nat.sum_antidiagonal_succ']
  have h3 : convolve R' (fun i j => if i = 0 then 0 else R.edgeCoeff hη (i - 1) j) a c +
      convolve R' (fun i j => if j = 0 then 0 else R.edgeCoeff hη i (j - 1)) a c =
      convolve R' (R.defectCoeff hη) a c := by
    simp only [convolve, ← Finset.sum_add_distrib, ← map_add, R.edgeCoeff_mul_add hη hs]
  have h4 : R'.defectCoeff hη a c + convolve R' (R.defectCoeff hη) a c =
      R''.defectCoeff hη a c := by
    have e1 : convolve R' (fun i j => if i = 0 ∧ j = 0 then η.copairing hη else 0) a c =
        TensorProduct.map (R'.invCoeff a) (R'.invCoeff c) (η.copairing hη) := by
      rw [convolve, Finset.sum_eq_single (a, 0), Finset.sum_eq_single (c, 0)]
      · simp
      · intro q hq hne
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
        rw [if_neg, map_zero]
        exact fun hh => hne (Prod.ext (by omega) hh.2)
      · simp
      · intro p hp hne
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [if_neg, map_zero]
        exact fun hh => hne (Prod.ext (by omega) hh.1)
      · simp
    have e2 : convolve R' (fun i j => TensorProduct.map (R.invCoeff i) (R.invCoeff j)
        (η.copairing hη)) a c =
        TensorProduct.map (R''.invCoeff a) (R''.invCoeff c) (η.copairing hη) := by
      simp only [convolve, invCoeff_of_series_mul R R' R'' h, ← TensorProduct.mapBilinear_apply,
        map_sum, LinearMap.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      simp only [TensorProduct.mapBilinear_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
      rfl
    have e3 : convolve R' (R.defectCoeff hη) a c =
        convolve R' (fun i j => if i = 0 ∧ j = 0 then η.copairing hη else 0) a c -
        convolve R' (fun i j => TensorProduct.map (R.invCoeff i) (R.invCoeff j)
          (η.copairing hη)) a c := by
      simp only [convolve, RMatrix.defectCoeff, map_sub, Finset.sum_sub_distrib]
    rw [e3, e1, e2, RMatrix.defectCoeff, RMatrix.defectCoeff]
    abel
  rw [← h4, ← h3, ← h1, ← h2, ← R'.edgeCoeff_mul_add hη hs a c]
  rcases a with _ | a <;> rcases c with _ | c <;> simp
  abel

/-- **The division by `z' + z''` is exact**: with `z' = 0` the quotient is the numerator over
`z''`. -/
theorem edgeCoeff_zero_left (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η) (c : ℕ) :
    R.edgeCoeff hη 0 c = R.defectCoeff hη 0 (c + 1) :=
  R.edgeCoeff_zero_left hη hs c

/-- `(z' + z'')E = η⁻¹ - (R⁻¹(z') ⊗ R⁻¹(z''))η⁻¹` in every coefficient, no other series has this
product with `z' + z''`, and `E(z'', z')` is `E(z', z'')` with its factors exchanged. -/
theorem edgeCoeff_quotient (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η) :
    (∀ a c, (if a = 0 then 0 else R.edgeCoeff hη (a - 1) c) +
      (if c = 0 then 0 else R.edgeCoeff hη a (c - 1)) = R.defectCoeff hη a c) ∧
    (∀ E : ℕ → ℕ → V ⊗[ℂ] V, (∀ a c, (if a = 0 then 0 else E (a - 1) c) +
      (if c = 0 then 0 else E a (c - 1)) = R.defectCoeff hη a c) → E = R.edgeCoeff hη) ∧
    ∀ a c, TensorProduct.comm ℂ V V (R.edgeCoeff hη a c) = R.edgeCoeff hη c a :=
  ⟨R.edgeCoeff_mul_add hη hs,
    fun E hE => funext fun a => funext fun c => R.eq_edgeCoeff hη hs E hE a c,
    R.comm_edgeCoeff hη hs⟩

/-- `T(z) = z(1 - R^*(-z)1)`: the inverse series is the adjoint of `R(-z)`. -/
theorem translationCoeff_eq_leftAdjoint (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η)
    (one : V) (k : ℕ) : R.translationCoeff one (k + 1) = (if k = 0 then one else 0) -
      (-1 : ℂ) ^ k • η.leftAdjointOfNondegenerate hη (PowerSeries.coeff k R.series) one := by
  rw [RMatrix.translationCoeff, invCoeff_eq_leftAdjoint hη hs, LinearMap.smul_apply]

/-- The product is a nondegenerate pairing of the line. -/
theorem mul_nondegenerate : (LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ).Nondegenerate :=
  ⟨fun a ha => by simpa using ha 1, fun a ha => by simpa using ha 1⟩

/-- The inverse of `exp z` on a line is `exp(-z)`. -/
theorem invCoeff_expMatrix (k : ℕ) :
    expMatrix.invCoeff k 1 = PowerSeries.coeff k (PowerSeries.evalNegHom (PowerSeries.exp ℂ)) := by
  have e := expMatrix.pairing_invCoeff mul_nondegenerate k 1 1
  simp only [LinearMap.mul_apply', mul_one, one_mul] at e
  rw [e, PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
  simp [expMatrix]

/-- **The formula for `ζ`**: for `R = exp z` on a line `T(z) = z - z exp(-z)`, which is `-ζ` for
`ζ = z exp(-a₁ z) - z` with `a₁ = 1`. -/
theorem translationCoeff_expMatrix :
    PowerSeries.mk (expMatrix.translationCoeff 1) =
      PowerSeries.X - PowerSeries.X * PowerSeries.evalNegHom (PowerSeries.exp ℂ) := by
  ext k
  rcases k with _ | k
  · simp [RMatrix.translationCoeff]
  · simp [RMatrix.translationCoeff, invCoeff_expMatrix, PowerSeries.coeff_X]

/-- **Flat identity.** For `R = exp z` on a line, in degree two on `M(0, 4)` the four legs, the
three boundary divisors and the translation `T₂ κ₁` add up to zero, as the pullback of the class
of `M(0, 3)` must: `T` has the sign and argument of `-ζ`, and an edge carries `-W`. -/
theorem flatIdentity_zero_four :
    4 * expMatrix.invCoeff 1 1 + 3 * TensorProduct.lid ℂ ℂ (TensorProduct.map
      ((LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ) 1) LinearMap.id
        (expMatrix.edgeCoeff mul_nondegenerate 0 0)) + expMatrix.translationCoeff 1 2 = 0 := by
  rw [lid_map_edgeCoeff_zero_right mul_nondegenerate ⟨fun a b => mul_comm a b⟩,
    RMatrix.translationCoeff, invCoeff_expMatrix]
  simp [expMatrix, PowerSeries.evalNegHom]
  norm_num

/-! ### The action -/

omit [FiniteDimensional ℂ V] in
/-- The inverse series has constant term `1`. -/
theorem invCoeff_zero (R : RMatrix η) : R.invCoeff 0 = 1 := by
  simp [RMatrix.invCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- **Action law on the Deligne–Mumford spaces**: for a multilinear family of even classes, natural
in the points, the image under `R` of the image under `R'` is the image under `RR'`. -/
theorem isRMatrixAction_mul_deligneMumford : ∀ (M : ModuliIntersectionData.{1}),
    M.IsDeligneMumford → ∀ (hη : η.Nondegenerate), η.IsSymm → ∀ (R R' R'' : RMatrix η),
    R''.series = R.series * R'.series →
    ∀ (W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)))
      (Θ' Ω : M.ClassFamily V),
    (∀ g n, 2 < 2 * g + n → ∀ v k, Odd k →
      DirectSum.component ℂ ℕ (singularCohomologyB ℂ (M.space g n) ℂ) k (W g n v) = 0) →
    (∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) v,
      ComplexCohomology.pullback (M.relabel σ).hom (W g n v) = W g n (v ∘ σ)) →
    M.IsRMatrixAction hη R' (fun g n => ⇑(W g n)) Θ' →
    (M.IsRMatrixAction hη R Θ' Ω ↔ M.IsRMatrixAction hη R'' (fun g n => ⇑(W g n)) Ω) := by
  intro M hM hη hs R R' R'' h W Θ' Ω he hσ h'
  refine hM.isRMatrixAction_mul_iff hη hs h W (fun _ _ _ _ => rfl) (fun g n hn v k hk => ?_) hσ h' Ω
  exact (congrArg (ComplexCohomology.of k) (he g n hn v k hk)).trans (map_zero _)

/-- **The choice of basis is harmless**: for a multilinear family it is enough that the classes
are given in one basis. -/
theorem isRMatrixAction_iff_of_multilinear : ∀ (M : ModuliIntersectionData.{1})
    (hη : η.Nondegenerate) (R : RMatrix η) (Θ Ω : M.ClassFamily V),
    (∀ g n, 2 < 2 * g + n → ∃ W : MultilinearMap ℂ (fun _ : Fin n => V)
      (ComplexCohomology (M.space g n)), ∀ x, Θ g n x = W x) →
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℂ V), M.IsRMatrixAction hη R Θ Ω ↔
      ∀ g n, 2 < 2 * g + n → ∀ v, ∃ β : StableGraph g n → ComplexCohomology (M.space g n),
        (∀ Γ : StableGraph g n, IsPushforward (M.glueGraph Γ)
          (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
          (M.graphTerm hη R b Θ Γ v) (β Γ)) ∧
        Ω g n v = ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • β Γ := by
  intro M hη R Θ Ω hΘ r b
  refine ⟨fun h g n hs v => h g n hs v r b, fun h g n hs v r' b' => ?_⟩
  obtain ⟨β, hβ, e⟩ := h g n hs v
  refine ⟨β, fun Γ => ?_, e⟩
  rw [graphTerm_eq_of_basis hη R b' b Θ Γ fun w => hΘ _ _ (Γ.two_lt_valence w)]
  exact hβ Γ

/-- **The bounds on the exponents are harmless** on the Deligne–Mumford spaces: the powers of a
cotangent class past the dimension vanish, and any larger bound gives the term of a graph. -/
theorem graphTerm_bound_harmless : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (hη : η.Nondegenerate) (R : RMatrix η) (r : ℕ) (b : Module.Basis (Fin r) ℂ V)
      (Θ : M.ClassFamily V) (g n : ℕ), 2 < 2 * g + n →
    (∀ (i : Fin n) j, 3 * g + n - 2 ≤ j → M.psiClass (g := g) i ^ j = 0) ∧
    ∀ (Γ : StableGraph g n) (K : ℕ), 3 * g + n - 2 ≤ K → ∀ v,
      M.graphTerm hη R b Θ Γ v = ∑ k : Γ.Slot → Fin K, ∑ i : Fin Γ.numEdges × Bool → Fin r,
        (∏ e, (b.tensorProduct b).repr
            (R.edgeCoeff hη (k (.inr (e, false))) (k (.inr (e, true))))
            (i (e, false), i (e, true))) •
          (List.ofFn fun w => ComplexCohomology.pullback
            ⟨fun x : ∀ w, M.space (Γ.genus w) (Γ.valence w) => x w, continuous_apply w⟩
            (Θ (Γ.genus w) (Γ.valence w)
                (fun a => Sum.elim (fun l => R.invCoeff (k (.inl l)) (v l)) (fun h => b (i h))
                  (Γ.slot w a)) *
              (List.ofFn fun a : Fin (Γ.valence w) =>
                M.psiClass a ^ (k (Γ.slot w a) : ℕ)).prod)).prod :=
  fun _ hM hη R _ b Θ _ _ hs =>
    ⟨fun i _ hj => hM.psiClass_pow_eq_zero hs i hj,
      fun Γ _ hK v => hM.graphTerm_eq_sum_of_le hη R b Θ Γ hK v⟩

/-! ### Translations -/

open StableMappingClass StableMappingClass.Moduli StableMappingClass.Recon FurtherTheory.Translation
  FurtherTheory.GiventalWitness FurtherNotions.GiventalAction

omit [FiniteDimensional ℂ V] in
/-- With the opposite series a term changes by `(-1)^m`. -/
theorem translationTerm_neg : ∀ (M : ModuliIntersectionData.{1}) (T : ℕ → V) (Θ : M.ClassFamily V)
    (g n m : ℕ), (∃ W : MultilinearMap ℂ (fun _ : Fin (n + m) => V)
      (ComplexCohomology (M.space g (n + m))), ∀ x, Θ g (n + m) x = W x) → ∀ v,
    M.translationTerm (-T) Θ g n m v = (-1 : ℂ) ^ m • M.translationTerm T Θ g n m v := by
  rintro M T Θ g n m ⟨W, hW⟩ v
  rw [translationTerm, translationTerm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (Fin.append v fun j => (-T) (k j)) = fun i =>
      Fin.append (fun _ : Fin n => (1 : ℂ)) (fun _ : Fin m => (-1 : ℂ)) i •
        Fin.append v (fun j => T (k j)) i := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  rw [e, hW, hW, MultilinearMap.map_smul_univ, Fin.prod_univ_add, smul_mul_assoc]
  simp

omit [FiniteDimensional ℂ V] in
/-- **A family has at most one translate.**  In the types without stable curves the spaces are
empty, and there is nothing to choose. -/
theorem isTranslation_unique : ∀ (M : ModuliIntersectionData.{1}) (T : ℕ → V)
    (Θ Θ₁ Θ₂ : M.ClassFamily V), M.IsTranslation T Θ Θ₁ → M.IsTranslation T Θ Θ₂ → Θ₁ = Θ₂ := by
  intro M T Θ Θ₁ Θ₂ h₁ h₂
  funext g n
  by_cases hs : 2 < 2 * g + n
  · exact translation_unique hs (fun _ _ _ _ => IsPushforward.unique
      fun _ => eq_zero_of_integral_mul h₁.1 hs) h₁ h₂
  · obtain ⟨⟨e, -⟩, -⟩ := h₁
    have := isEmpty_moduli_of_le_two (not_lt.1 hs)
    have : IsEmpty (M.space g n) := (e g n).toEquiv.isEmpty
    have := FurtherTheory.DeligneMumford.subsingleton_cohomology_of_isEmpty (X := M.space g n)
    exact funext fun v => Subsingleton.elim _ _

omit [FiniteDimensional ℂ V] in
/-- It is enough to know a translate in the stable types. -/
theorem isTranslation_iff_eq : ∀ (M : ModuliIntersectionData.{1}) (T : ℕ → V)
    (Θ Θ' Θ'' : M.ClassFamily V), M.IsTranslation T Θ Θ' →
      (M.IsTranslation T Θ Θ'' ↔ ∀ g n, 2 < 2 * g + n → ∀ v, Θ'' g n v = Θ' g n v) :=
  fun M T Θ Θ' Θ'' h => ⟨fun h' _ _ _ _ => by rw [isTranslation_unique M T Θ Θ' Θ'' h h'],
    fun e => isTranslation_congr (fun _ _ _ => rfl)
      (fun g n hs => funext fun v => (e g n hs v).symm) h⟩

omit [FiniteDimensional ℂ V] in
/-- **A convergent sum has its usual value**: if the integrals of the terms of a translation,
divided by `m!`, have a convergent sum, then that is the integral of the translate. -/
theorem integral_of_isTranslation : ∀ (M : ModuliIntersectionData.{1}) (T : ℕ → V)
    (Θ Θ' : M.ClassFamily V), M.IsTranslation T Θ Θ' →
    ∀ g n (h : 2 < 2 * g + n) (v : Fin n → V) (γ : ComplexCohomology (M.space g n)) (x : ℂ),
      Filter.Tendsto (fun K => ∑ m ∈ Finset.range K, (m.factorial : ℂ)⁻¹ * M.integral g (n + m)
        (M.translationTerm T Θ g n m v * ComplexCohomology.pullback (M.forgetMany h m) γ))
          Filter.atTop (nhds x) → M.integral g n (Θ' g n v * γ) = x := by
  intro M T Θ Θ' hT g n h v γ x hx
  obtain ⟨β, hβ, hv⟩ := (isTranslation_iff_isRationalSum.1 hT).2.2.2 g n h v
  refine (hv.map ((M.integral g n).comp (LinearMap.mulRight ℂ γ))).eq_of_tendsto ?_
  simpa [← hβ _ γ] using hx

omit [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] in
/-- The term without new points is the class of `Θ`. -/
theorem translationTerm_zero (M : ModuliIntersectionData.{u}) (T : ℕ → V) (Θ : M.ClassFamily V)
    (g n : ℕ) (v : Fin n → V) : M.translationTerm T Θ g n 0 v = Θ g n v := by
  rw [translationTerm, Fintype.sum_unique, List.ofFn_zero, List.prod_nil, mul_one]
  exact congrArg (Θ g n) (funext fun i => Fin.append_left v _ i)

omit [FiniteDimensional ℂ V] in
/-- **First order**: where the terms with two or more new points have no integrals, a translate
adds the integral of `Θ(v, T(ψ))` over the universal curve. -/
theorem isTranslation_firstOrder : ∀ (M : ModuliIntersectionData.{1}) (T : ℕ → V)
    (Θ Θ' : M.ClassFamily V), M.IsTranslation T Θ Θ' →
    ∀ g n (h : 2 < 2 * g + n) (v : Fin n → V) (γ : ComplexCohomology (M.space g n)),
      (∀ m, 2 ≤ m → M.integral g (n + m)
        (M.translationTerm T Θ g n m v * ComplexCohomology.pullback (M.forgetMany h m) γ) = 0) →
      M.integral g n (Θ' g n v * γ) = M.integral g n (Θ g n v * γ) + M.integral g (n + 1)
        (M.translationTerm T Θ g n 1 v * ComplexCohomology.pullback (M.forgetMany h 1) γ) := by
  intro M T Θ Θ' hT g n h v γ h2
  refine integral_of_isTranslation M T Θ Θ' hT g n h v γ _
    (tendsto_atTop_of_eventually_const (i₀ := 2) fun K hK => ?_)
  have hid : ComplexCohomology.pullback (M.forgetMany h 0) γ = γ :=
    DFunLike.congr_fun (singularCohomologyRingMap_id (R := ℂ) (X := M.space g n)) γ
  rw [Finset.eventually_constant_sum (fun m hm => by rw [h2 m hm, mul_zero]) hK,
    Finset.sum_range_succ, Finset.sum_range_one, translationTerm_zero, hid]
  simp

omit [FiniteDimensional ℂ V] in
/-- **No translation.** A family of `A^DM` is its own translate by zero. -/
theorem isTranslation_zero_iff : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ Θ Θ' : M.ClassFamily V, Θ ∈ M.naturalFamilies V → (M.IsTranslation 0 Θ Θ' ↔ Θ' = Θ) := by
  intro M hM Θ Θ' hΘ
  have hex : M.IsTranslation 0 Θ Θ := isTranslation_of_sum hM rfl hΘ
    fun g n h v => ⟨1, fun m => if m = 0 then Θ g n v else 0, fun m γ => by
      rcases m with _ | m <;> dsimp only
      · rw [if_pos rfl, translationTerm_zero]
        exact isPushforward_id _ _ γ
      · rw [if_neg m.succ_ne_zero, translationTerm, Finset.sum_eq_zero fun k _ => by
          rw [eq_zero_of_mem hΘ (by omega) _
            ⟨Fin.natAdd n 0, Fin.append_right _ _ _⟩, zero_mul], zero_mul, zero_mul, map_zero,
          map_zero],
      fun m h1 => if_neg (by omega), by simp⟩
  exact ⟨fun h => isTranslation_unique M 0 Θ Θ' Θ h hex, fun h => h ▸ hex⟩

omit [FiniteDimensional ℂ V] in
/-- **The sum is finite** for a series without terms below degree two: the translate is the sum over
`m ≤ 3g - 3 + n`. -/
theorem isTranslation_iff_sum_le : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (T : ℕ → V) (Θ Θ' : M.ClassFamily V), (∀ k < 2, T k = 0) → Θ ∈ M.naturalFamilies V →
      (M.IsTranslation T Θ Θ' ↔ ∀ g n (h : 2 < 2 * g + n) (v : Fin n → V),
        ∃ β : ℕ → ComplexCohomology (M.space g n),
          (∀ m < 3 * g + n - 2, IsPushforward (M.forgetMany h m) (M.integral g (n + m))
            (M.integral g n) (M.translationTerm T Θ g n m v) (β m)) ∧
          Θ' g n v = ∑ m ∈ Finset.range (3 * g + n - 2), (m.factorial : ℂ)⁻¹ • β m) := by
  intro M hM T Θ Θ' hT hΘ
  have hz : ∀ g n (h : 2 < 2 * g + n) (v : Fin n → V) m, 3 * g + n - 2 ≤ m →
      M.translationTerm T Θ g n m v = 0 := fun g n h v m hm =>
    hM.translationTerm_eq_zero T hT Θ h
      (eq_zero_of_mem hΘ (by omega)) hm v
  refine ⟨fun hT' g n h v => ?_, fun hT' =>
    isTranslation_of_sum hM (hT 0 two_pos) hΘ fun g n h v => ?_⟩
  · obtain ⟨β, hβ, e⟩ := exists_map_eq_sum hT' h v LinearMap.id
      (N := 3 * g + n - 2) fun m β hm hβ =>
        eq_zero_of_integral_mul hM h fun γ => by
          rw [LinearMap.id_apply, hβ γ, hz g n h v m hm, zero_mul, map_zero]
    exact ⟨β, fun m _ => hβ m, e⟩
  · obtain ⟨β, hβ, e⟩ := hT' g n h v
    refine ⟨3 * g + n - 2, fun m => if m < 3 * g + n - 2 then β m else 0, fun m => ?_,
      fun m hm => if_neg (by omega),
      e.trans (Finset.sum_congr rfl fun m hm => by simp only [if_pos (Finset.mem_range.1 hm)])⟩
    dsimp only
    rcases lt_or_ge m (3 * g + n - 2) with hm | hm
    · rw [if_pos hm]; exact hβ m hm
    · intro γ
      rw [if_neg (by omega), hz g n h v m hm, zero_mul, zero_mul, map_zero, map_zero]

omit [FiniteDimensional ℂ V] in
/-- **The product is kept** by a translation from degree two on: the classes on `M(0, 3)` do not
change. -/
theorem isTranslation_zero_three : ∀ (M : ModuliIntersectionData.{1}) (T : ℕ → V)
    (Θ Θ' : M.ClassFamily V), (∀ k < 2, T k = 0) → M.IsTranslation T Θ Θ' →
      Θ' 0 3 = Θ 0 3 := by
  intro M T Θ Θ' hT h
  funext v
  obtain ⟨β, hβ, e⟩ := (isTranslation_iff_sum_le M h.1 T Θ Θ' hT h.2.2.1).1 h 0 3 (by norm_num) v
  have h0 := hβ 0 (by norm_num)
  rw [translationTerm_zero] at h0
  rw [e]
  exact Eq.trans (by simp) (IsPushforward.unique (fun _ =>
    eq_zero_of_integral_mul h.1 (by norm_num)) h0 (isPushforward_id _ _))

omit [FiniteDimensional ℂ V] in
/-- **The source's translate.** On the Deligne–Mumford spaces let `a` start in degree two.  The
translate of a family of `A^DM` by `-a` is the finite sum
`∑ (-1)^m / m! ∫ Θ(v, a(ψ), …, a(ψ))`. -/
theorem isTranslation_neg_iff : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (a : ℕ → V) (Θ Θ' : M.ClassFamily V), (∀ k < 2, a k = 0) → Θ ∈ M.naturalFamilies V →
    (M.IsTranslation (-a) Θ Θ' ↔ ∀ g n (h : 2 < 2 * g + n) (v : Fin n → V),
      ∃ β : ℕ → ComplexCohomology (M.space g n),
        (∀ m < 3 * g + n - 2, IsPushforward (M.forgetMany h m) (M.integral g (n + m))
          (M.integral g n) (M.translationTerm a Θ g n m v) (β m)) ∧
        Θ' g n v = ∑ m ∈ Finset.range (3 * g + n - 2), ((-1 : ℂ) ^ m / m.factorial) • β m) := by
  intro M hM a Θ Θ' ha hΘ
  have hsq : ∀ m : ℕ, (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := fun m => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hflip : ∀ {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) (m : ℕ) (β),
      IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
        (M.translationTerm (-a) Θ g n m v) ((-1 : ℂ) ^ m • β) ↔
      IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
        (M.translationTerm a Θ g n m v) β := by
    intro g n h v m β
    rw [translationTerm_neg M a Θ g n m (hΘ _ _ (by omega)).1 v]
    simp [IsPushforward, map_smul]
  rw [isTranslation_iff_sum_le M hM (-a) Θ Θ' (fun k hk => by simp [ha k hk]) hΘ]
  refine forall_congr' fun g => forall_congr' fun n => forall_congr' fun h => forall_congr' fun v =>
    ⟨fun ⟨β, hβ, e⟩ => ⟨fun m => (-1 : ℂ) ^ m • β m, fun m hm => (hflip h v m _).1 ?_, ?_⟩,
      fun ⟨β, hβ, e⟩ => ⟨fun m => (-1 : ℂ) ^ m • β m, fun m hm => (hflip h v m _).2 (hβ m hm), ?_⟩⟩
  · rw [smul_smul, hsq, one_smul]
    exact hβ m hm
  · rw [e]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul, div_mul_eq_mul_div, hsq, one_div]
  · rw [e]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul, div_eq_inv_mul]

/-! ### The graph of type `(0, 4)` without edges on a line -/

omit [FiniteDimensional ℂ V] in
/-- The coefficient `R⁻¹_1` is `-R₁`. -/
theorem invCoeff_one_eq_neg (R : RMatrix η) : R.invCoeff 1 = -PowerSeries.coeff 1 R.series := by
  have h := sum_invCoeff_mul_coeff R 1
  rw [Finset.Nat.antidiagonal_succ] at h
  simp [invCoeff_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, R.constantCoeff_series] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

/-- **Legs**: for the family `v₁ ⋯ v_n` the sphere with four legs has the class `∏ (1 - R₁ψ_i)`. -/
theorem graphTerm_sphereGraph (M : ModuliIntersectionData.{u})
    (R : RMatrix (LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ)) :
    M.graphTerm mul_nondegenerate R (Module.Basis.singleton (Fin 1) ℂ)
        (fun _ _ v => (∏ i, v i) • 1) sphereGraph (fun _ => 1) =
      ComplexCohomology.pullback (vertexCurve M)
        (List.ofFn fun i : Fin 4 => 1 - PowerSeries.coeff 1 R.series 1 • M.psiClass i).prod := by
  classical
  have h1 : ∀ i : Fin 4, 1 - PowerSeries.coeff 1 R.series 1 • M.psiClass (g := 0) i =
      R.invCoeff 0 1 • 1 + R.invCoeff 1 1 • M.psiClass i := fun i => by
    rw [invCoeff_zero, invCoeff_one_eq_neg, Module.End.one_apply, one_smul, LinearMap.neg_apply,
      neg_smul, sub_eq_add_neg]
  simp only [h1]
  rw [← sum_smul_prod_pow (fun k => R.invCoeff k 1), map_sum, graphTerm]
  refine Fintype.sum_equiv ⟨fun k i => k (Sum.inl i), fun k => Sum.elim k fun p => p.1.elim0,
    fun k => funext fun s => by rcases s with a | p; exacts [rfl, p.1.elim0], fun _ => rfl⟩
    _ _ fun k => ?_
  rw [Fintype.sum_eq_single (fun h => (h.1.elim0 : Fin 1))
    (fun i hi => absurd (funext fun h => h.1.elim0) hi), map_smul,
    Finset.prod_eq_one (fun e _ => e.elim0), one_smul]
  erw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, smul_mul_assoc,
    one_mul, map_smul]
  rfl

/-! ### On the Deligne–Mumford spaces -/

omit [FiniteDimensional ℂ V] in
/-- **Translation is an operation.** On the Deligne–Mumford spaces a family of `A^DM` has, for each
`a` without terms below degree two, exactly one translate by `-a`, and it lies in `A^DM` again. -/
theorem existsUnique_translate : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (a : ℕ → V) (Θ : M.ClassFamily V), (∀ k < 2, a k = 0) → Θ ∈ M.naturalFamilies V →
      ∃ Θ' ∈ M.naturalFamilies V, ∀ Θ'', M.IsTranslation (-a) Θ Θ'' ↔ Θ'' = Θ' := by
  intro M hM a Θ ha hΘ
  obtain ⟨Θ', h⟩ := exists_isTranslation hM (T := -a) (fun k hk => by simp [ha k hk]) hΘ
  exact ⟨Θ', mem_of_isTranslation h, fun Θ'' =>
    ⟨fun h' => isTranslation_unique M (-a) Θ Θ'' Θ' h' h, fun e => e ▸ h⟩⟩

omit [FiniteDimensional ℂ V] in
/-- **The series of translations** are those without a constant term: no others translate any
family, and these translate at least the zero family. -/
theorem exists_isTranslation_iff : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ T : ℕ → V, (∃ Θ Θ', M.IsTranslation T Θ Θ') ↔ T 0 = 0 := by
  refine fun M hM T => ⟨fun ⟨_, _, h⟩ => h.2.1, fun hT => ⟨0, 0, isTranslation_of_sum hM hT
    (zero_mem _) fun g n h v => ⟨0, 0, fun m γ => ?_, fun _ _ => rfl, rfl⟩⟩⟩
  simp [translationTerm]

omit [FiniteDimensional ℂ V] in
/-- **Top classes do not move**: a family of classes of the degree of the fundamental class is its
own translate by every series, as the classes `ψ` at the new points kill it. -/
theorem eq_of_isTranslation_of_top : ∀ (M : ModuliIntersectionData.{1}) (T : ℕ → V)
    (Θ Θ' : M.ClassFamily V), (∀ g n, 2 < 2 * g + n → ∀ v : Fin n → V,
      ∃ a, Θ g n v = ComplexCohomology.of (2 * (3 * g + n - 3)) a) →
    M.IsTranslation T Θ Θ' → Θ' = Θ := by
  intro M T Θ Θ' hΘ h
  refine isTranslation_unique M T Θ Θ' Θ h (isTranslation_of_sum h.1 h.2.1 h.2.2.1 fun g n hs v =>
    ⟨1, fun m => if m = 0 then Θ g n v else 0, fun m => ?_, fun m h1 => if_neg (by omega), by simp⟩)
  rcases m with _ | m <;> dsimp only
  · rw [if_pos rfl, translationTerm_zero]
    exact isPushforward_id _ _
  · rw [if_neg m.succ_ne_zero, translationTerm, Finset.sum_eq_zero fun k _ => ?_]
    · exact isPushforward_zero
    by_cases hk : (k 0 : ℕ) = 0
    · rw [eq_zero_of_mem h.2.2.1 (by omega) _ ⟨Fin.natAdd n 0, (Fin.append_right _ _ _).trans
        ((congrArg T hk).trans h.2.1)⟩, zero_mul]
    · obtain ⟨a, ha⟩ := hΘ g (n + (m + 1)) (by omega) (Fin.append v fun j => T (k j))
      rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, eq_zero_of_isPureDegree_gt h.1 (by omega)
        (IsPureDegree.mul ⟨a, ha⟩ (IsPureDegree.pow
        (⟨M.psi _, rfl⟩ : IsPureDegree 2 (M.psiClass (Fin.natAdd n 0))) (k 0))) ?_,
        zero_mul]
      have := Nat.pos_of_ne_zero hk
      omega

/-- **Families must be multilinear**: the family with the class `1` on `M(0, 3)` for all vectors and
zero in the other types has no translate. -/
theorem not_isTranslation_constant : ∀ (M : ModuliIntersectionData.{1}) (T : ℕ → ℂ)
    (Θ' : M.ClassFamily ℂ),
    ¬ M.IsTranslation T (fun g n _ => if g = 0 ∧ n = 3 then 1 else 0) Θ' := by
  intro M T Θ' h
  have h0 := eq_zero_of_mem h.2.2.1 (g := 0) (n := 3) (by norm_num) 0 ⟨0, rfl⟩
  have h1 := (integralFacts_of_isDeligneMumford h.1).integral_one
  rw [← if_pos (c := (0 = 0 ∧ 3 = 3)) (by simp) (t := (1 : ComplexCohomology (M.space 0 3)))
    (e := 0), h0, map_zero] at h1
  exact zero_ne_one h1

/-- **Families must be symmetric**: a multilinear family on `M(0, 3)` which treats the first point
apart has no translate. -/
theorem not_isTranslation_asymmetric : ∀ (M : ModuliIntersectionData.{1}) (T : ℕ → Fin 2 → ℂ)
    (Θ' : M.ClassFamily (Fin 2 → ℂ)), ¬ M.IsTranslation T (fun g n v =>
      if g = 0 ∧ n = 3 then (∏ i, v i (if i.val = 0 then 0 else 1)) • 1 else 0) Θ' := by
  intro M T Θ' h
  have h0 := (h.2.2.1 0 3 (by norm_num)).2 (Equiv.swap 0 1)
    ![Pi.single 0 1, Pi.single 1 1, Pi.single 1 1]
  have h1 := (integralFacts_of_isDeligneMumford h.1).integral_one
  simp [Fin.prod_univ_three] at h0
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- **Theories lie in `A^DM`**, with all their classes and with those of degree zero. -/
theorem omega_mem_naturalFamilies : ∀ (M : ModuliIntersectionData.{1}) (F : UnitalCohFT M V),
    (fun g n => ⇑(F.omega g n)) ∈ M.naturalFamilies V ∧
      (fun g n => ⇑(F.degreeZero.omega g n)) ∈ M.naturalFamilies V :=
  fun _ F => ⟨F.mem_naturalFamilies, F.degreeZero.mem_naturalFamilies⟩

/-- **Forgetting a point of the translate fixed by `R`.** For the translate of the degree-zero
part of a semisimple theory, a forgotten point carries `R⁻¹(ψ)1`: the sign of the translation
and of the argument of `R⁻¹` are those of the flat identity. -/
theorem pullback_forget_translate : ∀ (M : ModuliIntersectionData.{1}) (F : UnitalCohFT M V),
    F.IsSemisimple → ∀ (R : RMatrix F.pairing) (Θ : M.ClassFamily V),
      M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ →
      ∀ g n (h : 2 < 2 * g + n) (v : Fin n → V),
        ComplexCohomology.pullback (M.forget h) (Θ g n v) =
          ∑ k : Fin (3 * g + (n + 1) - 2),
            Θ g (n + 1) (Fin.snoc v (R.invCoeff k F.unit)) * M.psiClass (Fin.last n) ^ (k : ℕ) := by
  intro M F hF R Θ hΘ g n h v
  have hM := hΘ.1
  have H := intersectionFacts_of_isDeligneMumford hM
  have hB := gluingBaseChange_of_isDeligneMumford hM
  have hG := forgetFacts_of_isDeligneMumford hM
  have K := kappaFacts_of_isDeligneMumford hM
    (gluingCalculus_of_isDeligneMumford hM).toPsiGluingFacts hG hB
  have := subsingleton_space_zero_three hM
  obtain ⟨pt⟩ := H.nonempty_zero_three
  obtain ⟨f⟩ := exists_frame ⟨⟨pt⟩, fun a b => Subsingleton.elim a b ▸ Joined.refl a⟩ hF
  have hval : ∀ g n (h : 2 < 2 * g + n) (v : Fin n → V),
      Θ g n v = translationFamily f (R.translationCoeff F.unit) g n v := fun g n h v => by
    rw [translationFamily_eq_translationValue]
    exact translation_eq f H K (fun j hj => translationCoeff_of_lt_two R F.unit hj) hΘ h le_rfl v
  rw [hval g n h v, pullback_forget_translationFamily f H K rfl
    (translationCoeff_of_lt_two R F.unit Nat.one_lt_two) h v]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hval g (n + 1) (by omega)]
  simp only [RMatrix.translationCoeff, sub_sub_cancel]

omit [FiniteDimensional ℂ V] in
/-- **Translations add**: translating a family by `-b` and then by `-a` is translating it by
`-(a + b)`, as the source claims.  Here `b` may have a linear term. -/
theorem isTranslation_neg_add_iff : ∀ (M : ModuliIntersectionData.{1}) (a b : ℕ → V)
    (Θ Θ₁ Θ₂ : M.ClassFamily V), (∀ k < 2, a k = 0) → M.IsTranslation (-b) Θ Θ₁ →
      (M.IsTranslation (-a) Θ₁ Θ₂ ↔ M.IsTranslation (-(a + b)) Θ Θ₂) := by
  intro M a b Θ Θ₁ Θ₂ ha h₁
  rw [neg_add_rev]
  exact isTranslation_add_iff (fun k hk => by simp [ha k hk]) h₁ Θ₂

omit [FiniteDimensional ℂ V] in
/-- **The binomial expansion.** Let `T(z)` start in degree two.  In the potential of a family at
`T + ty` the coefficient of `t^k` is the integral of the translate by `T` at `y(ψ₁), …, y(ψ_k)`,
divided by `k!`. -/
theorem coeff_potential_of_isTranslation : ∀ (M : ModuliIntersectionData.{1}) (T : ℕ → V)
    (Θ Θ' : M.ClassFamily V), (∀ k < 2, T k = 0) → M.IsTranslation T Θ Θ' →
      ∀ (g k : ℕ) (y : ℕ → V), PowerSeries.coeff k (potential Θ g T y) =
        if 2 < 2 * g + k then (k.factorial : ℂ)⁻¹ * correlator Θ' g k fun _ => y else 0 :=
  fun _ _ _ _ hT h g k y => coeff_potential hT h g k y

omit [FiniteDimensional ℂ V] in
/-- **Translations shift the potential**: `A_a(x) = A(x - a)` for the translate by `-a`, at every
point `x(z) + ty` with `a` and `x` from degree two on. -/
theorem potential_of_isTranslation : ∀ (M : ModuliIntersectionData.{1}) (a x : ℕ → V)
    (Θ Θ' : M.ClassFamily V), (∀ k < 2, a k = 0) → (∀ k < 2, x k = 0) →
      M.IsTranslation (-a) Θ Θ' → ∀ (g : ℕ) (y : ℕ → V),
        potential Θ' g x y = potential Θ g (x - a) y :=
  fun _ _ _ _ _ ha hx h g y => potential_translate ha hx h g y

/-- **Translations and the group of the source.** An element `g exp Δ` acts by the sums over stable
graphs with `L = g⁻¹` at the legs and a symmetric series `E` at the edges.  The translate by `T(z)`
of the image of `Θ` is the image of its translate by `L(z)T(z)`; so translations commute with
`exp Δ`, where `L = 1`. -/
theorem isTranslation_iff_isGraphSum : ∀ (M : ModuliIntersectionData.{1})
    (L : ℕ → Module.End ℂ V) (E : ℕ → ℕ → V ⊗[ℂ] V),
    (∀ a c, TensorProduct.comm ℂ V V (E a c) = E c a) → ∀ T : ℕ → V, (∀ k < 2, T k = 0) →
    ∀ Θ Θ' Ω Ω' : M.ClassFamily V, (∀ g n, 2 < 2 * g + n → ∀ v k, Odd k →
      DirectSum.component ℂ ℕ (singularCohomologyB ℂ (M.space g n) ℂ) k (Θ g n v) = 0) →
    M.IsTranslation (fun k => ∑ p ∈ antidiagonal k, L p.1 (T p.2)) Θ Θ' → IsGraphSum L E Θ Ω →
    (M.IsTranslation T Ω Ω' ↔ IsGraphSum L E Θ' Ω') := by
  intro M L E hE T hT Θ Θ' Ω Ω' he h₁ h₂
  exact FurtherTheory.Intertwining.isTranslation_iff_isGraphSum L hE hT (fun _ => rfl)
    (fun g n h v k hk => (congrArg (ComplexCohomology.of k) (he g n h v k hk)).trans (map_zero _))
    h₁ h₂ Ω'

/-- **The action intertwines translations**: the translate of `RΘ` by a series `T(z)` that starts in
degree two is the image under `R` of the translate of `Θ` by `R⁻¹(z)T(z)`. -/
theorem isTranslation_iff_isRMatrixAction : ∀ (M : ModuliIntersectionData.{1})
    (hη : η.Nondegenerate), η.IsSymm → ∀ (R : RMatrix η) (T : ℕ → V), (∀ k < 2, T k = 0) →
    ∀ Θ Θ' Ω Ω' : M.ClassFamily V, (∀ g n, 2 < 2 * g + n → ∀ v k, Odd k →
      DirectSum.component ℂ ℕ (singularCohomologyB ℂ (M.space g n) ℂ) k (Θ g n v) = 0) →
    M.IsTranslation (fun k => ∑ p ∈ antidiagonal k, R.invCoeff p.1 (T p.2)) Θ Θ' →
    M.IsRMatrixAction hη R Θ Ω → (M.IsTranslation T Ω Ω' ↔ M.IsRMatrixAction hη R Θ' Ω') := by
  intro M hη hs R T hT Θ Θ' Ω Ω' he h₁ h₂
  exact FurtherTheory.Intertwining.isTranslation_iff_isRMatrixAction hη hs R hT (fun _ => rfl)
    (fun g n h v k hk => (congrArg (ComplexCohomology.of k) (he g n h v k hk)).trans (map_zero _))
    h₁ h₂ Ω'

/-- **Action law with the translations**: let every `R`-matrix act after the translation by its own
vector, as on the theories with a flat identity.  Then `R` after `R'` is `RR'`. -/
theorem isRMatrixAction_translationCoeff_mul : ∀ (M : ModuliIntersectionData.{1})
    (hη : η.Nondegenerate), η.IsSymm → ∀ (R R' R'' : RMatrix η),
    R''.series = R.series * R'.series → ∀ (one : V) (Ψ Θ' Ω' Θ Θ'' Ω : M.ClassFamily V),
    (∀ g n, 2 < 2 * g + n → ∀ v k, Odd k →
      DirectSum.component ℂ ℕ (singularCohomologyB ℂ (M.space g n) ℂ) k (Ψ g n v) = 0) →
    M.IsTranslation (R'.translationCoeff one) Ψ Θ' → M.IsRMatrixAction hη R' Θ' Ω' →
    M.IsTranslation (R.translationCoeff one) Ω' Θ →
    M.IsTranslation (R''.translationCoeff one) Ψ Θ'' →
    (M.IsRMatrixAction hη R Θ Ω ↔ M.IsRMatrixAction hη R'' Θ'' Ω) := by
  intro M hη hs R R' R'' h one Ψ Θ' Ω' Θ Θ'' Ω he h₁ h₁' h₂ h₃
  rw [show R''.translationCoeff one = _ from funext (translationCoeff_of_series_mul R R' R'' h one)]
    at h₃
  exact FurtherTheory.Intertwining.isRMatrixAction_isTranslation_mul_iff hη hs h
    (fun _ => translationCoeff_of_lt_two R' one) (fun _ => translationCoeff_of_lt_two R one)
    (fun g n h v k hk => (congrArg (ComplexCohomology.of k) (he g n h v k hk)).trans (map_zero _))
    h₁ h₁' h₂ h₃ Ω

omit [FiniteDimensional ℂ V] in
/-- **The potential is translated.** An integral of the translate against classes `ψ` is the sum of
those of `Θ` with `T(ψ)` at further points, where all classes `ψ` are those of the larger spaces:
`A_a(x) = A(x - a)`, coefficient by coefficient in `x`. -/
theorem integral_translate_psi : ∀ (M : ModuliIntersectionData.{1}) (T : ℕ → V)
    (Θ Θ' : M.ClassFamily V), (∀ k < 2, T k = 0) → M.IsTranslation T Θ Θ' →
      ∀ g n, 2 < 2 * g + n → ∀ (v : Fin n → V) (k : Fin n → ℕ),
        M.integral g n (Θ' g n v * (List.ofFn fun i => M.psiClass i ^ k i).prod) =
          ∑ m ∈ range (3 * g + n - 2), (m.factorial : ℂ)⁻¹ * M.integral g (n + m)
            (M.translationTerm T Θ g n m v *
              (List.ofFn fun i => M.psiClass (Fin.castAdd m i) ^ k i).prod) := by
  intro M T Θ Θ' hT h g n hs v k
  obtain ⟨β, hβ, e⟩ := (isTranslation_iff_sum_le M h.1 T Θ Θ' hT h.2.2.1).1 h g n hs v
  rw [e, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, hβ m (mem_range.1 hm)]
  refine congrArg (fun x => (m.factorial : ℂ)⁻¹ * M.integral g (n + m) x) ?_
  rw [translationTerm, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ∃ j, (l j : ℕ) = 0
  · obtain ⟨j, hj⟩ := hl
    rw [eq_zero_of_mem h.2.2.1 (by omega) _
      ⟨Fin.natAdd n j, by rw [Fin.append_right, hj]; exact h.2.1⟩]
    simp only [zero_mul]
  · push Not at hl
    rw [mul_assoc, mul_assoc]
    exact congrArg _ (prod_mul_pullback_forgetMany h.1 hs id k (fun j => l j) hl)

/-- A family of classes is natural in the points and **obeys the gluing laws** of `η` at the nodes
of stable curves with a marked point. -/
def ObeysGluing (M : ModuliIntersectionData.{1}) (hη : η.Nondegenerate) (Ω : M.ClassFamily V) :
    Prop :=
  (∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → V),
    ComplexCohomology.pullback (M.relabel σ).hom (Ω g n v) = Ω g n (v ∘ σ)) ∧
  (∀ g₁ n₁ g₂ n₂, 2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℂ V) (v : Fin (n₁ + n₂) → V),
    ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl rfl).hom
        (Ω (g₁ + g₂) (n₁ + n₂) v) =
      ∑ i, ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), _))
          (Ω g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.castAdd n₂ a)) (b i))) *
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), _))
          (Ω g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.natAdd n₁ a)) (η.dualBasis hη b i)))) ∧
  ∀ g n, 1 ≤ n → ∀ (r : ℕ) (b : Module.Basis (Fin r) ℂ V) (v : Fin n → V),
    ComplexCohomology.pullback (M.glueNonsep rfl).hom (Ω (g + 1) n v) =
      ∑ i, Ω g (n + 2) (Fin.snoc (Fin.snoc v (b i)) (η.dualBasis hη b i))

/-- **Theories are turned into theories.** On the Deligne–Mumford spaces the image under `R` of an
even multilinear family that obeys the gluing laws obeys them too. -/
theorem isRMatrixAction_gluing : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (hη : η.Nondegenerate), η.IsSymm → ∀ (R : RMatrix η)
      (W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)))
      (Ω : M.ClassFamily V),
    (∀ g n, 2 < 2 * g + n → ∀ v k, Odd k →
      DirectSum.component ℂ ℕ (singularCohomologyB ℂ (M.space g n) ℂ) k (W g n v) = 0) →
    ObeysGluing M hη (fun g n => ⇑(W g n)) →
    M.IsRMatrixAction hη R (fun g n => ⇑(W g n)) Ω → ObeysGluing M hη Ω := by
  intro M hM hη hs R W Ω he hW hΩ
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have he' : ∀ g n, 2 < 2 * g + n → ∀ v, IsEvenClass (W g n v) := fun g n h v k hk =>
    (congrArg (ComplexCohomology.of k) (he g n h v k hk)).trans (map_zero _)
  have hW' : IsGluingFamily η hη W :=
    { relabel := hW.1
      glueSep := by
        rintro _ _ g₁ n₁ g₂ n₂ rfl rfl h₁ h₂ r b v
        exact hW.2.1 g₁ n₁ g₂ n₂ h₁ h₂ r b v
      glueNonsep := by
        rintro _ g n rfl hn - r b v
        exact hW.2.2 g n hn r b v }
  let b₀ := Module.finBasis ℂ V
  have e := (isRMatrixAction_iff W (fun _ _ _ _ => rfl) R H (graphGlueFacts_of_isDeligneMumford hM)
    C.toPsiGluingFacts he' hW.1 b₀ Ω).1 hΩ
  refine ⟨fun g n h σ v => ?_, fun g₁ n₁ g₂ n₂ h₁ h₂ r b v => ?_, fun g n hn r b v => ?_⟩
  · rw [e g n h, e g n h]
    exact FurtherTheory.ActionGluing.actionSum_relabel hs R hW' he' b₀ C H h σ v
  · rw [e _ _ (by omega)]
    simp only [e _ _ h₁, e _ _ h₂]
    exact FurtherTheory.ActionGluing.actionSum_glueSep hs R hW' he' b₀ C H h₁ h₂ b v
  · rw [e _ _ (by omega)]
    simp only [e g (n + 2) (by omega)]
    exact FurtherTheory.ActionGluing.actionSum_glueNonsep hs R hW' he' b₀ C H hn b v

/-- Example. On the Deligne–Mumford spaces every `R`-matrix acts on the topological part `ω` of a
semisimple theory, and `R(Tω)` obeys the gluing laws and has `ω` as its part of degree zero. -/
theorem exists_isRMatrixAction_gluing : ∀ (M : ModuliIntersectionData.{1}) (F : UnitalCohFT M V),
    F.IsSemisimple → ∀ R : RMatrix F.pairing, ∃ Θ Ω : M.ClassFamily V,
      M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
      M.IsRMatrixAction F.pairing_nondegenerate R Θ Ω ∧ ObeysGluing M F.pairing_nondegenerate Ω ∧
      ∀ g n, 2 < 2 * g + n → ∀ v,
        ComplexCohomology.degreeZero _ (Ω g n v) = F.degreeZero.omega g n v := by
  intro M F hF R
  have hM := F.isDeligneMumford
  have H := intersectionFacts_of_isDeligneMumford hM
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  have G := graphGlueFacts_of_isDeligneMumford hM
  have K := kappaFacts_of_isDeligneMumford hM hψ (forgetFacts_of_isDeligneMumford hM)
    (gluingBaseChange_of_isDeligneMumford hM)
  obtain ⟨f⟩ := exists_frame H.pathConnectedSpace_zero_three hF
  obtain ⟨Θ, hT, hR⟩ := exists_isTranslation_isRMatrixAction f R H K G hψ
  have L := isGluingFamily_actionFamily f R (gluingCalculus_of_isDeligneMumford hM) H K
  exact ⟨Θ, _, hT, hR, ⟨L.relabel, fun g₁ n₁ g₂ n₂ => L.glueSep _ _ g₁ n₁ g₂ n₂ rfl rfl,
    fun g n hn => L.glueNonsep _ g n rfl hn (by omega)⟩,
    fun g n h v => (degreePart_zero_actionFamily f R H K G hψ hM h v).trans
      (H.hasTQFTValues f g n h v).symm⟩

/-- **On the smooth curves `RΘ` is `Θ` with `R⁻¹(ψ)` on the legs**: there the graphs with edges do
not count. -/
theorem pullback_smooth_of_isRMatrixAction : ∀ (M : ModuliIntersectionData.{1}),
    M.IsDeligneMumford → ∀ (hη : η.Nondegenerate) (R : RMatrix η) (Θ Ω : M.ClassFamily V),
      M.IsRMatrixAction hη R Θ Ω → ∀ g n, 2 < 2 * g + n → ∀ (v : Fin n → V)
        (i : C(((M.toModularGluingData.boundary g n)ᶜ : Set (M.space g n)), M.space g n)),
        (∀ x, i x = x) → ComplexCohomology.pullback i (Ω g n v) = ComplexCohomology.pullback i
          (∑ k : Fin n → Fin (3 * g + n - 2), Θ g n (fun l => R.invCoeff (k l) (v l)) *
            (List.ofFn fun l => M.psiClass l ^ (k l : ℕ)).prod) := by
  intro M hM hη R Θ Ω hΩ g n h v i hi
  obtain rfl : i = smoothInclusion M g n := ContinuousMap.ext hi
  exact (intersectionFacts_of_isDeligneMumford hM).pullback_action hΩ h v

/-- On `M(0, 4)` every class `ψ` has the integral `1`. -/
theorem integral_psiClass_zero_four {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    (i : Fin 4) : M.integral 0 4 (M.psiClass i) = 1 := by
  have h := (psiGluingFacts_of_isDeligneMumford hM).relabel 0 4 (by norm_num) (Equiv.swap 0 i) 0
  rw [Equiv.symm_swap, Equiv.swap_apply_left] at h
  rw [← h, integral_pullback_relabel hM (by norm_num), hM.integral_psiClass_zero_four]

/-- Example. **The translate by `z²` adds `κ₁`**: for the family `v₁ ⋯ v_n` its integral over
`M(0, 4)` is that of `ψ₅²` over `M(0, 5)`, which is `1`. -/
theorem exists_isTranslation_integral_eq_one : ∃ (M : ModuliIntersectionData.{1})
    (Θ' : M.ClassFamily ℂ),
      M.IsTranslation (fun k => if k = 2 then 1 else 0) (fun _ _ v => (∏ i, v i) • 1) Θ' ∧
      M.integral 0 4 (Θ' 0 4 fun _ => 1) = 1 := by
  obtain ⟨M, hM⟩ := exists_moduliIntersectionData_isDeligneMumford
  let T : ℕ → ℂ := fun k => if k = 2 then 1 else 0
  have hT : ∀ k < 2, T k = 0 := fun k hk => if_neg hk.ne
  let Θ : M.ClassFamily ℂ := fun _ _ v => (∏ i, v i) • 1
  have hΘ : Θ ∈ M.naturalFamilies ℂ := by
    simpa using functionals_mem_naturalFamilies (fun _ : Unit => LinearMap.id) fun _ _ => (1 : ℂ)
  obtain ⟨Θ', h'⟩ := exists_isTranslation hM hT hΘ
  refine ⟨M, Θ', h', ?_⟩
  obtain ⟨β, hβ, e⟩ := (isTranslation_iff_sum_le M hM T Θ Θ' hT hΘ).1 h' 0 4 (by norm_num)
    fun _ => 1
  have hi : ∀ m < 2, M.integral 0 4 (β m) = M.integral 0 (4 + m) (M.translationTerm T Θ 0 4 m
      fun _ => 1) := fun m hm => by
    have := hβ m hm 1
    rwa [mul_one, map_one, mul_one] at this
  have e0 : M.translationTerm T Θ 0 4 0 (fun _ => 1) = 1 := by
    rw [translationTerm, Fintype.sum_unique, List.ofFn_zero, List.prod_nil, mul_one]
    simp only [Θ]
    rw [Finset.prod_eq_one fun i _ => Fin.append_left _ _ i, one_smul]
  have e1 : M.translationTerm T Θ 0 4 1 (fun _ => 1) = M.psiClass (Fin.last 4) ^ 2 := by
    rw [translationTerm, Fintype.sum_eq_single (fun _ => ⟨2, by norm_num⟩)]
    · simp only [Θ, T, ↓reduceIte, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one]
      rw [Finset.prod_eq_one fun i _ => Fin.addCases (fun a => Fin.append_left _ _ a)
        (fun a => Fin.append_right _ _ a) i, one_smul, one_mul]
      rfl
    · intro k hk
      rw [eq_zero_of_mem hΘ (by norm_num), zero_mul]
      refine ⟨Fin.natAdd 4 0, ?_⟩
      rw [Fin.append_right]
      exact if_neg fun h => hk (funext fun j => by rw [Subsingleton.elim j 0]; exact Fin.ext h)
  have h1 : M.integral 0 5 (M.psiClass (Fin.last 4) ^ 2) = 1 := by
    have hκ : IsPushforward (M.forget (g := 0) (n := 3) (by norm_num)) (M.integral 0 4)
        (M.integral 0 3) (M.psiClass (Fin.last 3) ^ 2) 0 := by
      rw [hM.psiClass_pow_eq_zero (by norm_num) _ (by norm_num)]
      exact isPushforward_zero
    have := FurtherTheory.Moduli.isPushforward_forget_psiClass_pow_succ hM (by norm_num)
      (by norm_num) 1 hκ 1
    rw [map_zero, zero_add, pow_one, mul_one, map_one, mul_one] at this
    exact this.symm.trans (integral_psiClass_zero_four hM _)
  rw [e, map_sum, Finset.sum_range_succ, Finset.sum_range_one, map_smul, map_smul, hi 0 two_pos,
    hi 1 one_lt_two, e0, e1]
  erw [h1]
  rw [integral_eq_zero_of_ne hM (by norm_num) 0 (by norm_num) 1 isPureDegree_one]
  simp

/-- Example. **The legs carry `R⁻¹(ψ)`**: on `M(0, 4)` the sphere with four legs has for `exp z` and
the family `v₁ ⋯ v_n` the class `∏ (1 - ψ_i)`, which is not `∏ (1 + ψ_i)`. -/
theorem exists_graphTerm_sphereGraph : ∃ (M : ModuliIntersectionData.{1})
    (hη : (LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ).Nondegenerate)
    (R : RMatrix (LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ)),
    PowerSeries.coeff 1 R.series 1 = 1 ∧
      M.graphTerm hη R (Module.Basis.singleton (Fin 1) ℂ) (fun _ _ v => (∏ i, v i) • 1) sphereGraph
          (fun _ => 1) =
        ComplexCohomology.pullback (vertexCurve M) (List.ofFn fun i => 1 - M.psiClass i).prod ∧
      M.graphTerm hη R (Module.Basis.singleton (Fin 1) ℂ) (fun _ _ v => (∏ i, v i) • 1) sphereGraph
          (fun _ => 1) ≠
        ComplexCohomology.pullback (vertexCurve M) (List.ofFn fun i => 1 + M.psiClass i).prod := by
  obtain ⟨M, hM⟩ := exists_moduliIntersectionData_isDeligneMumford
  have hR : PowerSeries.coeff 1 expMatrix.series 1 = 1 := by simp [expMatrix]
  have e := graphTerm_sphereGraph M expMatrix
  simp only [hR, one_smul] at e
  refine ⟨M, mul_nondegenerate, expMatrix, hR, e, fun h => ?_⟩
  have hψ : ∀ i j : Fin 4, M.psiClass (g := 0) i * M.psiClass j = 0 := fun i j =>
    eq_zero_of_isPureDegree_gt hM (by norm_num)
      (IsPureDegree.mul (⟨M.psi i, rfl⟩ : IsPureDegree 2 _) ⟨M.psi j, rfl⟩) (by norm_num)
  have hint : ∀ x, M.productIntegral sphereGraph.genus sphereGraph.valence
      (ComplexCohomology.pullback (vertexCurve M) x) = M.integral 0 4 x := fun x => by
    have H := (integralFacts_of_isDeligneMumford hM).integrates 1 sphereGraph.genus
      sphereGraph.valence (Fin.cases x fun i => i.elim0)
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, Fin.prod_univ_one] at H
    exact H
  have h' := congrArg (M.productIntegral sphereGraph.genus sphereGraph.valence) (e.symm.trans h)
  rw [hint, hint] at h'
  simp [mul_add, add_mul, mul_sub, sub_mul, hψ, integral_psiClass_zero_four hM] at h'
  exact absurd (show (8 : ℂ) = 0 by linear_combination -h') (by norm_num)

/-- Families `a_{g,n} v₁ ⋯ v_n` on a line lie in `A^DM`. -/
theorem smul_one_mem_naturalFamilies (M : ModuliIntersectionData.{1}) (a : ℕ → ℕ → ℂ) :
    (fun g n v => (a g n * ∏ i, v i) • 1) ∈ M.naturalFamilies ℂ := fun g n _ =>
  ⟨⟨(MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).smulRight (a g n • 1), fun x => by
    simp [smul_smul, mul_comm]⟩, fun σ x => by
    simp only [map_smul, map_one, Function.comp_apply, Equiv.prod_comp σ x]⟩

/-- **The translate by a linear series.** On the Deligne–Mumford spaces let `a_{g,n} v₁ ⋯ v_n` be
classes on a line, zero for many points.  Their translate by `cz` has the coefficients
`∑_m (2g-3+n+m choose m) c^m a_{g,n+m}`. -/
theorem isTranslation_line_iff : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (c : ℂ) (a : ℕ → ℕ → ℂ) (N : ℕ), (∀ g n, N ≤ n → a g n = 0) → ∀ Θ' : M.ClassFamily ℂ,
      M.IsTranslation (fun k => if k = 1 then c else 0) (fun g n v => (a g n * ∏ i, v i) • 1) Θ' ↔
        ∀ g n, 2 < 2 * g + n → ∀ v, Θ' g n v = ((∑ m ∈ range N,
          (2 * g + n - 3 + m).choose m * c ^ m * a g (n + m)) * ∏ i, v i) • 1 := by
  intro M hM c a N ha Θ'
  refine isTranslation_iff_eq M _ _ _ Θ' (isTranslation_of_sum hM rfl
    (smul_one_mem_naturalFamilies M a) fun g n h v => ⟨N, _,
      isPushforward_translationTerm_line hM c a h v, fun m hm => by
        rw [ha g _ (by omega), mul_zero, zero_mul, zero_smul], ?_⟩)
  rw [Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul, prod_range_eq_choose h, Nat.choose_symm_add]
  congr 1
  have := Nat.cast_ne_zero (R := ℂ).2 m.factorial_ne_zero
  field_simp

/-- **The term with two new points counts half**: for a family in type `(0, 5)` alone whose second
term on `M(0, 3)` has the integral `2`, the translate has the integral `1`. -/
theorem exists_isTranslation_half : ∃ (M : ModuliIntersectionData.{1}) (T : ℕ → ℂ)
    (Θ Θ' : M.ClassFamily ℂ), M.IsTranslation T Θ Θ' ∧ (∀ g n v, n ≠ 5 → Θ g n v = 0) ∧
      M.integral 0 5 (M.translationTerm T Θ 0 3 2 fun _ => 1) = 2 ∧
      M.integral 0 3 (Θ' 0 3 fun _ => 1) = 1 := by
  obtain ⟨M, hM⟩ := exists_moduliIntersectionData_isDeligneMumford
  let a : ℕ → ℕ → ℂ := fun _ n => if n = 5 then 1 else 0
  have h1 : M.integral 0 3 1 = 1 := (integralFacts_of_isDeligneMumford hM).integral_one
  refine ⟨M, _, _, _, (isTranslation_line_iff M hM 1 a 6 (fun g n hn => if_neg (by omega)) _).2
    fun g n _ v => rfl, fun g n v hn => by simp [a, hn], ?_, ?_⟩
  · have := isPushforward_translationTerm_line hM 1 a (g := 0) (n := 3)
      (by norm_num) (fun _ => 1) 2 1
    rw [map_one, mul_one, mul_one] at this
    rw [← this, map_smul, h1]
    norm_num [a, Finset.prod_range_succ]
  · rw [map_smul, h1]
    simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num

/-- **The binomial series.** On the Deligne–Mumford spaces the trivial theory `v₁ ⋯ v_n` of a line
has for `c ≠ 1` the translate `(1 - c)^(2 - 2g - n) v₁ ⋯ v_n` by `cz`, and for `c = 1` none. -/
theorem isTranslation_trivial_iff : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (c : ℂ) (Θ' : M.ClassFamily ℂ),
      M.IsTranslation (fun k => if k = 1 then c else 0) (fun _ _ v => (∏ i, v i) • 1) Θ' ↔
        c ≠ 1 ∧ ∀ g n, 2 < 2 * g + n → ∀ v,
          Θ' g n v = (((1 - c) ^ (2 * g + n - 2))⁻¹ * ∏ i, v i) • 1 := by
  intro M hM c Θ'
  have h1 := exists_isTranslation_functionals_iff hM (φ := fun _ : Unit => LinearMap.id)
    (e := fun _ => (1 : ℂ)) (a := fun _ _ => 1) (by simp) (by simp) c
  have h2 := isTranslation_functionals hM (fun _ : Unit => (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
    (fun _ _ => 1) c
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, LinearMap.id_apply,
    forall_const] at h1 h2
  exact ⟨fun h => ⟨h1.1 ⟨Θ', h⟩, (isTranslation_iff_eq M _ _ _ Θ' (h2 (h1.1 ⟨Θ', h⟩))).1 h⟩,
    fun ⟨hc, h⟩ => (isTranslation_iff_eq M _ _ _ Θ' (h2 hc)).2 h⟩

/-- **A linear translation scales the projectors**, as the source computes.  Let a theory have the
orthogonal projectors `P_i`, and let `ζ = ∑ ζ_i P_i`, where no `ζ_i` is `-1`.  The translate by
`-ζz` of its part of degree zero is that of a theory with the same pairing and the projectors
`(1 + ζ_i) P_i`. -/
theorem exists_isTranslation_projectors : ∀ (M : ModuliIntersectionData.{1})
    (F : UnitalCohFT M V) (r : ℕ) (P : Module.Basis (Fin r) ℂ V),
      (∀ i j, F.mul (P i) (P j) = if i = j then P i else 0) →
      ∀ ζ : Fin r → ℂ, (∀ i, 1 + ζ i ≠ 0) → ∃ F' : UnitalCohFT M V, F'.pairing = F.pairing ∧
        (∀ i j, F'.mul ((1 + ζ i) • P i) ((1 + ζ j) • P j) =
          if i = j then (1 + ζ i) • P i else 0) ∧
        M.IsTranslation (-fun k => if k = 1 then ∑ i, ζ i • P i else 0)
          (fun g n => ⇑(F.degreeZero.omega g n)) fun g n => ⇑(F'.degreeZero.omega g n) :=
  fun _ F _ P hP _ hζ => FurtherNotions.GiventalAction.exists_isTranslation_projectors F P hP hζ

section

open Polynomial

/-- The exponential of a nilpotent polynomial `∑ s_i t^(i+1) / (i+1)` has the recursion of an
exponential sequence. -/
theorem isExpSeq_coeff_exp {A : Type*} [CommRing A] [Algebra ℂ A] {s : ℕ → A} {x : A[X]}
    (h0 : x.coeff 0 = 0) (hx : ∀ i, (derivative x).coeff i = s i) {K : ℕ} (hK : x ^ K = 0) :
    IsExpSeq s fun m => (∑ k ∈ range K, (k.factorial : ℂ)⁻¹ • x ^ k).coeff m := by
  have e : ∑ k ∈ range K, (k.factorial : ℂ)⁻¹ • x ^ k =
      ∑ k ∈ range (K + 1), (k.factorial : ℂ)⁻¹ • x ^ k := by
    rw [Finset.sum_range_succ, hK, smul_zero, add_zero]
  have hd : derivative (∑ k ∈ range K, (k.factorial : ℂ)⁻¹ • x ^ k) =
      derivative x * ∑ k ∈ range K, (k.factorial : ℂ)⁻¹ • x ^ k := by
    conv_lhs => rw [e, Finset.sum_range_succ', map_add, map_sum]
    simp only [pow_zero, derivative_smul, derivative_one, smul_zero, add_zero, derivative_pow_succ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
    have : (C ((k : A) + 1) : A[X]) = ((k + 1 : ℕ) : ℂ) • 1 := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
      simp
    rw [this, Nat.factorial_succ, Nat.cast_mul, mul_inv, smul_one_mul, smul_mul_assoc, smul_smul,
      mul_comm (((k + 1 : ℕ) : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hk, mul_one, mul_smul_comm,
      mul_comm]
  refine ⟨?_, fun m => ?_⟩
  · rw [e, Finset.sum_range_succ']
    simp [pow_succ, mul_coeff_zero, h0]
  · have := congrArg (fun p => coeff p m) hd
    simp only [coeff_derivative, coeff_mul, hx] at this
    rw [← this, Nat.cast_smul_eq_nsmul ℂ, nsmul_eq_mul, mul_comm, Nat.cast_succ]

/-- An exponential sequence of central nilpotent elements `s_i` has the sum
`exp(∑ s_i / (i + 1))`. -/
theorem sum_eq_exp {R : Type*} [Ring R] [Algebra ℂ R] {s e : ℕ → R} (he : IsExpSeq s e)
    (hc : ∀ i x, Commute (s i) x) (hn : ∀ i, IsNilpotent (s i)) {N L K : ℕ}
    (hs : ∀ i, N ≤ i → s i = 0) (hL : ∀ m, L ≤ m → e m = 0)
    (hK : ∀ k, K ≤ k → (∑ i ∈ range N, ((i + 1 : ℕ) : ℂ)⁻¹ • s i) ^ k = 0) :
    ∑ m ∈ range L, e m =
      ∑ k ∈ range K, (k.factorial : ℂ)⁻¹ • (∑ i ∈ range N, ((i + 1 : ℕ) : ℂ)⁻¹ • s i) ^ k := by
  let s' : ℕ → Subalgebra.center ℂ R := fun i =>
    ⟨s i, Subalgebra.mem_center_iff.2 fun x => (hc i x).eq.symm⟩
  let x : (Subalgebra.center ℂ R)[X] :=
    ∑ i ∈ range N, monomial (i + 1) (((i + 1 : ℕ) : ℂ)⁻¹ • s' i)
  have hx0 : x.coeff 0 = 0 := by simp [x, coeff_monomial]
  have hx : ∀ i, (derivative x).coeff i = s' i := fun i => by
    have hi : ((i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.succ_ne_zero
    have h : x.coeff (i + 1) = ((i + 1 : ℕ) : ℂ)⁻¹ • s' i := by
      simp only [x, finsetSum_coeff, coeff_monomial, Nat.add_right_cancel_iff,
        Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with h
      · rfl
      · rw [show s' i = 0 from Subtype.ext (hs i (not_lt.1 h)), smul_zero]
    rw [coeff_derivative, h, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_inv_smul₀ hi]
  obtain ⟨K', hK'⟩ : IsNilpotent x := isNilpotent_sum fun i _ => isNilpotent_monomial_iff.2 <| by
    obtain ⟨k, hk⟩ := hn i
    exact ⟨k, by rw [_root_.smul_pow, show s' i ^ k = 0 from Subtype.ext hk, smul_zero]⟩
  set E := ∑ k ∈ range K', (k.factorial : ℂ)⁻¹ • x ^ k with hE
  have h2 : e = fun m => (E.coeff m : R) :=
    he.unique ((isExpSeq_coeff_exp hx0 hx hK').map (Subalgebra.center ℂ R).val)
  have h3 : ∑ m ∈ range L, e m = (E.eval 1 : Subalgebra.center ℂ R) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left E.natDegree L)),
      ← Finset.eventually_constant_sum hL ((le_max_right E.natDegree L).trans (Nat.le_succ _)), h2]
    simp
  have hy : ((x.eval 1 : Subalgebra.center ℂ R) : R) =
      ∑ i ∈ range N, ((i + 1 : ℕ) : ℂ)⁻¹ • s i := by
    simp [x, s', eval_finsetSum]
  have h4 : ((E.eval 1 : Subalgebra.center ℂ R) : R) = ∑ k ∈ range K', (k.factorial : ℂ)⁻¹ •
      (∑ i ∈ range N, ((i + 1 : ℕ) : ℂ)⁻¹ • s i) ^ k := by
    simp only [hE, eval_finsetSum, Polynomial.eval_smul, eval_pow, ← hy]
    simp
  have h5 : ∀ k, K' ≤ k → (∑ i ∈ range N, ((i + 1 : ℕ) : ℂ)⁻¹ • s i) ^ k = 0 := fun k hk => by
    rw [← hy, ← SubmonoidClass.coe_pow, ← eval_pow, pow_eq_zero_of_le hk hK', eval_zero,
      ZeroMemClass.coe_zero]
  rw [h3, h4, ← Finset.eventually_constant_sum (fun k hk => by rw [h5 k hk, smul_zero])
    (le_max_left K' K), Finset.eventually_constant_sum (fun k hk => by rw [hK k hk, smul_zero])
    (le_max_right K' K)]

end

/-- The coefficients of `-log (1 + f)` for a series `f` without a constant term. -/
theorem neg_coeff_logOf {f : PowerSeries ℂ} (hf : PowerSeries.constantCoeff f = 0) {j L : ℕ}
    (hj : j < L) : -PowerSeries.coeff j (PowerSeries.logOf (1 + f)) =
      ∑ i ∈ range L, ((i + 1 : ℕ) : ℂ)⁻¹ * PowerSeries.coeff j ((-f) ^ (i + 1)) := by
  have h0 : ∀ d, L ≤ d → PowerSeries.coeff j (f ^ d) = 0 := fun d hd =>
    PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 hf) d) j (by omega)
  rw [PowerSeries.logOf_eq, add_sub_cancel_left,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hf),
    finsum_eq_sum_of_support_subset (s := range (L + 1)) _ (fun d hd => ?_),
    Finset.sum_range_succ']
  · simp only [PowerSeries.coeff_log, Nat.succ_ne_zero, if_false, if_true, zero_smul, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ((-1 : PowerSeries ℂ) ^ (i + 1)) = PowerSeries.C ((-1 : ℂ) ^ (i + 1)) := by simp
    rw [neg_pow f, e, PowerSeries.coeff_C_mul]
    simp [pow_succ]
    ring
  · by_contra h
    exact hd (by simp only [h0 d (by simp at h; omega), smul_zero])

/-- Powers of a class without parts of low degree. -/
theorem isDegreeGE_pow {X : Type 1} [TopologicalSpace X] {q : ℕ} {x : ComplexCohomology X}
    (hx : IsDegreeGE q x) : ∀ k, IsDegreeGE (k * q) (x ^ k)
  | 0 => fun p hp => by omega
  | k + 1 => by
    rw [pow_succ, add_mul, one_mul]
    exact (isDegreeGE_pow hx k).mul hx

/-- The classes `κ` in the lemmas are those of the data. -/
theorem kappaPoly_eq_sum {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford) {g n : ℕ}
    (h : 2 < 2 * g + n) (p : Polynomial ℂ) :
    kappaPoly M g n p = ∑ j ∈ range (3 * g + n - 2), p.coeff j • M.kappa h j := by
  have H := intersectionFacts_of_isDeligneMumford hM
  have hκ (j : ℕ) : kappaClass M j g n = M.kappa h j :=
    (eq_kappaClass M h (fun _ => eq_zero_of_integral_mul hM h)
      ((ModuliIntersectionData.Sanity.isPushforward_iff_eq_kappa M hM g n h j _).2 rfl)).symm
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.coeff_add, add_smul, sum_add_distrib]
  | monomial k t =>
    simp only [kappaPoly_monomial, Polynomial.coeff_monomial, ite_smul, zero_smul, sum_ite_eq,
      mem_range, hκ]
    split_ifs with hk
    · rfl
    · rw [← hκ, H.eq_zero_of_isPureDegree h (isPureDegree_kappaClass H.toIntegralFacts
        H.eq_zero_of_integral_mul k g n) (by omega), smul_zero]

/-- The class `exp(-∑ l_j κ_j)` on `M(g, n)`, where `l_j` are the coefficients of the logarithm of
the series `f` with constant term `1`.  Both sums are taken up to the dimension. -/
def expKappa (M : ModuliIntersectionData.{1}) {g n : ℕ} (h : 2 < 2 * g + n) (f : PowerSeries ℂ) :
    ComplexCohomology (M.space g n) :=
  ∑ k ∈ range (3 * g + n - 2), (k.factorial : ℂ)⁻¹ •
    (-∑ j ∈ range (3 * g + n - 2), PowerSeries.coeff j (PowerSeries.logOf f) • M.kappa h j) ^ k

/-- The push-forwards of equal factors are the exponential of the classes `κ`. -/
theorem sum_kappaSeries_eq_exp {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    {g n : ℕ} (h : 2 < 2 * g + n) {f : PowerSeries ℂ} (hf : PowerSeries.constantCoeff f = 0)
    {N : ℕ} (hN : 3 * g + n - 2 ≤ N) :
    ∑ m ∈ range (3 * g + n - 2), kappaSeries M g n (PowerSeries.trunc N (-f)) m =
      expKappa M h (1 + f) := by
  have H := intersectionFacts_of_isDeligneMumford hM
  have K := kappaFacts_of_isDeligneMumford hM (psiGluingFacts_of_isDeligneMumford hM)
    (forgetFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM)
  set D := 3 * g + n - 2 with hD
  set w := PowerSeries.trunc N (-f) with hw
  have hX : Polynomial.X ∣ w := by
    rw [Polynomial.X_dvd_iff, PowerSeries.coeff_trunc]
    simp [hf]
  have hs (i : ℕ) : IsDegreeGE (2 * (i + 1)) (kappaPoly M g n (w ^ (i + 1))) := by
    obtain ⟨u, hu⟩ := hX
    rw [hu, mul_pow]
    exact isDegreeGE_kappaPoly_X_pow_mul H _ _
  have hsum : ∑ i ∈ range D, ((i + 1 : ℕ) : ℂ)⁻¹ • kappaPoly M g n (w ^ (i + 1)) =
      -∑ j ∈ range D, PowerSeries.coeff j (PowerSeries.logOf (1 + f)) • M.kappa h j := by
    simp only [kappaPoly_eq_sum hM h, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib,
      ← neg_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_smul, neg_coeff_logOf hf (mem_range.1 hj)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have h1 := congrArg (fun p => Polynomial.coeff p j) (PowerSeries.trunc_trunc_pow (-f) N (i + 1))
    simp only [PowerSeries.coeff_trunc, if_pos ((mem_range.1 hj).trans_le hN), ← hw] at h1
    rw [← h1, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  have hdeg : IsDegreeGE 2 (∑ i ∈ range D, ((i + 1 : ℕ) : ℂ)⁻¹ • kappaPoly M g n (w ^ (i + 1))) :=
    IsDegreeGE.sum fun i _ => ((hs i).mono (by omega)).smul _
  rw [expKappa, ← hD, ← hsum]
  refine sum_eq_exp (isExpSeq_kappaSeries (K.commute g n) w) (fun i => K.commute g n _)
    (fun i => ⟨D, ?_⟩) (fun i hi => ?_) (fun m hm => ?_) fun k hk => ?_
  · exact H.eq_zero_of_isDegreeGE h (isDegreeGE_pow (hs i) D) (by
      have : D * 2 ≤ D * (2 * (i + 1)) := Nat.mul_le_mul_left D (by omega)
      omega)
  · exact H.eq_zero_of_isDegreeGE h (hs i) (by omega)
  · exact H.eq_zero_of_isDegreeGE h (isDegreeGE_kappaSeries H K hX m) (by omega)
  · exact H.eq_zero_of_isDegreeGE h (isDegreeGE_pow hdeg k) (by omega)

/-- **The translates of a semisimple theory of degree zero**, as the source computes them.  Let
`P_i` be the orthogonal projectors, `θ_i` their lengths, `ζ^i(z)` the coordinates of `ζ(z)` and
`c_i = 1 + ζ^i_1`.  There is a translate by `-ζ` when no `c_i` is zero.  At `(g, n)` it is the sum
of the classes `θ_i^(1-g) c_i^(2-2g-n) exp(-∑_{j>0} l_j κ_j)`, where `∑ l_j z^j` is the logarithm of
`(1 + ζ^i(z)/z) / c_i`, times the `i`-th coordinates of the vectors. -/
theorem isTranslation_degreeZero_iff : ∀ (M : ModuliIntersectionData.{1}) (F : UnitalCohFT M V)
    (r : ℕ) (P : Module.Basis (Fin r) ℂ V),
      (∀ i j, F.mul (P i) (P j) = if i = j then P i else 0) →
    ∀ (ζ : ℕ → V) (Θ' : M.ClassFamily V), ζ 0 = 0 →
      (M.IsTranslation (-ζ) (fun g n => ⇑(F.degreeZero.omega g n)) Θ' ↔
        (∀ i, 1 + P.coord i (ζ 1) ≠ 0) ∧ ∀ g n (h : 2 < 2 * g + n) (v : Fin n → V),
          Θ' g n v = ∑ i, (F.pairing (P i) (P i) ^ (1 - (g : ℤ)) *
            ((1 + P.coord i (ζ 1)) ^ (2 * g + n - 2))⁻¹ * ∏ j, P.coord i (v j)) •
              expKappa M h (PowerSeries.C (1 + P.coord i (ζ 1))⁻¹ *
                (1 + PowerSeries.mk fun k => P.coord i (ζ (k + 1))))) := by
  intro M F r P hP ζ Θ' h0
  let c (i : Fin r) : ℂ := 1 + P.coord i (ζ 1)
  have hiff : _ ↔ ∀ i, c i ≠ 0 := exists_isTranslation_degreeZero_iff F P hP h0
  let W (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V) : ComplexCohomology (M.space g n) :=
    ∑ i, (F.pairing (P i) (P i) ^ (1 - (g : ℤ)) * (c i ^ (2 * g + n - 2))⁻¹ *
      ∏ j, P.coord i (v j)) • expKappa M h
        (PowerSeries.C (c i)⁻¹ * (1 + PowerSeries.mk fun k => P.coord i (ζ (k + 1))))
  have key (Θ' : M.ClassFamily V)
      (hT : M.IsTranslation (-ζ) (fun g n => ⇑(F.degreeZero.omega g n)) Θ') (g n : ℕ)
      (h : 2 < 2 * g + n) (v : Fin n → V) : Θ' g n v = W g n h v := by
    have hc := hiff.1 ⟨Θ', hT⟩
    have hM := F.isDeligneMumford
    have H := intersectionFacts_of_isDeligneMumford hM
    have K := kappaFacts_of_isDeligneMumford hM (psiGluingFacts_of_isDeligneMumford hM)
      (forgetFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM)
    have := H.pathConnectedSpace_zero_three
    obtain ⟨F', hF, hP', hS⟩ := FurtherNotions.GiventalAction.exists_isTranslation_projectors F P hP hc
    let S : ℕ → V := fun k => if k = 1 then ∑ i, P.coord i (ζ 1) • P i else 0
    have hS1 : S 1 = ζ 1 := P.sum_repr _
    let P' := P.isUnitSMul fun i => (hc i).isUnit
    have hP'' : ∀ i, P' i = c i • P i := P.isUnitSMul_apply _
    have hT2 : ∀ k < 2, (-(ζ - S)) k = 0 := fun k hk => by
      interval_cases k <;> simp [S, h0]
    have h1 := (isTranslation_add_iff hT2 hS Θ').2 (by
      rw [neg_sub, ← sub_eq_neg_add, sub_sub_cancel_left]
      exact hT)
    let f := frameOfProjectors F' P' fun i j => by simp only [hP'', c, hP']
    rw [translation_eq f H K hT2 h1 h le_rfl v, translationValue]
    refine Finset.sum_congr rfl fun (i : Fin r) _ => ?_
    have hr : ∀ u, P'.coord i u = (c i)⁻¹ * P.coord i u := fun u => by
      rw [eq_inv_mul_iff_mul_eq₀ (hc i)]
      conv_rhs => rw [← P'.sum_repr u]
      simp [hP'', Finsupp.single_apply, mul_comm]
    set L : PowerSeries ℂ :=
      PowerSeries.C (c i)⁻¹ * (1 + PowerSeries.mk fun k => P.coord i (ζ (k + 1))) with hL
    have hL0 : PowerSeries.coeff 0 L = 1 := by
      rw [hL, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_zero_one]
      exact inv_mul_cancel₀ (hc i)
    have hp : translationPoly f (-(ζ - S)) (2 * (3 * g + n)) i =
        PowerSeries.trunc (2 * (3 * g + n)) (-(L - 1)) := by
      ext k
      simp only [translationPoly, PowerSeries.coeff_trunc, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial, sum_ite_eq', mem_range]
      refine ite_congr rfl (fun _ => (hr _).trans ?_) fun _ => rfl
      rcases k with _ | k
      · rw [map_neg (PowerSeries.coeff 0), map_sub, hL0, PowerSeries.coeff_zero_one, sub_self,
          neg_zero, show (-(ζ - S)) (0 + 1) = 0 by simp [hS1], map_zero, mul_zero]
      · rw [map_neg (PowerSeries.coeff (k + 1)), map_sub, hL, PowerSeries.coeff_C_mul, map_add]
        simp [PowerSeries.coeff_one, S]
    rw [hp, sum_kappaSeries_eq_exp hM h (by simpa [sub_eq_zero] using hL0) (by omega),
      add_sub_cancel]
    congr 1
    change F'.pairing (P' i) (P' i) ^ (1 - (g : ℤ)) * ∏ j, P'.coord i (v j) = _
    have hw : (c i * c i) ^ (1 - (g : ℤ)) * (c i)⁻¹ ^ n = (c i ^ (2 * g + n - 2))⁻¹ := by
      rw [← sq, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, inv_zpow, ← zpow_neg,
        ← zpow_neg, ← zpow_add₀ (hc i), Nat.cast_sub (by omega)]
      congr 1
      push_cast
      ring
    simp only [hF, hP'', hr, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, mul_zpow,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hw]
    ring
  refine ⟨fun hT => ⟨hiff.1 ⟨Θ', hT⟩, key Θ' hT⟩, fun ⟨hc, h⟩ => ?_⟩
  obtain ⟨Θ'', hΘ⟩ := hiff.2 hc
  exact isTranslation_congr (fun _ _ _ => rfl) (fun g n hs => funext fun v =>
    (key Θ'' hΘ g n hs v).trans (h g n hs v).symm) hΘ

/-- **The action is an operation.** On the Deligne–Mumford spaces a multilinear family has under
every `R`-matrix exactly one image in the stable types. -/
theorem existsUnique_isRMatrixAction : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (hη : η.Nondegenerate) (R : RMatrix η) (Θ : M.ClassFamily V),
      (∀ g n, 2 < 2 * g + n → ∃ W : MultilinearMap ℂ (fun _ : Fin n => V)
        (ComplexCohomology (M.space g n)), ∀ x, Θ g n x = W x) →
      ∃ Ω : M.ClassFamily V, ∀ Ω', M.IsRMatrixAction hη R Θ Ω' ↔
        ∀ g n, 2 < 2 * g + n → ∀ v, Ω' g n v = Ω g n v := by
  intro M hM hη R Θ hΘ
  classical
  have hex : ∀ g n (_ : 2 < 2 * g + n) (v : Fin n → V), ∃ β : StableGraph g n →
      ComplexCohomology (M.space g n), ∀ Γ, IsPushforward (M.glueGraph Γ)
        (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
        (M.graphTerm hη R (Module.finBasis ℂ V) Θ Γ v) (β Γ) := fun g n h v => by
    choose β hβ using fun Γ : StableGraph g n => exists_isPushforward_space hM h (M.glueGraph Γ)
      (M.productIntegral Γ.genus Γ.valence) (M.graphTerm hη R (Module.finBasis ℂ V) Θ Γ v)
    exact ⟨β, hβ⟩
  choose β hβ using hex
  refine ⟨fun g n v => if h : 2 < 2 * g + n then
    ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • β g n h v Γ else 0, fun Ω' => ?_⟩
  rw [isRMatrixAction_iff_of_multilinear M hη R Θ Ω' hΘ _ (Module.finBasis ℂ V)]
  refine ⟨fun h g n hs v => ?_, fun h g n hs v => ⟨β g n hs v, hβ g n hs v, ?_⟩⟩
  · obtain ⟨β', hβ', e⟩ := h g n hs v
    simp only [dif_pos hs, e]
    exact Finset.sum_congr rfl fun Γ _ => congrArg _
      (IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM hs) (hβ' Γ) (hβ g n hs v Γ))
  · simp only [h g n hs v, dif_pos hs]

/-- **Law.** On the Deligne–Mumford spaces the identity `R`-matrix sends every multilinear family
to itself, and to nothing else. -/
theorem isRMatrixAction_idMatrix_iff : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (hη : η.Nondegenerate) (Θ Ω : M.ClassFamily V),
      (∀ g n, 2 < 2 * g + n → ∃ W : MultilinearMap ℂ (fun _ : Fin n => V)
        (ComplexCohomology (M.space g n)), ∀ x, Θ g n x = W x) →
      (M.IsRMatrixAction hη (idMatrix η) Θ Ω ↔ ∀ g n, 2 < 2 * g + n → ∀ v, Ω g n v = Θ g n v) := by
  classical
  intro M hM hη Θ Ω hΘ
  have H := intersectionFacts_of_isDeligneMumford hM
  have key : ∀ (g n : ℕ) (_ : 2 < 2 * g + n) (v : Fin n → V)
      (β : StableGraph g n → ComplexCohomology (M.space g n)),
      (∀ Γ, IsPushforward (M.glueGraph Γ) (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
        (M.graphTerm hη (idMatrix η) (Module.finBasis ℂ V) Θ Γ v) (β Γ)) →
      ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • β Γ = Θ g n v := by
    intro g n h v β hβ
    rw [Finset.sum_eq_single (smoothGraph g n h) (fun Γ _ hne => ?_)
      fun h' => absurd (Finset.mem_univ _) h']
    · have hw : (smoothGraph g n h).weight = 1 := by simp [StableGraph.weight, smoothGraph]
      rw [hw, Rat.cast_one, one_smul, H.eq_of_isPushforward_smoothGraph h v (hβ _),
        Fintype.sum_eq_single (fun _ => ⟨0, by omega⟩)]
      · simp [invCoeff_idMatrix, psiProduct]
      · intro k hk
        obtain ⟨a, ha⟩ := Function.ne_iff.1 hk
        obtain ⟨W, hW⟩ := hΘ g n h
        rw [hW, W.map_coord_zero a, zero_mul]
        rw [invCoeff_idMatrix, if_neg fun h0 => ha (Fin.ext h0), LinearMap.zero_apply]
    · have hE : Γ.numEdges ≠ 0 := fun hE => hne (eq_smoothGraph h Γ hE)
      rw [eq_zero_of_integral_mul hM h (x := β Γ) fun γ => ?_, smul_zero]
      rw [hβ Γ γ, graphTerm, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_,
        zero_mul, map_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin Γ.numEdges)), zero_smul]
      simp [edgeCoeff_idMatrix]
  rw [isRMatrixAction_iff_of_multilinear M hη _ Θ Ω hΘ _ (Module.finBasis ℂ V)]
  refine ⟨fun hΩ g n h v => ?_, fun hΩ g n h v => ?_⟩
  · obtain ⟨β, hβ, e⟩ := hΩ g n h v
    rw [e, key g n h v β hβ]
  · choose β hβ using fun Γ : StableGraph g n => exists_isPushforward_space hM h (M.glueGraph Γ)
      (M.productIntegral Γ.genus Γ.valence)
      (M.graphTerm hη (idMatrix η) (Module.finBasis ℂ V) Θ Γ v)
    exact ⟨β, hβ, (hΩ g n h v).trans (key g n h v β hβ).symm⟩

/-- **The action keeps the vertex of `M(0, 3)`**: the trivial `R`-matrix does not send a family
concentrated in type `(0, 3)` to zero. -/
theorem exists_not_isRMatrixAction_delta : ∃ (M : ModuliIntersectionData.{1})
    (η : LinearMap.BilinForm ℂ ℂ) (hη : η.Nondegenerate) (R : RMatrix η) (Θ : M.ClassFamily ℂ),
    M.IsDeligneMumford ∧ R.series = 1 ∧ (∀ g n v, (g ≠ 0 ∨ n ≠ 3) → Θ g n v = 0) ∧
      ¬ M.IsRMatrixAction hη R Θ fun _ _ _ => 0 := by
  obtain ⟨M, hM⟩ := exists_moduliIntersectionData_isDeligneMumford
  refine ⟨M, _, mul_nondegenerate, idMatrix _,
    fun g n v => if g = 0 ∧ n = 3 then (∏ i, v i) • 1 else 0, hM, rfl,
    fun g n v h => if_neg (by omega), fun h => ?_⟩
  have h1 := (isRMatrixAction_idMatrix_iff M hM mul_nondegenerate _ _ fun g n _ => ?_).1 h 0 3
    (by norm_num) fun _ => 1
  · have h2 := congrArg (M.integral 0 3) h1
    simp [(integralFacts_of_isDeligneMumford hM).integral_one] at h2
  · by_cases hgn : g = 0 ∧ n = 3
    · exact ⟨(MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).smulRight 1, fun x => by simp [hgn]⟩
    · exact ⟨0, fun x => by simp [hgn]⟩

/-- **The loop.** Over `M(1, 1)` the image has, besides the smooth curves with `R⁻¹(ψ)` on the leg,
half the loop, with the constant term of the edge series at the node. -/
theorem isRMatrixAction_one_one : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (hη : η.Nondegenerate) (R : RMatrix η) (Θ Ω : M.ClassFamily V), M.IsRMatrixAction hη R Θ Ω →
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℂ V) (u : V), M.integral 1 1 (Ω 1 1 ![u]) =
      M.integral 1 1 (Θ 1 1 ![u] + Θ 1 1 ![R.invCoeff 1 u] * M.psiClass 0) +
      1 / 2 * ∑ i, ∑ j, (b.tensorProduct b).repr (R.edgeCoeff hη 0 0) (i, j) *
        M.integral 0 3 (Θ 0 3 ![u, b i, b j]) :=
  fun _ hM _ _ _ _ h _ b u => FurtherTheory.NodeValue.integral_one_one hM h b u

/-- **The source's variation at the separating divisors.** Over `M(0, 4)` the image has, besides
the smooth curves with `R⁻¹(ψ)` on the legs, each of the three divisors once, with the constant
term of the edge series at the node. -/
theorem isRMatrixAction_zero_four : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (hη : η.Nondegenerate), η.IsSymm → ∀ (R : RMatrix η) (Θ Ω : M.ClassFamily V),
    M.IsRMatrixAction hη R Θ Ω → ∀ (r : ℕ) (b : Module.Basis (Fin r) ℂ V) (v : Fin 4 → V),
    M.integral 0 4 (Ω 0 4 v) =
      M.integral 0 4 (∑ k : Fin 4 → Fin 2, Θ 0 4 (fun a => R.invCoeff (k a) (v a)) *
        (List.ofFn fun a => M.psiClass a ^ (k a : ℕ)).prod) +
      ∑ i, ∑ j, (b.tensorProduct b).repr (R.edgeCoeff hη 0 0) (i, j) *
        (M.integral 0 3 (Θ 0 3 ![v 0, v 1, b i]) * M.integral 0 3 (Θ 0 3 ![v 2, v 3, b j]) +
          M.integral 0 3 (Θ 0 3 ![v 0, v 2, b i]) * M.integral 0 3 (Θ 0 3 ![v 1, v 3, b j]) +
          M.integral 0 3 (Θ 0 3 ![v 0, v 3, b i]) * M.integral 0 3 (Θ 0 3 ![v 1, v 2, b j])) :=
  fun _ hM _ hs _ _ _ h _ b v => FurtherTheory.NodeValue.integral_zero_four hM hs h b v

/-- For `exp z` the constant term of the edge series is `1 ⊗ 1`. -/
theorem edgeCoeff_expMatrix :
    expMatrix.edgeCoeff mul_nondegenerate 0 0 = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
  have := lid_map_edgeCoeff_zero_right mul_nondegenerate ⟨fun a b => mul_comm a b⟩ expMatrix 0 1
  rw [show (LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ) 1 = LinearMap.id from
    LinearMap.ext fun x => one_mul x, TensorProduct.map_id] at this
  refine (TensorProduct.lid ℂ ℂ).injective (this.trans ?_)
  simp [expMatrix]

/-- Example. **The image of the trivial theory under `exp z`** has over `M(0, 4)` the integral
`3 - 4 = -1`: the three divisors, and `-ψ` on the four legs. -/
theorem integral_isRMatrixAction_expMatrix : ∀ (M : ModuliIntersectionData.{1}),
    M.IsDeligneMumford → ∀ Ω : M.ClassFamily ℂ,
      M.IsRMatrixAction mul_nondegenerate expMatrix (fun _ _ v => (∏ i, v i) • 1) Ω →
      M.integral 0 4 (Ω 0 4 fun _ => 1) = -1 := by
  intro M hM Ω h
  have H := (integralFacts_of_isDeligneMumford hM).integral_one
  have hψ : ∀ i j : Fin 4, M.psiClass (g := 0) i * M.psiClass j = 0 := fun i j =>
    eq_zero_of_isPureDegree_gt hM (by norm_num)
      (IsPureDegree.mul (⟨M.psi i, rfl⟩ : IsPureDegree 2 _) ⟨M.psi j, rfl⟩) (by norm_num)
  have h1 : ∀ k : Fin 4 → Fin 2, (∏ i, expMatrix.invCoeff (k i) 1) •
      (1 : ComplexCohomology (M.space 0 4)) * (List.ofFn fun i => M.psiClass i ^ (k i : ℕ)).prod =
      (∏ i, expMatrix.invCoeff (k i) 1) • (List.ofFn fun i => M.psiClass i ^ (k i : ℕ)).prod :=
    fun k => by rw [smul_mul_assoc, one_mul]
  rw [isRMatrixAction_zero_four M hM _ ⟨fun a b => mul_comm a b⟩ _ _ Ω h _
    (Module.Basis.singleton (Fin 1) ℂ)]
  simp only [h1, sum_smul_prod_pow (fun k => expMatrix.invCoeff k 1), edgeCoeff_expMatrix]
  simp [mul_add, add_mul, hψ, integral_psiClass_zero_four hM, invCoeff_expMatrix, H,
    PowerSeries.evalNegHom, Fin.prod_univ_three,
    integral_eq_zero_of_ne hM (g := 0) (n := 4) (by norm_num) 0 (by norm_num) 1 isPureDegree_one]
  norm_num

/-- Example. **Over `M(1, 1)`** the image of the trivial theory under an `R`-matrix of a line with
`R₁ = 1` has the integral `1/2 - ∫ψ`: half the loop, and `-ψ` on the leg. -/
theorem exists_isRMatrixAction_integral_one_one : ∃ (M : ModuliIntersectionData.{1})
    (hη : (LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ).Nondegenerate)
    (R : RMatrix (LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ)) (Ω : M.ClassFamily ℂ),
    M.IsDeligneMumford ∧ PowerSeries.coeff 1 R.series = 1 ∧
      M.IsRMatrixAction hη R (fun _ _ v => (∏ i, v i) • 1) Ω ∧
      M.integral 1 1 (Ω 1 1 fun _ => 1) = 1 / 2 - M.integral 1 1 (M.psiClass 0) := by
  obtain ⟨M, hM⟩ := exists_moduliIntersectionData_isDeligneMumford
  obtain ⟨Ω, hΩ⟩ := existsUnique_isRMatrixAction M hM mul_nondegenerate expMatrix
    (fun _ _ v => (∏ i, v i) • 1)
    fun g n _ => ⟨(MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).smulRight 1, fun x => by simp⟩
  have h := (hΩ Ω).2 fun _ _ _ _ => rfl
  have hc : (fun _ : Fin 1 => (1 : ℂ)) = ![1] := (Matrix.vec_single_eq_const _).symm
  refine ⟨M, mul_nondegenerate, expMatrix, Ω, hM, by simp [expMatrix], h, ?_⟩
  rw [hc, isRMatrixAction_one_one M hM _ _ _ Ω h _ (Module.Basis.singleton (Fin 1) ℂ),
    edgeCoeff_expMatrix]
  simp [invCoeff_expMatrix, (integralFacts_of_isDeligneMumford hM).integral_one,
    PowerSeries.evalNegHom, Fin.prod_univ_three,
    integral_eq_zero_of_ne hM (g := 1) (n := 1) (by norm_num) 0 (by norm_num) 1 isPureDegree_one]
  ring

/-- For `exp z` the term of degree three is `-1/2`; with `R⁻¹(-z)` it would be `+1/2`. -/
theorem translationCoeff_expMatrix_three :
    expMatrix.translationCoeff 1 3 = -(1 / 2) := by
  simp [RMatrix.translationCoeff, invCoeff_expMatrix, PowerSeries.evalNegHom]

/-- `R⁻¹(-z)1` does not satisfy the equation `R(z)(1 - T/z) = 1` of the flat identity. -/
theorem not_sum_coeff_invCoeff_neg :
    ¬ ∀ k, ∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 expMatrix.series
      ((-1 : ℂ) ^ p.2 • expMatrix.invCoeff p.2 1) = if k = 0 then 1 else 0 := by
  intro h
  have := h 1
  rw [Finset.Nat.antidiagonal_succ] at this
  simp only [invCoeff_expMatrix] at this
  simp [expMatrix, PowerSeries.evalNegHom] at this

end GiventalAction.Sanity

end
