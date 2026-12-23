/-
Tests for the value of the Hennings invariant on a presentation by a bottom tangle.
-/
import Canon.Diagram.BottomClosure.Sanity
import Canon.Hennings.BottomTangle
import Canon.Hopf.LMinus
import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Diagram.ClosureUnlink
import Canon.Lemmas.Hennings.BottomTangle
import Canon.Lemmas.Hennings.CyclicThree
import Canon.Lemmas.Hennings.Examples
import Canon.Lemmas.Hennings.TwistFormValue
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.DualBraidedIntegral
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.KleinFour
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.TwistForm
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Lemmas.Hopf.UniversalInvariantMoves
import Canon.Lemmas.Kirby.ClosureSurgery
import Canon.Lemmas.Kirby.SurgeryDeterminant
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Kirby.SurgeryUnknot
import Mathlib.LinearAlgebra.Matrix.Notation
import Canon.Lemmas.Links3.Diagram.ClosureLinkingMatrix

/-!
# Tests for the Hennings invariant on bottom tangles

* integer powers: `Hennings.zpowInverse` agrees with Mathlib's integer powers of units;
* the empty presentation gives `1`; with all added framings `0` the value is the formula of the
  source for the tangle itself;
* one component: the unknot with framing `0` gives `λ(1)`, with framing `±1` it gives `1` when the
  normalising scalar is invertible, with framing `2` it gives `λ(v⁻²) / λ(v⁻¹)`; an arc with a
  positive or a negative curl and added framing `m` gives the same value as the trivial arc with
  framing `m + 1` or `m - 1`, the two being presentations of the same framed knot;
* two unknotted unlinked components: the value is the product of the values of the components;
* the clasp with framings `0`, whose closure is the Hopf link: one positive and one negative
  eigenvalue;
* with the two normalised forms `λ(v⁻¹)⁻¹ λ(v⁻¹ ·)` and `λ(v)⁻¹ λ(v ·)` the number attached to
  two forms by `Hopf.twistFormInvariant` is this value, when the linking matrix vanishes;
* the bare formula, outside the domain of the sources: explicit values for `A = k = ℚ`,
  `R = 1 ⊗ 1`, `v = 2`, `λ = id`, where `2` is no ribbon element, which fix the exponents;
* the normalisation of the integral: replacing `λ` by `c λ` multiplies the value by `c` to the
  nullity of the linking matrix, and changes nothing for integral homology spheres;
* the quantum double of the group of order two, a factorizable ribbon Hopf algebra with an
  integral as in the sources: the unknot with framing `m ≠ 0` has value `2` for even `m` and
  `1` for odd `m`, the Hopf link with framings `0` has value `1`;
* the group algebra of the group of order two with the ribbon element `g`, where `λ(g) = 0`
  and the hypothesis of the sources fails;
* the group algebra of the group of order three, where `λ(v) ≠ λ(v⁻¹)`: the unknot with framing
  `±1` has the value `1` of the 3-sphere, and the lens space `L(3, 1)` and its mirror image have
  different values;
* every factorizable ribbon Hopf algebra of finite dimension over a field, with a non-zero left
  integral: the Hopf link with framings `m` and `0`, a presentation of the 3-sphere for every
  integer `m`, has the value `1`; with the full twist forms given by a clasp form, the number
  `Hopf.twistFormInvariant` of a bottom tangle with zero linking matrix and signs is the value
  of the same presentation;
* the Hopf link with framings `0`: linking matrix, inertia, integrals `¼` and invariant `1` of
  the 3-sphere, so the signs counted on the framings alone give another number; two unlinked
  unknots with framings `0` do not present the 3-sphere;
* the clasp with both crossings changed and framings `0` closes to the Hopf link of two great
  circles and presents the 3-sphere; for the double of the group of order two it gives the value
  `1` only because the linking off the diagonal enters both the R-matrix term and the signature;
* `Hennings.IsBottomTangleInvariant`: every presentation gives an invariant, by formula (12–3),
  and every invariant is given by one; the 3-sphere has `1`; for the ground field, and whenever
  `R = 1 ⊗ 1`, `v = 1`, `λ(1) = 1`, every presented manifold has exactly the invariant `1`; lens
  spaces have the values of the examples, which tell `L(3, 1)` from its mirror image; the trivial
  tangle with framing `4` presents `-L(4, 1)` and not `L(4, 1)`; there is no
  invariant when `v` is no ribbon element, when `λ` is no integral, when
  `λ(v)` is not invertible and when the manifold is not compact, connected and of dimension 3;
* around the source's proposition: for an ad-invariant form a left integral is the same as a
  two-sided integral for the braided coproduct.
-/

namespace Hennings.BottomTangleSanity

open TensorProduct Diagram.Sliced BottomWord

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### Integer powers -/

/-- Link with Mathlib. On a unit `u`, the power `zpowInverse u m` is the integer power `u ^ m`
of the group of units. -/
theorem zpowInverse_units (u : Aˣ) (m : ℤ) : zpowInverse (u : A) m = ((u ^ m : Aˣ) : A) := by
  cases m with
  | ofNat a =>
    show (u : A) ^ a = _
    simp
  | negSucc a =>
    show Ring.inverse (u : A) ^ (a + 1) = _
    rw [Ring.inverse_unit, zpow_negSucc]
    simp

/-- Value. Negative exponents: `v ^ (-2) = v⁻¹ * v⁻¹`, with `v⁻¹` the `Ring.inverse`. -/
theorem zpowInverse_neg_two (v : A) : zpowInverse v (-2) = Ring.inverse v * Ring.inverse v := by
  show Ring.inverse v ^ (1 + 1) = _
  rw [pow_succ, pow_one]

/-! ### General values -/

/-- Value. The empty presentation, of the 3-sphere, has value `1`. -/
theorem surgeryValue_nil (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k) (f : Fin 0 → ℤ) :
    surgeryValue k R v lam [] f = 1 := by
  have h : Hopf.universalInvariant k R v [] 0 = 1 := Hopf.universalInvariant_nil R v
  rw [surgeryValue_of_linkingMatrix_eq_zero R v lam (Subsingleton.elim _ _), h, mul_one,
    Hopf.piTensorForm_tprod]
  simp

/-- The source's formula. When no framing is added, the value is
`λ(v⁻¹)^(-σ₊) λ(v)^(-σ₋) (λ ⊗ ⋯ ⊗ λ)(J_T)` with `σ₊`, `σ₋` counted on the linking matrix of the
tangle itself. -/
theorem surgeryValue_zero (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k)
    (w : List (List Diagram.Elementary)) (n : ℕ) :
    surgeryValue k R v lam w (fun _ : Fin n => (0 : ℤ)) =
      Ring.inverse (lam (Ring.inverse v) ^
          ((bottomLinkingMatrix w n).map (Int.cast : ℤ → ℝ)).posInertia) *
        Ring.inverse (lam v ^ ((bottomLinkingMatrix w n).map (Int.cast : ℤ → ℝ)).negInertia) *
        Hopf.piTensorForm k (fun _ : Fin n => lam) (Hopf.universalInvariant k R v w n) := by
  have h0 : Matrix.diagonal (fun _ : Fin n => (0 : ℤ)) = 0 := Matrix.diagonal_zero
  have h1 : PiTensorProduct.tprod k (fun _ : Fin n => zpowInverse v (-(0 : ℤ))) =
      (1 : PiTensorProduct k fun _ : Fin n => A) := by
    simp only [neg_zero, zpowInverse_zero]
    rw [PiTensorProduct.one_def]
    rfl
  unfold surgeryValue
  rw [h0, add_zero, h1, one_mul]

/-- Property. A presentation with one component, linking number `a` and universal invariant
`x`, with added framing `m`: the framing of the knot is `a + m`, its sign decides which
normalising scalar appears, and the form `λ` is evaluated on `v ^ (-m) x`. -/
theorem surgeryValue_one_component (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k)
    {w : List (List Diagram.Elementary)} {a : ℤ} {x : A}
    (hw : bottomLinkingMatrix w 1 = Matrix.diagonal fun _ => a)
    (hx : Hopf.universalInvariant k R v w 1 = PiTensorProduct.tprod k fun _ => x) (m : ℤ) :
    surgeryValue k R v lam w (fun _ : Fin 1 => m) =
      Ring.inverse (lam (Ring.inverse v) ^ (if 0 < a + m then 1 else 0)) *
        Ring.inverse (lam v ^ (if a + m < 0 then 1 else 0)) * lam (zpowInverse v (-m) * x) := by
  have hB : (bottomLinkingMatrix w 1 + Matrix.diagonal fun _ : Fin 1 => m).map
      (Int.cast : ℤ → ℝ) = Matrix.diagonal fun _ => ((a + m : ℤ) : ℝ) := by
    rw [hw, Matrix.diagonal_add, Matrix.diagonal_map (by simp)]
  have hp : Fintype.card {_i : Fin 1 // 0 < ((a + m : ℤ) : ℝ)} = if 0 < a + m then 1 else 0 := by
    rw [Fintype.card_subtype]
    by_cases h : 0 < a + m
    · rw [if_pos h, Finset.filter_true_of_mem fun _ _ => Int.cast_pos.mpr h]
      rfl
    · rw [if_neg h, Finset.filter_false_of_mem fun _ _ h2 => h (Int.cast_pos.mp h2)]
      rfl
  have hn : Fintype.card {_i : Fin 1 // ((a + m : ℤ) : ℝ) < 0} = if a + m < 0 then 1 else 0 := by
    rw [Fintype.card_subtype]
    by_cases h : a + m < 0
    · rw [if_pos h, Finset.filter_true_of_mem fun _ _ => Int.cast_lt_zero.mpr h]
      rfl
    · rw [if_neg h, Finset.filter_false_of_mem fun _ _ h2 => h (Int.cast_lt_zero.mp h2)]
      rfl
  unfold surgeryValue
  rw [hB, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal, hp, hn, hx,
    PiTensorProduct.tprod_mul_tprod, Hopf.piTensorForm_tprod]
  simp

/-! ### One component -/

/-- Value. The trivial arc with added framing `m`, a presentation of the unknot with framing
`m`: the value is `λ(v ^ (-m))`, divided by `λ(v⁻¹)` when `m > 0` and by `λ(v)` when `m < 0`. -/
theorem surgeryValue_trivial_one (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k) (m : ℤ) :
    surgeryValue k R v lam (trivial 1) (fun _ : Fin 1 => m) =
      Ring.inverse (lam (Ring.inverse v) ^ (if 0 < m then 1 else 0)) *
        Ring.inverse (lam v ^ (if m < 0 then 1 else 0)) * lam (zpowInverse v (-m)) := by
  have hw : bottomLinkingMatrix (trivial 1) 1 = Matrix.diagonal fun _ => (0 : ℤ) := by decide
  have hx : Hopf.universalInvariant k R v (trivial 1) 1 =
      PiTensorProduct.tprod k fun _ => (1 : A) := by
    rw [Hopf.universalInvariant_trivial_one, PiTensorProduct.one_def]
    rfl
  rw [surgeryValue_one_component R v lam hw hx, zero_add, mul_one]

/-- Value. The unknot with framing `0`, a presentation of the product of the circle and the
2-sphere, has value `λ(1)`. -/
theorem surgeryValue_trivial_one_zero (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k) :
    surgeryValue k R v lam (trivial 1) (fun _ : Fin 1 => (0 : ℤ)) = lam 1 := by
  rw [surgeryValue_trivial_one]
  simp [zpowInverse_zero]

/-- Value. The unknot with framing `1`, a presentation of the 3-sphere, has value `1` when
`λ(v⁻¹)` is invertible. -/
theorem surgeryValue_trivial_one_one (R : A ⊗[k] A) (v : A) {lam : A →ₗ[k] k}
    (h : IsUnit (lam (Ring.inverse v))) :
    surgeryValue k R v lam (trivial 1) (fun _ : Fin 1 => (1 : ℤ)) = 1 := by
  rw [surgeryValue_trivial_one]
  simp [zpowInverse_neg_one, Ring.inverse_mul_cancel _ h]

/-- Value. The unknot with framing `-1`, a presentation of the 3-sphere, has value `1` when
`λ(v)` is invertible. -/
theorem surgeryValue_trivial_one_neg_one (R : A ⊗[k] A) (v : A) {lam : A →ₗ[k] k}
    (h : IsUnit (lam v)) :
    surgeryValue k R v lam (trivial 1) (fun _ : Fin 1 => (-1 : ℤ)) = 1 := by
  rw [surgeryValue_trivial_one]
  simp [zpowInverse_one, Ring.inverse_mul_cancel _ h]

/-- Value. The unknot with framing `2`, a presentation of real projective 3-space, has value
`λ(v⁻¹ v⁻¹) / λ(v⁻¹)`. -/
theorem surgeryValue_trivial_one_two (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k) :
    surgeryValue k R v lam (trivial 1) (fun _ : Fin 1 => (2 : ℤ)) =
      Ring.inverse (lam (Ring.inverse v)) * lam (Ring.inverse v * Ring.inverse v) := by
  rw [surgeryValue_trivial_one]
  simp [zpowInverse_neg_two]

/-- Degenerate case. When `λ(v⁻¹)` is not invertible, the value for the unknot with framing `1`
is `0`, by the convention for the inverse. -/
theorem surgeryValue_trivial_one_one_of_not_isUnit (R : A ⊗[k] A) (v : A) {lam : A →ₗ[k] k}
    (h : ¬ IsUnit (lam (Ring.inverse v))) :
    surgeryValue k R v lam (trivial 1) (fun _ : Fin 1 => (1 : ℤ)) = 0 := by
  rw [surgeryValue_trivial_one]
  simp [Ring.inverse_non_unit _ h]

/-- Property. In a ribbon Hopf algebra, the arc with a positive curl and added framing `m`
has the same value as the trivial arc with framing `m + 1`: both present the unknot with
framing `m + 1`. -/
theorem surgeryValue_kink {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v)
    (lam : A →ₗ[k] k) (m : ℤ) :
    surgeryValue k R v lam kink (fun _ : Fin 1 => m) =
      surgeryValue k R v lam (trivial 1) (fun _ : Fin 1 => m + 1) := by
  have hw : bottomLinkingMatrix kink 1 = Matrix.diagonal fun _ => (1 : ℤ) := by decide
  have hz : zpowInverse v (-m) * Ring.inverse v = zpowInverse v (-(m + 1)) := by
    obtain ⟨u, hu⟩ := hv.isUnit_ribbon
    rw [← hu, zpowInverse_units, zpowInverse_units, Ring.inverse_unit, ← Units.val_mul,
      ← zpow_sub_one, neg_add, sub_eq_add_neg]
  rw [surgeryValue_one_component R v lam hw (Hopf.universalInvariant_kink hv),
    surgeryValue_trivial_one, hz, add_comm 1 m]

/-- Property. In a ribbon Hopf algebra, the arc with a negative curl and added framing `m`
has the same value as the trivial arc with framing `m - 1`. -/
theorem surgeryValue_kinkNeg {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v)
    (lam : A →ₗ[k] k) (m : ℤ) :
    surgeryValue k R v lam kinkNeg (fun _ : Fin 1 => m) =
      surgeryValue k R v lam (trivial 1) (fun _ : Fin 1 => m - 1) := by
  have hw : bottomLinkingMatrix kinkNeg 1 = Matrix.diagonal fun _ => (-1 : ℤ) := by decide
  have hz : zpowInverse v (-m) * v = zpowInverse v (-(m - 1)) := by
    obtain ⟨u, hu⟩ := hv.isUnit_ribbon
    rw [← hu, zpowInverse_units, zpowInverse_units, ← Units.val_mul, ← zpow_add_one, neg_sub,
      sub_eq_neg_add, add_comm]
  rw [surgeryValue_one_component R v lam hw (Hopf.universalInvariant_kinkNeg hv),
    surgeryValue_trivial_one, hz, neg_add_eq_sub]

/-! ### Two components -/

/-- Property. Two unknotted, unlinked components with framings `f 0`, `f 1`: the value is the
product of the values of the two framed unknots, as for a connected sum. -/
theorem surgeryValue_trivial_two (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k) (f : Fin 2 → ℤ) :
    surgeryValue k R v lam (trivial 2) f =
      surgeryValue k R v lam (trivial 1) (fun _ : Fin 1 => f 0) *
        surgeryValue k R v lam (trivial 1) (fun _ : Fin 1 => f 1) := by
  have hp : Fintype.card {i : Fin 2 // 0 < f i} =
      (if 0 < f 0 then 1 else 0) + (if 0 < f 1 then 1 else 0) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  have hn : Fintype.card {i : Fin 2 // f i < 0} =
      (if f 0 < 0 then 1 else 0) + (if f 1 < 0 then 1 else 0) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  rw [surgeryValue_of_linkingMatrix_eq_zero R v lam (by decide),
    Hopf.universalInvariant_trivial_two, mul_one, Hopf.piTensorForm_tprod, Fin.prod_univ_two,
    surgeryValue_trivial_one, surgeryValue_trivial_one, hp, hn, pow_add, pow_add,
    Ring.mul_inverse_rev, Ring.mul_inverse_rev]
  ring

/-- Value. Two unknotted, unlinked components with framings `1` and `-1`, a presentation of the
3-sphere, have value `1` when `λ(v⁻¹)` and `λ(v)` are invertible. -/
theorem surgeryValue_trivial_two_one_neg_one (R : A ⊗[k] A) (v : A) {lam : A →ₗ[k] k}
    (h : IsUnit (lam (Ring.inverse v))) (h' : IsUnit (lam v)) :
    surgeryValue k R v lam (trivial 2) ![1, -1] = 1 := by
  rw [surgeryValue_trivial_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [surgeryValue_trivial_one_one R v h, surgeryValue_trivial_one_neg_one R v h',
    mul_one]

/-- Value. The clasp with no added framing, whose closure is the Hopf link with framings `0`:
the linking matrix has one positive and one negative eigenvalue, and the value is
`(λ ⊗ λ)(c) / (λ(v⁻¹) λ(v))` with the clasp element `c`. -/
theorem surgeryValue_clasp_zero (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k) :
    surgeryValue k R v lam clasp (fun _ : Fin 2 => (0 : ℤ)) =
      Ring.inverse (lam (Ring.inverse v)) * Ring.inverse (lam v) *
        lam (TensorProduct.lid k A (lam.rTensor A (Hopf.claspElement k R))) := by
  have hB : (bottomLinkingMatrix clasp 2).map (Int.cast : ℤ → ℝ) = !![(0 : ℝ), -1; -1, 0] := by
    have h : bottomLinkingMatrix clasp 2 = !![0, -1; -1, 0] := by decide
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hH : (!![(0 : ℝ), -1; -1, 0]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(1 : ℝ), 1; 1, -1]).det := by
    rw [Matrix.det_fin_two_of]
    norm_num
  have hcongr : (!![(1 : ℝ), 1; 1, -1]).transpose * !![(0 : ℝ), -1; -1, 0] * !![(1 : ℝ), 1; 1, -1] =
      Matrix.diagonal ![(-2 : ℝ), 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hp : (!![(0 : ℝ), -1; -1, 0]).posInertia = 1 := by
    rw [← hH.posInertia_congr _ hP, hcongr, Matrix.posInertia_diagonal, Fintype.card_subtype]
    have : (Finset.univ.filter fun i : Fin 2 => 0 < ![(-2 : ℝ), 2] i) = {1} := by
      ext i
      fin_cases i <;> simp
    rw [this]
    rfl
  have hn : (!![(0 : ℝ), -1; -1, 0]).negInertia = 1 := by
    rw [← hH.negInertia_congr _ hP, hcongr, Matrix.negInertia_diagonal, Fintype.card_subtype]
    have : (Finset.univ.filter fun i : Fin 2 => ![(-2 : ℝ), 2] i < 0) = {0} := by
      ext i
      fin_cases i <;> simp
    rw [this]
    rfl
  rw [surgeryValue_zero, hB, hp, hn, pow_one, pow_one, Hopf.universalInvariant_clasp,
    Hopf.piTensorForm_pairTensor]

/-! ### The number attached to two forms -/

/-- Link with `Hopf.twistFormInvariant`. Over a field, for a bottom tangle with zero linking
matrix and signs `ε`, evaluating the universal invariant by the normalised forms
`λ(v⁻¹)⁻¹ λ(v⁻¹ ·)` where `εᵢ = 1` and `λ(v)⁻¹ λ(v ·)` where `εᵢ = -1` gives the value of the
presentation with framings `ε`. -/
theorem twistFormInvariant_eq_surgeryValue {K : Type*} {B : Type*} [Field K] [Ring B]
    [HopfAlgebra K B] (R : B ⊗[K] B) (v : B) (lam : B →ₗ[K] K)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hw : bottomLinkingMatrix w n = 0)
    (ε : Fin n → ℤˣ) :
    Hopf.twistFormInvariant K R v
        ((lam (Ring.inverse v))⁻¹ • (lam ∘ₗ LinearMap.mulLeft K (Ring.inverse v)))
        ((lam v)⁻¹ • (lam ∘ₗ LinearMap.mulLeft K v)) w ε =
      surgeryValue K R v lam w (fun i => (ε i : ℤ)) := by
  have hpos : Fintype.card {i // 0 < ((ε i : ℤˣ) : ℤ)} = Fintype.card {i // ε i = 1} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  have hneg : Fintype.card {i // ((ε i : ℤˣ) : ℤ) < 0} = Fintype.card {i // ¬ ε i = 1} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  have hz : (fun i => zpowInverse v (-((ε i : ℤˣ) : ℤ))) =
      fun i => if ε i = 1 then Ring.inverse v else v :=
    funext fun i => zpowInverse_neg_units v (ε i)
  rw [Hopf.twistFormInvariant_eq, piTensorForm_ite_normalised,
    surgeryValue_of_linkingMatrix_eq_zero R v lam hw, hpos, hneg, hz,
    Ring.inverse_eq_inv, Ring.inverse_eq_inv, inv_pow, inv_pow]

/-! ### Explicit values of the bare formula

Here `v = 2` is not a ribbon element of `ℚ`: these values are outside the domain of the sources
and only fix the exponents of the formula. -/

/-- Bare formula. For `A = k = ℚ` with `R = 1 ⊗ 1`, `v = 2` and `λ = id`, the unknot with
framing `1` has value `λ(v⁻¹)⁻¹ λ(v⁻¹) = 1`. -/
theorem surgeryValue_rat_one :
    surgeryValue ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) (2 : ℚ) LinearMap.id (trivial 1)
      (fun _ : Fin 1 => (1 : ℤ)) = 1 := by
  rw [surgeryValue_trivial_one, zpowInverse_neg_one]
  norm_num

/-- Bare formula. For `A = k = ℚ` with `R = 1 ⊗ 1`, `v = 2` and `λ = id`, the unknot with
framing `2` has value `λ(v⁻¹)⁻¹ λ(v⁻²) = 2 * (1 / 4)`. -/
theorem surgeryValue_rat_two :
    surgeryValue ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) (2 : ℚ) LinearMap.id (trivial 1)
      (fun _ : Fin 1 => (2 : ℤ)) = 1 / 2 := by
  rw [surgeryValue_trivial_one_two]
  norm_num

/-- Bare formula. For `A = k = ℚ` with `R = 1 ⊗ 1`, `v = 2` and `λ = id`, the unknot with
framing `-2` has value `λ(v)⁻¹ λ(v²) = (1 / 2) * 4`. -/
theorem surgeryValue_rat_neg_two :
    surgeryValue ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) (2 : ℚ) LinearMap.id (trivial 1)
      (fun _ : Fin 1 => (-2 : ℤ)) = 2 := by
  have h : zpowInverse (2 : ℚ) (-(-2 : ℤ)) = 4 := by
    show (2 : ℚ) ^ 2 = 4
    norm_num
  rw [surgeryValue_trivial_one, h]
  norm_num

/-- Bare formula. For `A = k = ℚ` with `R = 1 ⊗ 1`, `v = 2` and `λ = id`, two unknotted,
unlinked components with framings `2` and `-2` have value `(1 / 2) * 2 = 1`. -/
theorem surgeryValue_rat_two_neg_two :
    surgeryValue ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) (2 : ℚ) LinearMap.id (trivial 2) ![2, -2] = 1 := by
  rw [surgeryValue_trivial_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [surgeryValue_rat_two, surgeryValue_rat_neg_two]
  norm_num

/-! ### The normalisation of the integral -/

section Scaling

variable {K : Type*} {B : Type*} [Field K] [Ring B] [HopfAlgebra K B]

/-- The form `c λ ⊗ ⋯ ⊗ c λ` with `n` factors is `cⁿ (λ ⊗ ⋯ ⊗ λ)`. -/
theorem piTensorForm_smul (lam : B →ₗ[K] K) (c : K) (n : ℕ) :
    Hopf.piTensorForm K (fun _ : Fin n => c • lam) =
      c ^ n • Hopf.piTensorForm K (fun _ : Fin n => lam) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, Hopf.piTensorForm_tprod,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Property. Multiplying the integral by a non-zero scalar `c` multiplies the value by `c` to
the power `n - σ₊ - σ₋`, the nullity of the linking matrix. -/
theorem surgeryValue_smul (R : B ⊗[K] B) (v : B) (lam : B →ₗ[K] K)
    (w : List (List Diagram.Elementary)) {n : ℕ} (f : Fin n → ℤ) {c : K} (hc : c ≠ 0) :
    surgeryValue K R v (c • lam) w f *
        c ^ (((bottomLinkingMatrix w n + Matrix.diagonal f).map (Int.cast : ℤ → ℝ)).posInertia +
          ((bottomLinkingMatrix w n + Matrix.diagonal f).map (Int.cast : ℤ → ℝ)).negInertia) =
      c ^ n * surgeryValue K R v lam w f := by
  unfold surgeryValue
  rw [piTensorForm_smul]
  simp only [LinearMap.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', mul_pow, mul_inv, pow_add]
  field_simp

/-- Property. For a tangle with zero linking matrix and framings `± 1`, the case of integral
homology spheres, the value does not depend on the normalisation of the integral. -/
theorem surgeryValue_smul_of_linkingMatrix_eq_zero (R : B ⊗[K] B) (v : B)
    (lam : B →ₗ[K] K) {w : List (List Diagram.Elementary)} {n : ℕ}
    (hw : bottomLinkingMatrix w n = 0) (ε : Fin n → ℤˣ) {c : K} (hc : c ≠ 0) :
    surgeryValue K R v (c • lam) w (fun i => (ε i : ℤ)) =
      surgeryValue K R v lam w (fun i => (ε i : ℤ)) := by
  have hB : (bottomLinkingMatrix w n + Matrix.diagonal fun i => (ε i : ℤ)).map
      (Int.cast : ℤ → ℝ) = Matrix.diagonal fun i => ((ε i : ℤ) : ℝ) := by
    rw [hw, zero_add, Matrix.diagonal_map (by simp)]
  have hcard : Fintype.card {i // (0 : ℝ) < ((ε i : ℤ) : ℝ)} +
      Fintype.card {i // ((ε i : ℤ) : ℝ) < 0} = n := by
    have hiff : ∀ i, ((ε i : ℤ) : ℝ) < 0 ↔ ¬ (0 : ℝ) < ((ε i : ℤ) : ℝ) := fun i => by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), Fintype.card_subtype_compl,
      Fintype.card_fin]
    exact Nat.add_sub_cancel' ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
  have h := surgeryValue_smul R v lam w (fun i => (ε i : ℤ)) hc
  rw [hB, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal, hcard] at h
  exact mul_right_cancel₀ (pow_ne_zero n hc) (h.trans (mul_comm _ _))

end Scaling

/-! ### A ribbon Hopf algebra of the sources' kind: the double of the group of order two

The group algebra of `ℤ/2 × ℤ/2` with generators `a`, `b`, the R-matrix
`½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)`, the ribbon element `v = ½ (1 + b + a - b a)` and the left
integral `λ` that reads the coefficient of the unit.  Here `v² = 1` and `λ(v) = λ(v⁻¹) = ½`. -/

section Toric

open Hopf

/-- The powers of an involution: `v ^ m` is `1` for even `m` and `v` for odd `m`. -/
theorem zpowInverse_of_mul_self {C : Type*} [Ring C] {v : C} (hv : v * v = 1) (m : ℤ) :
    zpowInverse v m = if Even m then 1 else v := by
  have hinv : Ring.inverse v = v := ringInverse_eq_of_mul_eq_one hv hv
  have hpow : ∀ a : ℕ, v ^ a = if Even a then 1 else v := fun a => by
    rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
    · rw [if_pos (even_two_mul b), pow_mul, pow_two, hv, one_pow]
    · rw [if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one b)), pow_succ, pow_mul, pow_two,
        hv, one_pow, one_mul]
  cases m with
  | ofNat a =>
    show v ^ a = _
    rw [hpow]
    simp only [Int.ofNat_eq_natCast, Int.even_coe_nat]
  | negSucc a =>
    show Ring.inverse v ^ (a + 1) = _
    have h : Even (Int.negSucc a) ↔ Even (a + 1) := by
      rw [Int.negSucc_eq, even_neg, ← Int.even_coe_nat]
      push_cast
      rfl
    rw [hinv, hpow]
    simp only [h]

variable (𝕜 : Type*) [CommRing 𝕜] [Invertible (2 : 𝕜)]

/-- The element `½ (1 + b + a - b a)` is a ribbon element for the R-matrix of the example. -/
theorem isRibbonElement_toric :
    IsRibbonElement 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
      ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
        KleinFour.genB 𝕜 * KleinFour.genA 𝕜)) := by
  rw [← Bicharacter.drinfeldElement_rMatrix (KleinFour.genA 𝕜) (KleinFour.isGroupLikeElem_genB 𝕜)
    (KleinFour.genB_mul_self 𝕜)]
  exact (Bicharacter.isUniversalRMatrix_rMatrix (KleinFour.isGroupLikeElem_genA 𝕜)
    (KleinFour.isGroupLikeElem_genB 𝕜) (KleinFour.genA_mul_self 𝕜)
    (KleinFour.genB_mul_self 𝕜)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (Bicharacter.antipode_drinfeldElement_rMatrix (KleinFour.isGroupLikeElem_genA 𝕜)
      (KleinFour.genA_mul_self 𝕜) (KleinFour.isGroupLikeElem_genB 𝕜) (KleinFour.genB_mul_self 𝕜))

/-- The ribbon element of the example is its own inverse. -/
theorem inverse_toric :
    Ring.inverse ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
        KleinFour.genB 𝕜 * KleinFour.genA 𝕜)) =
      (⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
        KleinFour.genB 𝕜 * KleinFour.genA 𝕜) :=
  ringInverse_eq_of_mul_eq_one
    (Bicharacter.invOf_two_smul_mul_self (KleinFour.genA_mul_self 𝕜) (KleinFour.genB_mul_self 𝕜))
    (Bicharacter.invOf_two_smul_mul_self (KleinFour.genA_mul_self 𝕜) (KleinFour.genB_mul_self 𝕜))

omit [Invertible (2 : 𝕜)] in
/-- The coefficient of the unit in a group element. -/
theorem coeffOne_of (g : ℤˣ × ℤˣ) :
    coeffOne 𝕜 (ℤˣ × ℤˣ) (MonoidAlgebra.of 𝕜 (ℤˣ × ℤˣ) g) = if g = 1 then 1 else 0 := by
  rw [MonoidAlgebra.of_apply, coeffOne_single]

/-- The integral of the ribbon element of the example is `½`. -/
theorem coeffOne_toric :
    coeffOne 𝕜 (ℤˣ × ℤˣ) ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
        KleinFour.genB 𝕜 * KleinFour.genA 𝕜)) = ⅟2 := by
  rw [← KleinFour.of_one_one, KleinFour.genA, KleinFour.genB, ← map_mul]
  simp only [map_smul, map_sub, map_add, coeffOne_of]
  simp

omit [Invertible (2 : 𝕜)] in
/-- The integral of the unit is `1`. -/
theorem coeffOne_toric_one : coeffOne 𝕜 (ℤˣ × ℤˣ) (1 : MonoidAlgebra 𝕜 (ℤˣ × ℤˣ)) = 1 := by
  rw [← KleinFour.of_one_one, coeffOne_of]
  simp

/-- Value. The unknot with framing `0`, a presentation of the product of the circle and the
2-sphere: the value is `1`. -/
theorem surgeryValue_toric_trivial_zero :
    surgeryValue 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
      ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
        KleinFour.genB 𝕜 * KleinFour.genA 𝕜))
      (coeffOne 𝕜 (ℤˣ × ℤˣ)) (trivial 1) (fun _ : Fin 1 => (0 : ℤ)) = 1 := by
  rw [surgeryValue_trivial_one_zero, coeffOne_toric_one]

/-- Value. The unknot with a framing `m ≠ 0`, a presentation of the lens space `L(m, 1)`: the
value is `2` for even `m` and `1` for odd `m`, the number of homomorphisms from `ℤ/m` to
`ℤ/2`.  In particular it is `1` for the 3-sphere, `m = ± 1`, and `2` for the real projective
space, `m = ± 2`. -/
theorem surgeryValue_toric_trivial {m : ℤ} (hm : m ≠ 0) :
    surgeryValue 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
      ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
        KleinFour.genB 𝕜 * KleinFour.genA 𝕜))
      (coeffOne 𝕜 (ℤˣ × ℤˣ)) (trivial 1) (fun _ : Fin 1 => m) = if Even m then 2 else 1 := by
  have h2 : Ring.inverse (⅟2 : 𝕜) = 2 :=
    ringInverse_eq_of_mul_eq_one (invOf_mul_self 2) (mul_invOf_self 2)
  have hval : coeffOne 𝕜 (ℤˣ × ℤˣ) (zpowInverse ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 +
      KleinFour.genA 𝕜 - KleinFour.genB 𝕜 * KleinFour.genA 𝕜)) (-m)) =
      if Even m then 1 else ⅟2 := by
    rw [zpowInverse_of_mul_self (Bicharacter.invOf_two_smul_mul_self
      (KleinFour.genA_mul_self 𝕜) (KleinFour.genB_mul_self 𝕜))]
    simp only [even_neg]
    split_ifs
    · exact coeffOne_toric_one 𝕜
    · exact coeffOne_toric 𝕜
  rw [surgeryValue_trivial_one, inverse_toric, coeffOne_toric, hval]
  rcases lt_or_gt_of_ne hm with h | h
  · rw [if_neg (not_lt.mpr h.le), if_pos h, pow_zero, pow_one, Ring.inverse_one, one_mul, h2]
    split_ifs
    · rw [mul_one]
    · rw [mul_invOf_self]
  · rw [if_pos h, if_neg (not_lt.mpr h.le), pow_zero, pow_one, Ring.inverse_one, mul_one, h2]
    split_ifs
    · rw [mul_one]
    · rw [mul_invOf_self]

/-- Example of the sources' kind. `v` is a ribbon element for the factorizable R-matrix `R`,
the form `λ` is a left integral, `λ(v)` and `λ(v⁻¹)` are invertible; and the value on the unknot
with framing `1`, a presentation of the 3-sphere, is `1`. -/
theorem surgeryValue_toric_trivial_one :
    IsRibbonElement 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
        ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
          KleinFour.genB 𝕜 * KleinFour.genA 𝕜)) ∧
      IsFactorizable 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜)) ∧
      IsLeftIntegralOn 𝕜 (coeffOne 𝕜 (ℤˣ × ℤˣ)) ∧
      IsUnit (coeffOne 𝕜 (ℤˣ × ℤˣ) ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
        KleinFour.genB 𝕜 * KleinFour.genA 𝕜))) ∧
      IsUnit (coeffOne 𝕜 (ℤˣ × ℤˣ) (Ring.inverse ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 +
        KleinFour.genA 𝕜 - KleinFour.genB 𝕜 * KleinFour.genA 𝕜)))) ∧
      surgeryValue 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
        ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
          KleinFour.genB 𝕜 * KleinFour.genA 𝕜))
        (coeffOne 𝕜 (ℤˣ × ℤˣ)) (trivial 1) (fun _ : Fin 1 => (1 : ℤ)) = 1 := by
  have hu : IsUnit (⅟2 : 𝕜) := IsUnit.of_mul_eq_one _ (invOf_mul_self 2)
  refine ⟨isRibbonElement_toric 𝕜, ⟨(isRibbonElement_toric 𝕜).toIsUniversalRMatrix,
    KleinFour.bijective_contractSnd_comm_rMatrix_mul_rMatrix 𝕜⟩, isLeftIntegralOn_coeffOne,
    ?_, ?_, ?_⟩
  · rw [coeffOne_toric]; exact hu
  · rw [inverse_toric, coeffOne_toric]; exact hu
  · rw [surgeryValue_toric_trivial 𝕜 (by norm_num), if_neg (by decide)]

/-- Value. The real projective space, presented by the unknot with framing `2`, has the
value `2`. -/
theorem surgeryValue_toric_trivial_two :
    surgeryValue 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
      ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
        KleinFour.genB 𝕜 * KleinFour.genA 𝕜))
      (coeffOne 𝕜 (ℤˣ × ℤˣ)) (trivial 1) (fun _ : Fin 1 => (2 : ℤ)) = 2 := by
  rw [surgeryValue_toric_trivial 𝕜 (by norm_num), if_pos (by decide)]

/-- Value. The lens space `L(3, 1)`, presented by the unknot with framing `3`, has the
value `1`. -/
theorem surgeryValue_toric_trivial_three :
    surgeryValue 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
      ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
        KleinFour.genB 𝕜 * KleinFour.genA 𝕜))
      (coeffOne 𝕜 (ℤˣ × ℤˣ)) (trivial 1) (fun _ : Fin 1 => (3 : ℤ)) = 1 := by
  rw [surgeryValue_toric_trivial 𝕜 (by norm_num), if_neg (by decide)]

/-- Non-example. The value separates the real projective space from the 3-sphere. -/
theorem surgeryValue_toric_trivial_two_ne [Nontrivial 𝕜] :
    surgeryValue 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
        ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
          KleinFour.genB 𝕜 * KleinFour.genA 𝕜))
        (coeffOne 𝕜 (ℤˣ × ℤˣ)) (trivial 1) (fun _ : Fin 1 => (2 : ℤ)) ≠
      surgeryValue 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
        ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
          KleinFour.genB 𝕜 * KleinFour.genA 𝕜))
        (coeffOne 𝕜 (ℤˣ × ℤˣ)) (trivial 1) (fun _ : Fin 1 => (1 : ℤ)) := by
  rw [surgeryValue_toric_trivial 𝕜 (by norm_num), if_pos (by decide),
    surgeryValue_toric_trivial 𝕜 (by norm_num), if_neg (by decide)]
  intro h
  have h1 : (1 : 𝕜) = 0 := by linear_combination h
  exact one_ne_zero h1

/-- Value. The Hopf link with framings `0`, a presentation of the 3-sphere: the value is `1`.
Here `(λ ⊗ λ)(c) = ¼` for the clasp element `c`, and `λ(v⁻¹) λ(v) = ¼`. -/
theorem surgeryValue_toric_clasp :
    surgeryValue 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
      ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
        KleinFour.genB 𝕜 * KleinFour.genA 𝕜))
      (coeffOne 𝕜 (ℤˣ × ℤˣ)) clasp (fun _ : Fin 2 => (0 : ℤ)) = 1 := by
  have h2 : Ring.inverse (⅟2 : 𝕜) = 2 :=
    ringInverse_eq_of_mul_eq_one (invOf_mul_self 2) (mul_invOf_self 2)
  have hc : coeffOne 𝕜 (ℤˣ × ℤˣ) (TensorProduct.lid 𝕜 _ ((coeffOne 𝕜 (ℤˣ × ℤˣ)).rTensor _
      (claspElement 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))))) =
      ⅟2 * ⅟2 := by
    rw [claspElement, KleinFour.comm_rMatrix_mul_rMatrix, ← KleinFour.of_neg_neg,
      ← KleinFour.of_one_one, KleinFour.genA, KleinFour.genB]
    simp only [map_smul, map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one,
      coeffOne_single, mul_add, add_mul, mul_sub, sub_mul, map_sub, MonoidAlgebra.single_mul_single]
    simp
  rw [surgeryValue_clasp_zero, inverse_toric, coeffOne_toric, h2, hc]
  rw [show (2 : 𝕜) * 2 * (⅟2 * ⅟2) = (2 * ⅟2) * (2 * ⅟2) from by ring, mul_invOf_self, mul_one]

end Toric

/-! ### Outside the domain of the sources

The group algebra of the group of order two with its triangular structure
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` has the ribbon element `g`, and `λ(g) = 0` for the integral
`λ` that reads the coefficient of the unit: the hypothesis of the sources fails. -/

section CyclicTwo

open Hopf

variable (𝕜 : Type*) [CommRing 𝕜] [Invertible (2 : 𝕜)]

/-- Degenerate case. For the ribbon element `g` of the group algebra of the group of order
two, the unknot with framing `1` gets the value `0`, not the value `1` of the empty presentation
of the 3-sphere. -/
theorem surgeryValue_cyclicTwo_trivial_one :
    surgeryValue 𝕜 (Bicharacter.rMatrix 𝕜 (MonoidAlgebra.of 𝕜 ℤˣ (-1))
        (MonoidAlgebra.of 𝕜 ℤˣ (-1))) (MonoidAlgebra.of 𝕜 ℤˣ (-1)) (coeffOne 𝕜 ℤˣ) (trivial 1)
      (fun _ : Fin 1 => (1 : ℤ)) = 0 := by
  have hg2 : MonoidAlgebra.of 𝕜 ℤˣ (-1) * MonoidAlgebra.of 𝕜 ℤˣ (-1) = 1 := by
    rw [← map_mul, show ((-1 : ℤˣ) * (-1)) = 1 from by decide, map_one]
  have hlam : coeffOne 𝕜 ℤˣ (MonoidAlgebra.of 𝕜 ℤˣ (-1)) = 0 := by
    rw [MonoidAlgebra.of_apply, coeffOne_single, if_neg (by decide)]
  rw [surgeryValue_trivial_one, zpowInverse_neg_one, ringInverse_eq_of_mul_eq_one hg2 hg2,
    hlam, mul_zero]

end CyclicTwo

/-! ### The group of order three: a value that sees the orientation

The group algebra of `ℤ/3` with generator `g`, the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` for a root
`ζ` of `X² + X + 1`, its ribbon element `v = ⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))` and the integral
`λ` that reads the coefficient of the unit.  Here `v⁻¹ = ⅓ ((1 + 2 ζ) + (2 + ζ²) (g + g²))`,
`v³ = 1`, and `λ(v) = ⅓ (1 + 2 ζ²)` differs from `λ(v⁻¹) = ⅓ (1 + 2 ζ)`. -/

section CyclicThree

open Hopf

variable {𝕜 : Type*} [CommRing 𝕜] [Invertible (3 : 𝕜)]

/-- Example of the sources' kind. `v` is a ribbon element for `R`, the form `λ` is a left
integral, and `λ(v) = ⅓ (1 + 2 ζ²)`, `λ(v⁻¹) = ⅓ (1 + 2 ζ)` are invertible, with inverses
`-(1 + 2 ζ²)` and `-(1 + 2 ζ)`.  The value on the arc with a positive curl, a presentation of
the 3-sphere, is `1`. -/
theorem surgeryValue_cyclicThree_kink {ζ : 𝕜} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsRibbonElement 𝕜 (CyclicThree.rMatrix 𝕜 ζ (CyclicThree.gen 𝕜))
        ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2))) ∧
      IsLeftIntegralOn 𝕜 (coeffOne 𝕜 (Multiplicative (ZMod 3))) ∧
      coeffOne 𝕜 (Multiplicative (ZMod 3))
        ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2))) * -(1 + 2 * ζ ^ 2) = 1 ∧
      coeffOne 𝕜 (Multiplicative (ZMod 3))
        (Ring.inverse ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) •
          (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2)))) * -(1 + 2 * ζ) = 1 ∧
      surgeryValue 𝕜 (CyclicThree.rMatrix 𝕜 ζ (CyclicThree.gen 𝕜))
        ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2)))
        (coeffOne 𝕜 (Multiplicative (ZMod 3))) kink (fun _ : Fin 1 => (0 : ℤ)) = 1 := by
  obtain ⟨h1, hg, hg2⟩ := CyclicThree.coeffOne_gen 𝕜
  obtain ⟨hvw, -, -⟩ := CyclicThree.ribbon_mul
    (C := MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) hζ (CyclicThree.gen_pow_three 𝕜)
  have h3 : (⅟3 : 𝕜) * 3 = 1 := invOf_mul_self 3
  have hinv := ringInverse_eq_of_mul_eq_one hvw ((mul_comm _ _).trans hvw)
  have hv : IsRibbonElement 𝕜 (CyclicThree.rMatrix 𝕜 ζ (CyclicThree.gen 𝕜))
      ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
        (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2))) := by
    rw [← CyclicThree.drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen 𝕜)
      (CyclicThree.gen_pow_three 𝕜)]
    exact (CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen 𝕜)
      (CyclicThree.gen_pow_three 𝕜)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
      (CyclicThree.antipode_drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen 𝕜)
        (CyclicThree.gen_pow_three 𝕜))
  have hlv : coeffOne 𝕜 (Multiplicative (ZMod 3))
      ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
        (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2))) * -(1 + 2 * ζ ^ 2) = 1 := by
    simp only [map_smul, map_add, h1, hg, hg2, smul_eq_mul]
    linear_combination (-⅟3 * (4 + 4 * ζ ^ 2 - 4 * ζ)) * hζ + h3
  have hlw : coeffOne 𝕜 (Multiplicative (ZMod 3))
      (Ring.inverse ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) •
        (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
        (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2)))) * -(1 + 2 * ζ) = 1 := by
    rw [hinv]
    simp only [map_smul, map_add, h1, hg, hg2, smul_eq_mul]
    linear_combination (-4 * ⅟3) * hζ + h3
  refine ⟨hv, isLeftIntegralOn_coeffOne, hlv, hlw, ?_⟩
  rw [surgeryValue_kink hv, zero_add,
    surgeryValue_trivial_one_one _ _ (IsUnit.of_mul_eq_one _ hlw)]

/-- Value. The 3-sphere, presented by the unknot with framing `1` or with framing `-1`, has the
value `1`: the scalars `λ(v⁻¹)` and `λ(v)`, which differ here, each cancel the twist of their own
sign. -/
theorem surgeryValue_cyclicThree_trivial_one {ζ : 𝕜} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    surgeryValue 𝕜 (CyclicThree.rMatrix 𝕜 ζ (CyclicThree.gen 𝕜))
        ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2)))
        (coeffOne 𝕜 (Multiplicative (ZMod 3))) (trivial 1) (fun _ : Fin 1 => (1 : ℤ)) = 1 ∧
      surgeryValue 𝕜 (CyclicThree.rMatrix 𝕜 ζ (CyclicThree.gen 𝕜))
        ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2)))
        (coeffOne 𝕜 (Multiplicative (ZMod 3))) (trivial 1) (fun _ : Fin 1 => (-1 : ℤ)) = 1 := by
  obtain ⟨-, -, hlv, hlw, -⟩ := surgeryValue_cyclicThree_kink hζ
  exact ⟨surgeryValue_trivial_one_one _ _ (IsUnit.of_mul_eq_one _ hlw),
    surgeryValue_trivial_one_neg_one _ _ (IsUnit.of_mul_eq_one _ hlv)⟩

/-- Value. The lens space `L(3, 1)`, presented by the unknot with framing `3`, has the value
`1 + 2 ζ²`; its mirror image, presented by the unknot with framing `-3`, has the value
`1 + 2 ζ`.  The two values are exchanged by `ζ ↦ ζ²`. -/
theorem surgeryValue_cyclicThree_trivial {ζ : 𝕜} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    surgeryValue 𝕜 (CyclicThree.rMatrix 𝕜 ζ (CyclicThree.gen 𝕜))
        ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2)))
        (coeffOne 𝕜 (Multiplicative (ZMod 3))) (trivial 1) (fun _ : Fin 1 => (3 : ℤ)) =
        1 + 2 * ζ ^ 2 ∧
      surgeryValue 𝕜 (CyclicThree.rMatrix 𝕜 ζ (CyclicThree.gen 𝕜))
        ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2)))
        (coeffOne 𝕜 (Multiplicative (ZMod 3))) (trivial 1) (fun _ : Fin 1 => (-3 : ℤ)) =
        1 + 2 * ζ := by
  obtain ⟨h1, -, -⟩ := CyclicThree.coeffOne_gen 𝕜
  obtain ⟨hvw, hvv, hww⟩ := CyclicThree.ribbon_mul
    (C := MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) hζ (CyclicThree.gen_pow_three 𝕜)
  obtain ⟨-, -, hlv, hlw, -⟩ := surgeryValue_cyclicThree_kink hζ
  have hinv := ringInverse_eq_of_mul_eq_one hvw ((mul_comm _ _).trans hvw)
  constructor
  · rw [surgeryValue_trivial_one, if_pos (by norm_num), if_neg (by norm_num), pow_one,
      pow_zero, Ring.inverse_one, mul_one,
      ringInverse_eq_of_mul_eq_one hlw ((mul_comm _ _).trans hlw),
      show zpowInverse _ (-(3 : ℤ)) = Ring.inverse _ ^ 3 from rfl, hinv,
      CyclicThree.pow_three_eq_one ((mul_comm _ _).trans hvw) hww, h1]
    linear_combination (-2) * hζ
  · rw [surgeryValue_trivial_one, if_neg (by norm_num), if_pos (by norm_num), pow_one,
      pow_zero, Ring.inverse_one, one_mul,
      ringInverse_eq_of_mul_eq_one hlv ((mul_comm _ _).trans hlv), neg_neg,
      show zpowInverse _ (3 : ℤ) = _ ^ 3 from rfl, CyclicThree.pow_three_eq_one hvw hvv, h1]
    linear_combination (-2) * hζ

/-- Non-example. The value separates the lens space `L(3, 1)` from its mirror image, when `2`
is invertible as well. -/
theorem surgeryValue_cyclicThree_trivial_ne [Nontrivial 𝕜] [Invertible (2 : 𝕜)] {ζ : 𝕜}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    surgeryValue 𝕜 (CyclicThree.rMatrix 𝕜 ζ (CyclicThree.gen 𝕜))
        ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2)))
        (coeffOne 𝕜 (Multiplicative (ZMod 3))) (trivial 1) (fun _ : Fin 1 => (3 : ℤ)) ≠
      surgeryValue 𝕜 (CyclicThree.rMatrix 𝕜 ζ (CyclicThree.gen 𝕜))
        ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2)))
        (coeffOne 𝕜 (Multiplicative (ZMod 3))) (trivial 1) (fun _ : Fin 1 => (-3 : ℤ)) := by
  rw [(surgeryValue_cyclicThree_trivial hζ).1, (surgeryValue_cyclicThree_trivial hζ).2]
  intro h
  have h12 : (12 : 𝕜) = 0 := by
    linear_combination (2 * (1 + 2 * ζ)) * h + (16 - 4 * (1 + 2 * ζ)) * hζ
  have ha : (⅟2 : 𝕜) * 2 = 1 := invOf_mul_self 2
  have hb : (⅟3 : 𝕜) * 3 = 1 := invOf_mul_self 3
  have h10 : (1 : 𝕜) = 0 := by
    linear_combination ((⅟2 : 𝕜) ^ 2 * ⅟3) * h12 - hb - 3 * ⅟3 * (1 + 2 * ⅟2) * ha
  exact one_ne_zero h10

end CyclicThree

/-! ### The Hopf link in a factorizable ribbon Hopf algebra

A component of a framed link that has a `0`-framed meridian can be removed without changing the
3-manifold; in particular the Hopf link with framings `m` and `0` presents the 3-sphere.  The
value is `1` there for every factorizable ribbon Hopf algebra of finite dimension over a field:
contracting one leg of the clasp element with the integral gives an integral in the algebra, on
which the powers of the ribbon element act by the counit. -/

section HopfLink

open Hopf

variable {K : Type*} {B : Type*} [Field K] [Ring B] [HopfAlgebra K B]

/-- The counit of an integer power of a ribbon element is `1`. -/
theorem counit_zpowInverse {R : B ⊗[K] B} {v : B} (hv : IsRibbonElement K R v) (m : ℤ) :
    Coalgebra.counit (R := K) (zpowInverse v m) = 1 := by
  have hε : Coalgebra.counit (R := K) (Ring.inverse v) = 1 := by
    have h := congrArg (Coalgebra.counit (R := K)) (Ring.inverse_mul_cancel v hv.isUnit_ribbon)
    rwa [Bialgebra.counit_mul, hv.counit_eq, mul_one, Bialgebra.counit_one] at h
  cases m with
  | ofNat a => simp [zpowInverse, hv.counit_eq]
  | negSucc a => simp [zpowInverse, hε]

/-- Multiplying the two tensor factors: `(a ⊗ b) Z` read in the tensor power over `Fin 2`. -/
theorem tprod_mul_pairTensor (a b : B) (Z : B ⊗[K] B) :
    PiTensorProduct.tprod K ![a, b] * pairTensor K B Z =
      pairTensor K B ((a ⊗ₜ[K] b) * Z) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, pairTensor_tmul, pairTensor_tmul,
      PiTensorProduct.tprod_mul_tprod]
    congr 1
    ext i
    fin_cases i <;> simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- Property (a component with a `0`-framed meridian cancels). For a factorizable ribbon Hopf
algebra of finite dimension over a field and a non-zero left integral, the clasp with added
framings `m` and `0`, whose closure is the Hopf link with framings `m` and `0` and presents the
3-sphere for every integer `m`, has the value `1` of the empty presentation. -/
theorem surgeryValue_clasp_of_isFactorizable [Module.Finite K B] {R : B ⊗[K] B} {v : B}
    (hv : IsRibbonElement K R v) (hF : IsFactorizable K R) {lam : B →ₗ[K] K}
    (hlam : IsLeftIntegralOn K lam) (hlam0 : lam ≠ 0) (m : ℤ) :
    surgeryValue K R v lam clasp ![m, 0] = 1 := by
  have hB : (bottomLinkingMatrix clasp 2 + Matrix.diagonal ![m, 0]).map (Int.cast : ℤ → ℝ) =
      !![(m : ℝ), -1; -1, 0] := by
    have h : bottomLinkingMatrix clasp 2 = !![0, -1; -1, 0] := by decide
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hH : (!![(m : ℝ), -1; -1, 0]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hd : (!![(m : ℝ), -1; -1, 0]).det < 0 := by
    rw [Matrix.det_fin_two_of]
    norm_num
  obtain ⟨hp, hn⟩ := Matrix.posInertia_negInertia_of_card_two_of_det_neg hH (by simp) hd
  obtain ⟨hv0, hu0, -⟩ := hv.exists_claspForm hF hlam hlam0
  have hf : (fun i => zpowInverse v (-(![m, 0] i))) = ![zpowInverse v (-m), 1] := by
    ext i
    fin_cases i <;> simp [zpowInverse_zero]
  unfold surgeryValue
  rw [hB, hp, hn, pow_one, pow_one, universalInvariant_clasp, hf, tprod_mul_pairTensor,
    piTensorForm_pairTensor, lid_rTensor_tmul_one_mul,
    hv.apply_lid_rTensor_mulLeft_claspElement hF hlam,
    hv.apply_lid_rTensor_claspElement hF hlam, counit_zpowInverse hv, Ring.inverse_eq_inv']
  field_simp

end HopfLink

/-! ### The invariant of the full twist forms -/

section TwistForms

open Hopf

variable {K : Type*} {B : Type*} [Field K] [Ring B] [HopfAlgebra K B]

/-- Property (the invariant of the full twist forms is the Hennings invariant, presentation by
presentation). For a factorizable ribbon Hopf algebra of finite dimension over a field, a
non-zero left integral and a clasp form `L`: for every sliced word with zero linking matrix and
all signs `ε`, the number `(T_ε₁ ⊗ ⋯ ⊗ T_εₙ)(J_T)` given by the forms `T₊ = L(v, ·)` and
`T₋ = L(v⁻¹, ·)` is the Hennings value of the word with the framings `ε`. -/
theorem twistFormInvariant_eq_surgeryValue_of_isClaspForm [Module.Finite K B]
    {R : B ⊗[K] B} {v : B} (hv : IsRibbonElement K R v) (hF : IsFactorizable K R)
    {lam : B →ₗ[K] K} (hlam : IsLeftIntegralOn K lam) (hlam0 : lam ≠ 0)
    {L : B →ₗ[K] B →ₗ[K] K} (hL : IsClaspForm K R L) {n : ℕ}
    {w : List (List Diagram.Elementary)} (hw : bottomLinkingMatrix w n = 0) (ε : Fin n → ℤˣ) :
    twistFormInvariant K R v (L v) (L (Ring.inverse v)) w ε =
      surgeryValue K R v lam w (fun i => (ε i : ℤ)) := by
  obtain ⟨-, -, -, L₀, hL₀, -, -, -, h⟩ :=
    exists_claspForm_twistFormInvariant_eq_surgeryValue K B R v hv hF lam hlam hlam0
  rw [(hL₀ L).1 hL]
  exact h n w ε hw

end TwistForms

/-! ### The proposition around the formula -/

section Proposition

open Hopf

/-- The source's equivalence. For a universal R-matrix over a field and a form `λ` invariant
under the adjoint action, being a left integral is being a two-sided integral for the coproduct
`∇` of the braided Hopf algebra of the adjoint module: both contractions of `∇ x` with `λ` are
`λ x • 1`. -/
theorem isLeftIntegralOn_iff_twoSided_braided {K B : Type*} [Field K] [Ring B] [HopfAlgebra K B]
    {R : B ⊗[K] B} (hR : IsUniversalRMatrix K R) {lam : B →ₗ[K] K} (had : IsAdInvariant K lam) :
    IsLeftIntegralOn K lam ↔ ∀ x : B,
      TensorProduct.lid K B (lam.rTensor B (dualBraidedComul R x)) = lam x • (1 : B) ∧
        TensorProduct.rid K B (lam.lTensor B (dualBraidedComul R x)) = lam x • (1 : B) :=
  (hR.forall_dualBraidedComul_eq_iff had).symm

end Proposition

/-! ### The invariant of a manifold

Habiro's proposition puts the formula on manifolds.  The tests below use the link without
components, the trivial tangles and the existence of the result of surgery on a framed link. -/

section Invariant

open Hopf Metric
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {R : A ⊗[k] A} {v : A} {lam : A →ₗ[k] k}

/-- Formula (12–3). A presentation by a bottom tangle as drawn gives the invariant `y` when `y`
times `λ(v⁻¹)^σ₊ λ(v)^σ₋` is `(λ ⊗ ⋯ ⊗ λ)(J_T)`. -/
theorem isBottomTangleInvariant_of_mul_eq (hS : IsSurgeryForm k R v lam) {n : ℕ}
    {w : List (List Diagram.Elementary)} (hw : IsPresentation w (fun _ : Fin n => (0 : ℤ)) M o)
    {y : k}
    (hy : y * (lam (Ring.inverse v) ^ ((bottomLinkingMatrix w n).map (Int.cast : ℤ → ℝ)).posInertia *
          lam v ^ ((bottomLinkingMatrix w n).map (Int.cast : ℤ → ℝ)).negInertia) =
      piTensorForm k (fun _ : Fin n => lam) (universalInvariant k R v w n)) :
    IsBottomTangleInvariant k R v lam M o y := by
  obtain ⟨-, -, -, hp, hm⟩ := id hS
  refine ⟨hS, n, w, _, hw, ?_⟩
  rw [surgeryValue_zero, ← hy]
  set p := ((bottomLinkingMatrix w n).map (Int.cast : ℤ → ℝ)).posInertia
  set q := ((bottomLinkingMatrix w n).map (Int.cast : ℤ → ℝ)).negInertia
  have h1 := Ring.inverse_mul_cancel _ (hm.pow p)
  have h2 := Ring.inverse_mul_cancel _ (hp.pow q)
  linear_combination y * (Ring.inverse (lam v ^ q) * lam v ^ q) * h1 + y * h2

/-- Agreement with the invariant of full twist forms. For a tangle with linking matrix `0` and
signs `ε` as framings, presenting a manifold, the number that the forms `L(v, ·)` and
`L(v⁻¹, ·)` of a factorizable ribbon Hopf algebra attach to the tangle is an invariant of the
manifold. -/
theorem isBottomTangleInvariant_twistFormInvariant {K B : Type*} [Field K] [Ring B]
    [HopfAlgebra K B] [Module.Finite K B] {R : B ⊗[K] B} {v : B} (hv : IsRibbonElement K R v)
    (hF : IsFactorizable K R) {lam : B →ₗ[K] K} (hlam : IsLeftIntegralOn K lam) (hlam0 : lam ≠ 0)
    {L : B →ₗ[K] B →ₗ[K] K} (hL : IsClaspForm K R L) {n : ℕ}
    {w : List (List Diagram.Elementary)} (hw : bottomLinkingMatrix w n = 0) (ε : Fin n → ℤˣ)
    (hN : IsPresentation w (fun i => (ε i : ℤ)) M o) :
    IsBottomTangleInvariant K R v lam M o
      (twistFormInvariant K R v (L v) (L (Ring.inverse v)) w ε) := by
  obtain ⟨hp, hm, -⟩ := hv.exists_claspForm hF hlam hlam0
  exact ⟨⟨hv, hv.isAdInvariant_of_isLeftIntegralOn hF hlam, hlam, hp.isUnit, hm.isUnit⟩,
    n, w, _, hN, (twistFormInvariant_eq_surgeryValue_of_isClaspForm hv hF hlam hlam0 hL hw ε).symm⟩

/-- The hypotheses of the source, over a field: `v` is a ribbon element, so `ε(v) = 1`, and `λ`
is a homomorphism from the adjoint module and a two-sided integral for the braided coproduct with
non-zero values at `v` and `v⁻¹`. -/
theorem twoSided_of_isBottomTangleInvariant {K B : Type*} [Field K] [Ring B] [HopfAlgebra K B]
    {R : B ⊗[K] B} {v : B} {lam : B →ₗ[K] K} {x : K}
    (hx : IsBottomTangleInvariant K R v lam M o x) :
    Coalgebra.counit (R := K) v = 1 ∧ IsUniversalRMatrix K R ∧
      IsAdInvariant K lam ∧ lam v ≠ 0 ∧ lam (Ring.inverse v) ≠ 0 ∧ ∀ y : B,
      TensorProduct.lid K B (lam.rTensor B (dualBraidedComul R y)) = lam y • (1 : B) ∧
        TensorProduct.rid K B (lam.lTensor B (dualBraidedComul R y)) = lam y • (1 : B) := by
  obtain ⟨⟨hv, had, hlam, hp, hm⟩, -⟩ := hx
  exact ⟨hv.counit_eq, hv.toIsUniversalRMatrix, had, hp.ne_zero, hm.ne_zero,
    (isLeftIntegralOn_iff_twoSided_braided hv.toIsUniversalRMatrix had).1 hlam⟩

/-- Non-example. The zero form gives no invariant to any manifold. -/
theorem not_isBottomTangleInvariant_zero [Nontrivial k] (x : k) :
    ¬ IsBottomTangleInvariant k R v 0 M o x := fun h =>
  not_isUnit_zero (M₀ := k) h.1.2.2.2.1

/-- An invariant lives on a closed connected 3-manifold. -/
theorem compact_connected_of_isBottomTangleInvariant {x : k}
    (hx : IsBottomTangleInvariant k R v lam M o x) :
    CompactSpace M ∧ ConnectedSpace M ∧ Module.finrank ℝ E = 3 := by
  obtain ⟨-, _, _, _, ⟨-, _, -, hs⟩, -⟩ := hx
  exact ⟨hs.compactSpace, hs.connectedSpace, hs.finrank_eq⟩

/-- Non-example. A manifold that is not compact has no invariant. -/
theorem not_isBottomTangleInvariant_of_noncompact [NoncompactSpace M] (x : k) :
    ¬ IsBottomTangleInvariant k R v lam M o x := fun h =>
  have := (compact_connected_of_isBottomTangleInvariant h).1
  not_compactSpace_iff.2 ‹NoncompactSpace M› this

/-- Examples of the source's hypotheses on the form: a non-zero left integral of a factorizable
ribbon Hopf algebra of finite dimension over a field, and the integrals of the double of the group
of order two and of the group algebra of the group of order three. -/
theorem isSurgeryForm_of_isFactorizable {K B : Type*} [Field K] [Ring B] [HopfAlgebra K B]
    [Module.Finite K B] {R : B ⊗[K] B} {v : B} (hv : IsRibbonElement K R v)
    (hF : IsFactorizable K R) {lam : B →ₗ[K] K} (hlam : IsLeftIntegralOn K lam)
    (hlam0 : lam ≠ 0) : IsSurgeryForm K R v lam := by
  obtain ⟨hp, hm, -⟩ := hv.exists_claspForm hF hlam hlam0
  exact ⟨hv, hv.isAdInvariant_of_isLeftIntegralOn hF hlam, hlam, hp.isUnit, hm.isUnit⟩

/-- The same on two explicit ribbon Hopf algebras. -/
theorem isSurgeryForm_examples (𝕜 : Type*) [CommRing 𝕜] [Invertible (2 : 𝕜)]
    {𝕜' : Type*} [CommRing 𝕜'] [Invertible (3 : 𝕜')] {ζ : 𝕜'} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsSurgeryForm 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
        ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
          KleinFour.genB 𝕜 * KleinFour.genA 𝕜)) (coeffOne 𝕜 (ℤˣ × ℤˣ)) ∧
      IsSurgeryForm 𝕜' (CyclicThree.rMatrix 𝕜' ζ (CyclicThree.gen 𝕜'))
        ((⅟3 : 𝕜') • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜' (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen 𝕜' + CyclicThree.gen 𝕜' ^ 2)))
        (coeffOne 𝕜' (Multiplicative (ZMod 3))) := by
  obtain ⟨hv, -, hl, hp, hm, -⟩ := surgeryValue_toric_trivial_one 𝕜
  obtain ⟨hv', hl', hp', hm', -⟩ := surgeryValue_cyclicThree_kink hζ
  exact ⟨⟨hv, isAdInvariant_of_commutative _, hl, hp, hm⟩, hv', isAdInvariant_of_commutative _,
    hl', IsUnit.of_mul_eq_one _ hp', IsUnit.of_mul_eq_one _ hm'⟩

/-- The empty tangle presents the 3-sphere with the orientation of the boundary of the ball. -/
theorem isPresentation_nil (f : Fin 0 → ℤ) :
    IsPresentation [] f (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) :=
  ⟨fun i => i.elim0, _, isClosureLink_nil, Kirby.isSurgery_sphere_of_fin_zero _⟩

/-- Value. The 3-sphere has the invariant `1`, for every form as in the source. -/
theorem isBottomTangleInvariant_sphere_one (hS : IsSurgeryForm k R v lam) :
    IsBottomTangleInvariant k R v lam (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 :=
  ⟨hS, 0, [], ![], isPresentation_nil _, surgeryValue_nil R v lam _⟩

/-- The framings are the integers given with the tangle: the trivial tangle with framing `1` or
`-1` presents the 3-sphere and with framing `0` it does not; an arc with a curl is no `0`-framed
tangle. -/
theorem isPresentation_trivial_sphere (ε : ℤˣ) (f : Fin 1 → ℤ) :
    IsPresentation (trivial 1) (fun _ : Fin 1 => (ε : ℤ))
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
      ¬ IsPresentation (trivial 1) (fun _ : Fin 1 => (0 : ℤ))
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
      ¬ IsPresentation kink f M o := by
  refine ⟨⟨by decide, _, isClosureLink_unlink_of_numCrossings_eq_zero (by decide) (by decide)
    (by decide), Kirby.isSurgery_unlink_one_toSphere ?_⟩, fun h => ?_, fun h => ?_⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  · obtain ⟨-, K, hK, hs⟩ := h
    exact Kirby.not_isSurgery_sphere_of_isotopic_unknot_zero K.toLink hK.trivial_one.1 _ hs
  · exact absurd (h.1 0) (by decide)

/-- The closure is seen: two unlinked trivial components with framing `0` do not present the
3-sphere, as the components of the Hopf link do. -/
theorem not_isPresentation_trivial_two :
    ¬ IsPresentation (trivial 2) (fun _ : Fin 2 => (0 : ℤ))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
  rintro ⟨-, K, hK, hs⟩
  have hdet : (K.toLink.linkingMatrix fun _ => 0).det = 0 := by
    rw [Matrix.det_fin_two, Knot.Link.linkingMatrix_apply_self,
      Knot.Link.linkingMatrix_apply_of_ne _ _ (show (0 : Fin 2) ≠ 1 by decide),
      BottomClosureSanity.sphereLinkingNumber_of_numCrossings_eq_zero hK (by decide) (by decide)]
    simp
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨ψ, hψ⟩ := (hs.det_linkingMatrix_eq_zero_iff_exists_monoidHom
    ⟨EuclideanSpace.single 0 1, by simp⟩).1 hdet
  exact hψ (MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one])

open Manifold3 in
attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere in
/-- The orientation of the presented manifold is seen: the trivial tangle with framing `4`
presents the lens space `L(4, 1)` with the orientation opposite to the one that comes from the
3-sphere, and not with that orientation. -/
theorem isPresentation_trivial_four_lens :
    IsPresentation (trivial 1) (fun _ : Fin 1 => (4 : ℤ))
        (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
      ¬ IsPresentation (trivial 1) (fun _ : Fin 1 => (4 : ℤ))
        (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  have hK := isClosureLink_unlink_of_numCrossings_eq_zero (w := trivial 1) (n := 1) (by decide)
    (by decide) (by decide)
  refine ⟨⟨by decide, _, hK, Kirby.SurgerySanity.isSurgery_greatCircle_four_lens_neg.of_isotopicB
    (Kirby.isotopicB_of_isotopicB_toLink ?_ 4)⟩, fun h => ?_⟩
  · rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
    exact hK.trivial_one.1.symm
  · obtain ⟨-, K, hcl, hs⟩ := h
    refine Kirby.SurgerySanity.not_isSurgery_greatCircle_four_lens
      (hs.of_isotopicB (Kirby.isotopicB_of_isotopicB_toLink ?_ 4))
    rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
    exact hcl.trivial_one.1

/-- The trivial tangle with framings `f` presents some manifold: surgery on the framed unlink. -/
theorem exists_isPresentation_trivial (f : Fin 1 → ℤ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
      IsPresentation (trivial 1) f N oN := by
  have hK := isClosureLink_unlink_of_numCrossings_eq_zero (w := trivial 1) (n := 1) (by decide)
    (by decide) (by decide)
  obtain ⟨N, iT, iC, iM, oN, -, hs⟩ :=
    Kirby.exists_isSurgery_of_intFramedLink { toLink := (Knot.unlink 1).toSphere, framing := f }
  exact ⟨N, iT, iC, iM, oN, by decide, _, hK, hs⟩

open Manifold3 in
attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere in
/-- Value on a given oriented manifold, for every form as in the source: the lens space `L(4, 1)`
with the orientation opposite to the one that comes from the 3-sphere is surgery on the unknot
with framing `4` and has the invariant `λ(v⁻⁴) / λ(v⁻¹)`; stabilised by an unlinked unknot with
framing `1` or `-1` the formula gives the same value. -/
theorem isBottomTangleInvariant_lens (hS : IsSurgeryForm k R v lam) :
    IsBottomTangleInvariant k R v lam (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup)
        (Ring.inverse (lam (Ring.inverse v)) * lam (Ring.inverse v ^ 4)) ∧
      ∀ ε : ℤˣ, surgeryValue k R v lam (trivial 2) ![4, (ε : ℤ)] =
        Ring.inverse (lam (Ring.inverse v)) * lam (Ring.inverse v ^ 4) := by
  have h4 : surgeryValue k R v lam (trivial 1) (fun _ : Fin 1 => (4 : ℤ)) =
      Ring.inverse (lam (Ring.inverse v)) * lam (Ring.inverse v ^ 4) := by
    rw [surgeryValue_trivial_one, if_pos (by norm_num), if_neg (by norm_num), pow_one, pow_zero,
      Ring.inverse_one, mul_one]
    rfl
  refine ⟨⟨hS, 1, _, _, isPresentation_trivial_four_lens.1, h4⟩, ?_⟩
  intro ε
  rw [surgeryValue_trivial_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, surgeryValue_trivial_one_one _ _ hS.2.2.2.2, mul_one, h4]
  · rw [Units.val_neg, Units.val_one, surgeryValue_trivial_one_neg_one _ _ hS.2.2.2.1, mul_one, h4]

/-- Example of the sources' kind, with its values. For the double of the group of order two the
lens space given by the unknot with framing `m ≠ 0` has the invariant `2` for even and `1` for odd
`m`; for the real projective space, `m = 2`, this is not the invariant of the 3-sphere. -/
theorem isBottomTangleInvariant_toric (𝕜 : Type*) [CommRing 𝕜] [Invertible (2 : 𝕜)] {m : ℤ}
    (hm : m ≠ 0) :
    let R := Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜)
    let v := (⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
      KleinFour.genB 𝕜 * KleinFour.genA 𝕜)
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
      IsPresentation (trivial 1) (fun _ : Fin 1 => m) N oN ∧
        IsBottomTangleInvariant 𝕜 R v (coeffOne 𝕜 (ℤˣ × ℤˣ)) N oN
          (if Even m then 2 else 1) := by
  intro R v
  obtain ⟨N, iT, iC, iM, oN, hN⟩ := exists_isPresentation_trivial fun _ => m
  obtain ⟨hv, -, hl, hp, hq, -⟩ := surgeryValue_toric_trivial_one 𝕜
  exact ⟨N, iT, iC, iM, oN, hN, ⟨hv, isAdInvariant_of_commutative _, hl, hp, hq⟩,
    1, _, _, hN, surgeryValue_toric_trivial 𝕜 hm⟩

/-- The Hopf link. The clasp with both crossings changed and framings `0` presents the 3-sphere;
for the double of the group of order two its value is `1`, the invariant of the 3-sphere: the
integrals of `J_T` give `¼`, and the linking matrix has one eigenvalue of each sign, so that the
formula divides by `λ(v⁻¹) λ(v) = ¼`. -/
theorem isPresentation_claspNeg_toric (𝕜 : Type*) [CommRing 𝕜] [Invertible (2 : 𝕜)] :
    IsPresentation claspNeg (fun _ : Fin 2 => (0 : ℤ))
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
      surgeryValue 𝕜 (Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜))
        ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
          KleinFour.genB 𝕜 * KleinFour.genA 𝕜))
        (coeffOne 𝕜 (ℤˣ × ℤˣ)) claspNeg (fun _ : Fin 2 => (0 : ℤ)) = 1 := by
  refine ⟨⟨by decide, _, Diagram.Sliced.BottomClosureSanity.isClosureLink_claspNeg_complexHopf,
    Kirby.SurgerySanity.isSurgery_hopf_zero _ Kirby.coe_complexHopf_zero
      Kirby.coe_complexHopf_one rfl⟩, ?_⟩
  set R := Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜)
  set v := ((⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
    KleinFour.genB 𝕜 * KleinFour.genA 𝕜))
  have hR : R * R = 1 :=
    Bicharacter.rMatrix_mul_self _ _ (KleinFour.genA_mul_self 𝕜) (KleinFour.genB_mul_self 𝕜)
  have hJ : universalInvariant 𝕜 R v claspNeg 2 = universalInvariant 𝕜 R v clasp 2 := by
    rw [universalInvariant_claspNeg_eq_clasp R v v, ringInverse_eq_of_mul_eq_one hR hR,
      universalInvariant_clasp, universalInvariant_clasp, claspElement, claspElement,
      TensorProduct.comm_comm, mul_comm R]
  have hM : ∀ c : ℤ, c ≠ 0 →
      ((!![0, c; c, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).posInertia = 1 ∧
      ((!![0, c; c, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).negInertia = 1 := by
    intro c hc
    refine Matrix.posInertia_negInertia_of_card_two_of_det_neg ?_ (by simp) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simpa [Matrix.det_fin_two] using hc
  have e₁ : bottomLinkingMatrix clasp 2 = !![0, -1; -1, 0] := by decide
  have e₂ : bottomLinkingMatrix claspNeg 2 = !![0, 1; 1, 0] := by decide
  refine Eq.trans ?_ (surgeryValue_toric_clasp 𝕜)
  rw [surgeryValue_zero, surgeryValue_zero, e₁, e₂, (hM 1 one_ne_zero).1, (hM 1 one_ne_zero).2,
    (hM (-1) (by decide)).1, (hM (-1) (by decide)).2, hJ]

/-- The Hopf link with framings `0` gives the 3-sphere its invariant `1`, and the linking off the
diagonal is what makes it so. For the double of the group of order two the clasp with both
crossings changed presents the 3-sphere; its linking matrix has the entries `1` off the diagonal
and `0` on it, so one eigenvalue of each sign, and the formula divides the integrals
`(λ ⊗ λ)(J_T) = ¼` by `λ(v⁻¹) λ(v) = ¼`. Counting the signs on the framings alone, which are all
`0`, would leave `¼`, which is not `1` when `3` is invertible. -/
theorem isBottomTangleInvariant_hopfLink_toric (𝕜 : Type*) [CommRing 𝕜] [Invertible (2 : 𝕜)] :
    let R := Bicharacter.rMatrix 𝕜 (KleinFour.genA 𝕜) (KleinFour.genB 𝕜)
    let v := (⅟2 : 𝕜) • (1 + KleinFour.genB 𝕜 + KleinFour.genA 𝕜 -
      KleinFour.genB 𝕜 * KleinFour.genA 𝕜)
    let lam := coeffOne 𝕜 (ℤˣ × ℤˣ)
    bottomLinkingMatrix claspNeg 2 = !![0, 1; 1, 0] ∧
      ((bottomLinkingMatrix claspNeg 2).map (Int.cast : ℤ → ℝ)).posInertia = 1 ∧
      ((bottomLinkingMatrix claspNeg 2).map (Int.cast : ℤ → ℝ)).negInertia = 1 ∧
      IsPresentation claspNeg (fun _ : Fin 2 => (0 : ℤ))
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
      IsBottomTangleInvariant 𝕜 R v lam (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) 1 ∧
      Hopf.piTensorForm 𝕜 (fun _ : Fin 2 => lam) (universalInvariant 𝕜 R v claspNeg 2) =
        ⅟2 * ⅟2 := by
  intro R v lam
  have e : bottomLinkingMatrix claspNeg 2 = !![0, 1; 1, 0] := by decide
  have hM : ((bottomLinkingMatrix claspNeg 2).map (Int.cast : ℤ → ℝ)).posInertia = 1 ∧
      ((bottomLinkingMatrix claspNeg 2).map (Int.cast : ℤ → ℝ)).negInertia = 1 := by
    rw [e]
    refine Matrix.posInertia_negInertia_of_card_two_of_det_neg ?_ (by simp) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [Matrix.det_fin_two]
  obtain ⟨hP, hV⟩ := isPresentation_claspNeg_toric 𝕜
  obtain ⟨hv, -, hl, hp, hq, -⟩ := surgeryValue_toric_trivial_one 𝕜
  refine ⟨e, hM.1, hM.2, hP,
    ⟨⟨hv, isAdInvariant_of_commutative _, hl, hp, hq⟩, 2, _, _, hP, hV⟩, ?_⟩
  change surgeryValue 𝕜 R v lam claspNeg (fun _ : Fin 2 => (0 : ℤ)) = 1 at hV
  have h2 : Ring.inverse (⅟2 : 𝕜) = 2 :=
    ringInverse_eq_of_mul_eq_one (invOf_mul_self 2) (mul_invOf_self 2)
  rw [surgeryValue_zero, hM.1, hM.2, pow_one, pow_one, inverse_toric, coeffOne_toric, h2] at hV
  linear_combination (⅟2 * ⅟2 : 𝕜) * hV -
    Hopf.piTensorForm 𝕜 (fun _ : Fin 2 => lam) (universalInvariant 𝕜 R v claspNeg 2) *
      (2 * ⅟2 + 1) * (mul_invOf_self (2 : 𝕜))

/-- Values that see the orientation. For the group algebra of `ℤ/3` the lens space given by the
unknot with framing `3` has the invariant `1 + 2 ζ²`, and with framing `-3` it has `1 + 2 ζ`. -/
theorem isBottomTangleInvariant_cyclicThree {𝕜 : Type*} [CommRing 𝕜] [Invertible (3 : 𝕜)] {ζ : 𝕜}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    let R := CyclicThree.rMatrix 𝕜 ζ (CyclicThree.gen 𝕜)
    let v := ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
            (2 + ζ) • (CyclicThree.gen 𝕜 + CyclicThree.gen 𝕜 ^ 2)))
    let lam := coeffOne 𝕜 (Multiplicative (ZMod 3))
    (IsPresentation (trivial 1) (fun _ : Fin 1 => (3 : ℤ)) M o →
      IsBottomTangleInvariant 𝕜 R v lam M o (1 + 2 * ζ ^ 2)) ∧
    (IsPresentation (trivial 1) (fun _ : Fin 1 => (-3 : ℤ)) M o →
      IsBottomTangleInvariant 𝕜 R v lam M o (1 + 2 * ζ)) := by
  intro R v lam
  obtain ⟨hv, hl, hp, hq, -⟩ := surgeryValue_cyclicThree_kink hζ
  have hS : IsSurgeryForm 𝕜 R v lam :=
    ⟨hv, isAdInvariant_of_commutative _, hl, IsUnit.of_mul_eq_one _ hp,
      IsUnit.of_mul_eq_one _ hq⟩
  exact ⟨fun hN => ⟨hS, 1, _, _, hN, (surgeryValue_cyclicThree_trivial hζ).1⟩,
    fun hN => ⟨hS, 1, _, _, hN, (surgeryValue_cyclicThree_trivial hζ).2⟩⟩

/-- Example. A cocommutative case in which all presentations give the same value: for `R = 1 ⊗ 1`,
`v = 1` and a left integral with `λ(1) = 1` that is invariant under the adjoint action, every
manifold obtained by surgery on a bottom tangle has exactly the invariant `1`. -/
theorem isBottomTangleInvariant_one_one_iff (hv : IsRibbonElement k (1 : A ⊗[k] A) (1 : A))
    (had : IsAdInvariant k lam) (hlam : IsLeftIntegralOn k lam) (h1 : lam 1 = 1) (x : k) :
    IsBottomTangleInvariant k (1 : A ⊗[k] A) 1 lam M o x ↔
      (∃ (n : ℕ) (w : List (List Diagram.Elementary)) (f : Fin n → ℤ),
        IsPresentation w f M o) ∧ x = 1 := by
  have key : ∀ (n : ℕ) (w : List (List Diagram.Elementary)) (f : Fin n → ℤ),
      IsPresentation w f M o → surgeryValue k (1 : A ⊗[k] A) 1 lam w f = 1 := by
    rintro n w f ⟨-, K, hK, -⟩
    exact surgeryValue_one_one hK.1 h1 f
  refine ⟨fun h => ?_, fun ⟨⟨n, w, f, hp⟩, hx⟩ => ⟨⟨hv, had, hlam, ?_, ?_⟩, n, w, f, hp,
    (key n w f hp).trans hx.symm⟩⟩
  · obtain ⟨-, n, w, f, hp, rfl⟩ := h
    exact ⟨⟨n, w, f, hp⟩, key n w f hp⟩
  · rw [h1]; exact isUnit_one
  · rw [Ring.inverse_one, h1]; exact isUnit_one

/-- Positive example. For the ground field with `λ = id` the 3-sphere and a manifold presented by
the unknot with any framing have the invariant `1`. -/
theorem isBottomTangleInvariant_field (K : Type*) [Field K] (m : ℤ) :
    IsBottomTangleInvariant K (1 : K ⊗[K] K) 1 LinearMap.id
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 ∧
      ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
        (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
        IsPresentation (trivial 1) (fun _ : Fin 1 => m) N oN ∧
          IsBottomTangleInvariant K (1 : K ⊗[K] K) 1 LinearMap.id N oN 1 := by
  have hv : IsRibbonElement K (1 : K ⊗[K] K) (1 : K) :=
    sum_fin_one_one_tmul_one K ▸ isRibbonElement_field K
  have had : IsAdInvariant K (LinearMap.id : K →ₗ[K] K) := isAdInvariant_of_commutative _
  have hlam : IsLeftIntegralOn K (LinearMap.id : K →ₗ[K] K) := fun x => by simp
  refine ⟨(isBottomTangleInvariant_one_one_iff hv had hlam rfl 1).2
    ⟨⟨0, [], ![], isPresentation_nil _⟩, rfl⟩, ?_⟩
  obtain ⟨N, iT, iC, iM, oN, hN⟩ := exists_isPresentation_trivial fun _ => m
  exact ⟨N, iT, iC, iM, oN, hN,
    (isBottomTangleInvariant_one_one_iff hv had hlam rfl 1).2 ⟨⟨1, _, _, hN⟩, rfl⟩⟩

/-- Non-example. Where `v` is no ribbon element there is no invariant: `A = k = ℚ`, `v = 2`. -/
theorem not_isBottomTangleInvariant_rat (x : ℚ) :
    ¬ IsBottomTangleInvariant ℚ (1 : ℚ ⊗[ℚ] ℚ) (2 : ℚ) LinearMap.id M o x := fun h => by
  simpa using h.1.1.counit_eq

/-- Non-example. A form that is no left integral gives no invariant: the counit of the group
algebra of the group of order two, with `R = 1 ⊗ 1` and `v = 1`, takes the value `1` at both
normalising elements and the formula would give `1` everywhere. -/
theorem not_isBottomTangleInvariant_counit (x : ℚ) :
    ¬ IsBottomTangleInvariant ℚ (1 : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ) 1
        Coalgebra.counit M o x := fun h => by
  have h2 := (isLeftIntegralOn_groupAlgebra_iff _).1 h.1.2.2.1 (-1) (by decide)
  simp at h2

/-- Degenerate case. For the ribbon element `g` of the group algebra of the group of order two
`λ(g) = 0`, and there is no invariant. -/
theorem not_isBottomTangleInvariant_cyclicTwo (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜]
    (R : MonoidAlgebra 𝕜 ℤˣ ⊗[𝕜] MonoidAlgebra 𝕜 ℤˣ) (x : 𝕜) :
    ¬ IsBottomTangleInvariant 𝕜 R (MonoidAlgebra.of 𝕜 ℤˣ (-1)) (coeffOne 𝕜 ℤˣ) M o x := by
  refine fun h => not_isUnit_zero (M₀ := 𝕜) ?_
  have h1 := h.1.2.2.2.1
  rwa [MonoidAlgebra.of_apply, coeffOne_single, if_neg (by decide)] at h1

end Invariant

end Hennings.BottomTangleSanity
