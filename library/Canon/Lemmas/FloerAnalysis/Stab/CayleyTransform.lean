/-
Scaling almost complex structures that are tamed by a Hermitian form towards multiplication by `i`.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# Scaling a tamed complex structure towards `i`

On a finite-dimensional complex vector space `E` a real linear map `J` with square `-1` for which
`J + i` is invertible is `(1 + μ) i (1 + μ)⁻¹` for `μ = (J + i)⁻¹ (i - J)`, which anticommutes
with `i`.  When `B` is a real bilinear form, symmetric, positive and invariant under `i`, the
form `B (i v, w)` tames `J` exactly when `μ` shrinks the norm of `B`, a condition that survives
replacing `μ` by `t μ` for `0 ≤ t ≤ 1`.  The structures `(1 + t μ) i (1 + t μ)⁻¹` so join `J` to
`i` through tamed structures, smoothly in `(t, J)`, and commute with complex linear changes of
coordinates.

## Main results

* `FloerAnalysis.Scaling.scaleToI_mul_self`: the scaled structure squares to `-1`.
* `FloerAnalysis.Scaling.ofDeviation_pos`: the anticommuting `μ` that shrink the norm of `B`, a
  convex set, give tamed structures.
* `FloerAnalysis.Scaling.scaleToI_pos`: scaling keeps a structure tamed.
* `FloerAnalysis.Scaling.scaleToI_conj`: scaling commutes with complex linear isomorphisms.
* `FloerAnalysis.Scaling.contDiffAt_scaleToI`: the scaled structure is smooth in `(t, J)`.
-/

open scoped ContDiff

noncomputable section

namespace FloerAnalysis
namespace Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]

/-- Multiplication by `i` as a real linear map of a complex vector space. -/
abbrev mulI (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : E →L[ℝ] E :=
  (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

/-- The map `(J + i)⁻¹ (i - J)`, which measures how far `J` is from `i`. -/
def deviation (J : E →L[ℝ] E) : E →L[ℝ] E :=
  Ring.inverse (J + mulI E) * (mulI E - J)

/-- The endomorphism `(1 + μ) i (1 + μ)⁻¹` with the deviation `μ` from `i`. -/
def ofDeviation (μ : E →L[ℝ] E) : E →L[ℝ] E :=
  (1 + μ) * mulI E * Ring.inverse (1 + μ)

/-- The endomorphism `(1 + t μ) i (1 + t μ)⁻¹`, `μ` the deviation of `J` from `i`. -/
def scaleToI (t : ℝ) (J : E →L[ℝ] E) : E →L[ℝ] E :=
  ofDeviation (t • deviation J)

omit [FiniteDimensional ℝ E] in
/-- The square of multiplication by `i` is `-1`. -/
theorem mulI_mul_mulI : mulI E * mulI E = -1 := by
  ext v
  show Complex.I • Complex.I • v = -v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

omit [FiniteDimensional ℝ E] in
/-- The deviation of `i` from itself is zero. -/
theorem deviation_mulI : deviation (mulI E) = 0 := by
  rw [deviation, sub_self, mul_zero]

omit [FiniteDimensional ℝ E] in
/-- Scaling fixes multiplication by `i`. -/
theorem scaleToI_mulI (t : ℝ) : scaleToI t (mulI E) = mulI E := by
  rw [scaleToI, deviation_mulI, smul_zero, ofDeviation, add_zero, one_mul, Ring.inverse_one,
    mul_one]

omit [FiniteDimensional ℝ E] in
/-- Scaling by zero gives multiplication by `i`. -/
theorem scaleToI_zero (J : E →L[ℝ] E) : scaleToI 0 J = mulI E := by
  simp [scaleToI, ofDeviation]

omit [FiniteDimensional ℝ E] in
/-- For `J + i` invertible, `1 + μ` is `(J + i)⁻¹ (2 i)`. -/
theorem one_add_deviation {J : E →L[ℝ] E} (hu : IsUnit (J + mulI E)) :
    1 + deviation J = Ring.inverse (J + mulI E) * ((2 : ℝ) • mulI E) := by
  have h : Ring.inverse (J + mulI E) * (J + mulI E) = 1 := Ring.inverse_mul_cancel _ hu
  rw [deviation, ← h, ← mul_add]
  congr 1
  module

omit [FiniteDimensional ℝ E] in
/-- An endomorphism given by its deviation squares to `-1`. -/
theorem ofDeviation_mul_self {μ : E →L[ℝ] E} (hu : IsUnit (1 + μ)) :
    ofDeviation μ * ofDeviation μ = -1 := by
  set A := 1 + μ with hA
  calc A * mulI E * Ring.inverse A * (A * mulI E * Ring.inverse A)
      = A * mulI E * (Ring.inverse A * A) * mulI E * Ring.inverse A := by noncomm_ring
    _ = A * (mulI E * mulI E) * Ring.inverse A := by
        rw [Ring.inverse_mul_cancel _ hu]; noncomm_ring
    _ = -1 := by rw [mulI_mul_mulI, mul_neg, mul_one, neg_mul, Ring.mul_inverse_cancel _ hu]

omit [FiniteDimensional ℝ E] in
/-- The scaled structure squares to `-1`. -/
theorem scaleToI_mul_self {t : ℝ} {J : E →L[ℝ] E} (hu : IsUnit (1 + t • deviation J)) :
    scaleToI t J * scaleToI t J = -1 :=
  ofDeviation_mul_self hu

omit [FiniteDimensional ℝ E] in
/-- The inverse of `J + i` turns `i` into `J`. -/
theorem mul_inverse_add {J : E →L[ℝ] E} (hJ : J * J = -1) (hu : IsUnit (J + mulI E)) :
    J * Ring.inverse (J + mulI E) = Ring.inverse (J + mulI E) * mulI E := by
  have hc : (J + mulI E) * J = mulI E * (J + mulI E) := by
    rw [add_mul, mul_add, hJ, mulI_mul_mulI, add_comm]
  calc J * Ring.inverse (J + mulI E)
      = Ring.inverse (J + mulI E) * ((J + mulI E) * J) * Ring.inverse (J + mulI E) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (J + mulI E) * mulI E *
          ((J + mulI E) * Ring.inverse (J + mulI E)) := by
        rw [hc]; noncomm_ring
    _ = Ring.inverse (J + mulI E) * mulI E := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

omit [FiniteDimensional ℝ E] in
/-- The inverse of `J + i` turns `J` into `i`. -/
theorem inverse_add_mul {J : E →L[ℝ] E} (hJ : J * J = -1) (hu : IsUnit (J + mulI E)) :
    Ring.inverse (J + mulI E) * J = mulI E * Ring.inverse (J + mulI E) := by
  have hc : J * (J + mulI E) = (J + mulI E) * mulI E := by
    rw [add_mul, mul_add, hJ, mulI_mul_mulI, add_comm]
  calc Ring.inverse (J + mulI E) * J
      = Ring.inverse (J + mulI E) * (J * (J + mulI E)) * Ring.inverse (J + mulI E) := by
        rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    _ = (Ring.inverse (J + mulI E) * (J + mulI E)) * mulI E * Ring.inverse (J + mulI E) := by
        rw [hc]; noncomm_ring
    _ = mulI E * Ring.inverse (J + mulI E) := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

omit [FiniteDimensional ℝ E] in
/-- The deviation anticommutes with `i`. -/
theorem mulI_mul_deviation {J : E →L[ℝ] E} (hJ : J * J = -1) (hu : IsUnit (J + mulI E)) :
    mulI E * deviation J = -(deviation J * mulI E) := by
  rw [deviation, ← mul_assoc, ← inverse_add_mul hJ hu, mul_assoc, mul_assoc, ← mul_neg]
  congr 1
  rw [mul_sub, sub_mul, hJ, mulI_mul_mulI]
  noncomm_ring

omit [FiniteDimensional ℝ E] in
/-- A structure with `J + i` invertible intertwines `i` through `1 + μ`. -/
theorem mul_one_add_deviation {J : E →L[ℝ] E} (hJ : J * J = -1) (hu : IsUnit (J + mulI E)) :
    J * (1 + deviation J) = (1 + deviation J) * mulI E := by
  rw [one_add_deviation hu, ← mul_assoc, mul_inverse_add hJ hu, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, mul_assoc]

omit [FiniteDimensional ℝ E] in
/-- `1 + μ` is invertible with `J + i`. -/
theorem isUnit_one_add_deviation {J : E →L[ℝ] E} (hu : IsUnit (J + mulI E)) :
    IsUnit (1 + deviation J) := by
  rw [one_add_deviation hu]
  refine hu.ringInverse.mul ?_
  refine ⟨⟨(2 : ℝ) • mulI E, (-(1 / 2) : ℝ) • mulI E, ?_, ?_⟩, rfl⟩ <;>
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mulI_mul_mulI] <;> module

omit [FiniteDimensional ℝ E] in
/-- Scaling by one gives back the structure. -/
theorem scaleToI_one {J : E →L[ℝ] E} (hJ : J * J = -1) (hu : IsUnit (J + mulI E)) :
    scaleToI 1 J = J := by
  rw [scaleToI, one_smul, ofDeviation, ← mul_one_add_deviation hJ hu, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_one_add_deviation hu), mul_one]

/-- An injective endomorphism of a finite-dimensional space is a unit. -/
theorem isUnit_of_injective {A : E →L[ℝ] E} (h : Function.Injective A) : IsUnit A := by
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (A : E →ₗ[ℝ] E) h).toContinuousLinearEquiv
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ E).symm e, ContinuousLinearMap.ext fun v => rfl⟩

section Form

variable (B : E →L[ℝ] E →L[ℝ] ℝ)

/-- A structure tamed by the form `B (i v, w)` of a positive form `B` has `J + i` invertible. -/
theorem isUnit_add_mulI_of_pos (hpos : ∀ v, v ≠ 0 → 0 < B v v) {J : E →L[ℝ] E}
    (hJ : ∀ v, v ≠ 0 → 0 < B (Complex.I • v) (J v)) : IsUnit (J + mulI E) := by
  refine isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  by_contra h
  have hJv : J v = -(Complex.I • v) := eq_neg_of_add_eq_zero_left hv
  have h1 := hJ v h
  rw [hJv, map_neg] at h1
  exact absurd h1 (not_lt.2 (neg_nonpos.2
    (hpos _ (smul_ne_zero Complex.I_ne_zero h)).le))

variable (hsymm : ∀ v w, B v w = B w v)
  (hI : ∀ v w, B (Complex.I • v) (Complex.I • w) = B v w) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
  {J : E →L[ℝ] E} (hJsq : J * J = -1) (hJ : ∀ v, v ≠ 0 → 0 < B (Complex.I • v) (J v))

include hsymm hI hpos hJsq hJ in
/-- The deviation of a tamed structure shrinks the norm of the form. -/
theorem deviation_lt {a : E} (ha : a ≠ 0) : B (deviation J a) (deviation J a) < B a a := by
  have hu := isUnit_add_mulI_of_pos B hpos hJ
  obtain ⟨u, hu1⟩ := isUnit_one_add_deviation hu
  have hne : a + deviation J a ≠ 0 := fun h => ha (by
    have h1 : (u⁻¹ : (E →L[ℝ] E)ˣ).val ((u : E →L[ℝ] E) a) = a :=
      ContinuousLinearMap.ext_iff.1 u.inv_mul a
    rw [← h1, hu1]
    show _ = 0
    rw [show (1 + deviation J) a = a + deviation J a from rfl, h, map_zero])
  have hJv : J (a + deviation J a) = Complex.I • (a - deviation J a) := by
    have h1 := ContinuousLinearMap.ext_iff.1 (mul_one_add_deviation hJsq hu) a
    have h2 : Complex.I • deviation J a = -(deviation J (Complex.I • a)) :=
      ContinuousLinearMap.ext_iff.1 (mulI_mul_deviation hJsq hu) a
    rw [smul_sub, h2, sub_neg_eq_add]
    exact h1
  have h := hJ _ hne
  rw [hJv, hI] at h
  simp only [map_add, map_sub, add_apply, hsymm (deviation J a) a] at h
  linarith

/-- A map that shrinks the norm of the form leaves `1 + μ` invertible. -/
theorem isUnit_one_add_of_lt {μ : E →L[ℝ] E} (hlt : ∀ a, a ≠ 0 → B (μ a) (μ a) < B a a) :
    IsUnit (1 + μ) := by
  refine isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
  by_contra h
  have ha' : a = -μ a := eq_neg_of_add_eq_zero_left ha
  have h2 : B a a = B (μ a) (μ a) := by
    conv_lhs => rw [ha']
    simp
  exact (hlt a h).ne h2.symm

include hsymm hI in
/-- An anticommuting map that shrinks the norm of the form gives a tamed structure. -/
theorem ofDeviation_pos {μ : E →L[ℝ] E} (hμ : mulI E * μ = -(μ * mulI E))
    (hlt : ∀ a, a ≠ 0 → B (μ a) (μ a) < B a a) {v : E} (hv : v ≠ 0) :
    0 < B (Complex.I • v) (ofDeviation μ v) := by
  have hA := isUnit_one_add_of_lt B hlt
  set a := Ring.inverse (1 + μ) v with ha
  have hva : a + μ a = v := ContinuousLinearMap.ext_iff.1 (Ring.mul_inverse_cancel _ hA) v
  have hane : a ≠ 0 := fun h => hv (by rw [← hva, h]; simp)
  have hs : ofDeviation μ v = Complex.I • (a - μ a) := by
    have h2 : Complex.I • μ a = -(μ (Complex.I • a)) := ContinuousLinearMap.ext_iff.1 hμ a
    rw [smul_sub, h2, sub_neg_eq_add]
    rfl
  rw [hs, hI, ← hva]
  simp only [map_add, map_sub, add_apply, hsymm (μ a) a]
  linarith [hlt a hane]

include hsymm hI hpos hJsq hJ in
/-- The scaled deviation shrinks the norm of the form for `0 ≤ t ≤ 1`. -/
theorem smul_deviation_lt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a : E} (ha : a ≠ 0) :
    B ((t • deviation J) a) ((t • deviation J) a) < B a a := by
  have h1 := deviation_lt B hsymm hI hpos hJsq hJ ha
  simp only [smul_apply, map_smul, smul_eq_mul]
  have h0 : (0 : ℝ) ≤ B (deviation J a) (deviation J a) := by
    by_cases h : deviation J a = 0
    · simp [h]
    · exact (hpos _ h).le
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1 ht.2 : t ^ 2 ≤ 1) h0]

include hsymm hI hpos hJsq hJ in
/-- The scaled deviation leaves `1 + t μ` invertible for `0 ≤ t ≤ 1`. -/
theorem isUnit_one_add_smul_deviation {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (1 + t • deviation J) :=
  isUnit_one_add_of_lt B fun _ ha =>
    smul_deviation_lt B hsymm hI hpos hJsq hJ ht ha

include hsymm hI hpos hJsq hJ in
/-- **Scaling keeps a structure tamed.** -/
theorem scaleToI_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {v : E} (hv : v ≠ 0) :
    0 < B (Complex.I • v) (scaleToI t J v) := by
  refine ofDeviation_pos B hsymm hI ?_
    (fun _ ha => smul_deviation_lt B hsymm hI hpos hJsq hJ ht ha) hv
  rw [mul_smul_comm, mulI_mul_deviation hJsq (isUnit_add_mulI_of_pos B hpos hJ), smul_mul_assoc,
    smul_neg]

end Form

section Conjugation

variable (u : (E →L[ℝ] E)ˣ) (hu : (u : E →L[ℝ] E) * mulI E = mulI E * u) {J : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
include hu in
/-- A unit that commutes with `i` fixes `i` under conjugation. -/
theorem conj_mulI : (u : E →L[ℝ] E) * mulI E * (↑u⁻¹ : E →L[ℝ] E) = mulI E := by
  rw [hu, mul_assoc, u.mul_inv, mul_one]

omit [NormedSpace ℂ E] [FiniteDimensional ℝ E] in
/-- The inverse of a conjugate is the conjugate of the inverse. -/
theorem inverse_conj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : (F →L[ℝ] F)ˣ)
    {A : F →L[ℝ] F} (hA : IsUnit A) :
    Ring.inverse ((a : F →L[ℝ] F) * A * (↑a⁻¹ : F →L[ℝ] F)) =
      (a : F →L[ℝ] F) * Ring.inverse A * (↑a⁻¹ : F →L[ℝ] F) := by
  obtain ⟨b, rfl⟩ := hA
  have h1 : ((a : F →L[ℝ] F) * ↑b * (↑a⁻¹ : F →L[ℝ] F)) = ↑(a * b * a⁻¹) := rfl
  rw [h1, Ring.inverse_unit, Ring.inverse_unit]
  simp [mul_assoc]

omit [FiniteDimensional ℝ E] in
include hu in
/-- The deviation commutes with conjugation by a unit that commutes with `i`. -/
theorem deviation_conj (hJ : IsUnit (J + mulI E)) :
    deviation ((u : E →L[ℝ] E) * J * (↑u⁻¹ : E →L[ℝ] E)) =
      (u : E →L[ℝ] E) * deviation J * (↑u⁻¹ : E →L[ℝ] E) := by
  have hadd : (u : E →L[ℝ] E) * J * (↑u⁻¹ : E →L[ℝ] E) + mulI E =
      (u : E →L[ℝ] E) * (J + mulI E) * (↑u⁻¹ : E →L[ℝ] E) := by
    rw [mul_add, add_mul, conj_mulI u hu]
  have hsub : mulI E - (u : E →L[ℝ] E) * J * (↑u⁻¹ : E →L[ℝ] E) =
      (u : E →L[ℝ] E) * (mulI E - J) * (↑u⁻¹ : E →L[ℝ] E) := by
    rw [mul_sub, sub_mul, conj_mulI u hu]
  rw [deviation, deviation, hadd, hsub, inverse_conj u hJ]
  simp [mul_assoc]

omit [FiniteDimensional ℝ E] in
include hu in
/-- Scaling commutes with a real linear isomorphism that commutes with `i`. -/
theorem scaleToI_conj (t : ℝ) (hJ : IsUnit (J + mulI E)) (ht : IsUnit (1 + t • deviation J)) :
    scaleToI t ((u : E →L[ℝ] E) * J * (↑u⁻¹ : E →L[ℝ] E)) =
      (u : E →L[ℝ] E) * scaleToI t J * (↑u⁻¹ : E →L[ℝ] E) := by
  have hone : 1 + t • deviation ((u : E →L[ℝ] E) * J * (↑u⁻¹ : E →L[ℝ] E)) =
      (u : E →L[ℝ] E) * (1 + t • deviation J) * (↑u⁻¹ : E →L[ℝ] E) := by
    rw [deviation_conj u hu hJ, mul_add, add_mul, mul_one, u.mul_inv, mul_smul_comm,
      smul_mul_assoc]
  rw [scaleToI, scaleToI, ofDeviation, ofDeviation, hone, inverse_conj u ht]
  conv_lhs => rw [← conj_mulI u hu]
  simp [mul_assoc]

end Conjugation

/-- The structure given by a deviation is smooth in it where `1 + μ` is invertible. -/
theorem contDiffAt_ofDeviation {μ : E →L[ℝ] E} (hμ : IsUnit (1 + μ)) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (ofDeviation (E := E)) μ := by
  obtain ⟨a, ha⟩ := hμ
  have hinv : ContDiffAt ℝ n (Ring.inverse (M₀ := E →L[ℝ] E)) (1 + μ) := by
    rw [← ha]
    exact a.contDiffAt_ringInverse
  have hA : ContDiffAt ℝ n (fun m : E →L[ℝ] E => 1 + m) μ := contDiffAt_const.add contDiffAt_id
  have hAi : ContDiffAt ℝ n (fun m : E →L[ℝ] E => Ring.inverse (1 + m)) μ :=
    ContDiffAt.comp μ (g := Ring.inverse (M₀ := E →L[ℝ] E)) (f := fun m : E →L[ℝ] E => 1 + m)
      hinv hA
  exact (hA.clm_comp contDiffAt_const).clm_comp hAi

/-- The deviation is smooth where `J + i` is invertible. -/
theorem contDiffAt_deviation {J : E →L[ℝ] E} (hJ : IsUnit (J + mulI E)) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (deviation (E := E)) J := by
  obtain ⟨u, hu⟩ := hJ
  have hinv : ContDiffAt ℝ n (Ring.inverse (M₀ := E →L[ℝ] E)) (J + mulI E) := by
    rw [← hu]
    exact u.contDiffAt_ringInverse
  have hsum : ContDiffAt ℝ n (fun K : E →L[ℝ] E => K + mulI E) J :=
    contDiffAt_id.add contDiffAt_const
  have hR : ContDiffAt ℝ n (fun K : E →L[ℝ] E => Ring.inverse (K + mulI E)) J :=
    ContDiffAt.comp J (g := Ring.inverse (M₀ := E →L[ℝ] E))
      (f := fun K : E →L[ℝ] E => K + mulI E) hinv hsum
  exact hR.clm_comp ((contDiffAt_const (c := mulI E)).sub contDiffAt_id)

/-- **The scaled structure is smooth in `(t, J)`** where both inverses exist. -/
theorem contDiffAt_scaleToI {t : ℝ} {J : E →L[ℝ] E} (hJ : IsUnit (J + mulI E))
    (ht : IsUnit (1 + t • deviation J)) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun p : ℝ × (E →L[ℝ] E) => scaleToI p.1 p.2) (t, J) := by
  have hD : ContDiffAt ℝ n (fun p : ℝ × (E →L[ℝ] E) => deviation p.2) (t, J) :=
    ContDiffAt.comp (t, J) (g := deviation (E := E)) (f := fun p : ℝ × (E →L[ℝ] E) => p.2)
      (contDiffAt_deviation hJ) contDiffAt_snd
  have hsm : ContDiffAt ℝ n (fun p : ℝ × (E →L[ℝ] E) => p.1 • deviation p.2) (t, J) :=
    contDiffAt_fst.smul hD
  exact ContDiffAt.comp (t, J) (g := ofDeviation (E := E))
    (f := fun p : ℝ × (E →L[ℝ] E) => p.1 • deviation p.2) (contDiffAt_ofDeviation ht) hsm

end Scaling
end FloerAnalysis
