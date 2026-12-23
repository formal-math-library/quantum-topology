/-
Arrays of fields made of exponentials of linear forms.
-/
import Canon.Lemmas.Analysis.FadingExponential
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Derivative
import Canon.Lemmas.FieldTheory.BV.Translation.Shift
import Canon.Lemmas.FurtherNotions.BV.PolyDifferential

/-!
# Exponential arrays of fields

The real parts of the complex multiples of `exp (j (ℓ - a))`, for a linear form `ℓ` on the points,
make an array of fields.  It is invariant under the translations that the form does not see, and
for growing `j` it fades on the points where the real part of the form is smaller than that of `a`.

## Main definitions

* `BVTheory.expArray`: exponential arrays.

## Main results

* `BVTheory.diagonalDeriv_expArray`, `BVTheory.eventually_norm_iteratedFDeriv_expArray_le`.
* `BVTheory.insertField_expArray`: a constant field in front of an exponential array.
-/

open scoped Manifold ContDiff Topology
open Filter FurtherNotions.PolyDifferential Set

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- The coefficients of an array in front of a complex number. -/
def coefficientMap (C : (Fin k → Fin E.size) → ℂ) : ℂ →L[ℝ] (Fin k → Fin E.size) → ℝ :=
  ContinuousLinearMap.pi fun α => Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (C α))

/-- The real parts of the multiples `C α` of the function `exp (j (ℓ - a))`. -/
def expArray (C : (Fin k → Fin E.size) → ℂ) (ℓ : (Fin k → EuclideanSpace ℝ (Fin n)) →L[ℝ] ℂ)
    (a : ℂ) (j : ℕ) : Kernel E k :=
  fun y => coefficientMap C (Complex.exp (((j : ℝ) : ℂ) * (ℓ y - a)))

variable (C : (Fin k → Fin E.size) → ℂ) (ℓ : (Fin k → EuclideanSpace ℝ (Fin n)) →L[ℝ] ℂ) (a : ℂ)
  (j : ℕ)

/-- The components of an exponential array. -/
theorem expArray_apply (y : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) :
    expArray C ℓ a j y α = (Complex.exp (((j : ℝ) : ℂ) * (ℓ y - a)) * C α).re :=
  rfl

/-- Exponential arrays are smooth. -/
theorem isSmoothKernel_expArray : IsSmoothKernel (expArray C ℓ a j) :=
  isSmoothKernel_iff_contDiff.2 ((coefficientMap C).contDiff.comp
    ((contDiff_const.mul (ℓ.contDiff.sub contDiff_const)).cexp))

variable {ℓ} in
/-- **Invariance** under the translations that the form does not see. -/
theorem diagonalDeriv_expArray {i : Fin n} (h : ℓ (fun _ => EuclideanSpace.single i 1) = 0) :
    diagonalDeriv i (expArray C ℓ a j) = 0 := by
  funext y
  have hf := (coefficientMap C).hasFDerivAt.comp y
    (((ℓ.hasFDerivAt (x := y)).sub_const a).const_mul ((j : ℝ) : ℂ)).cexp
  rw [diagonalDeriv, show expArray C ℓ a j = coefficientMap C ∘ fun y =>
    Complex.exp (((j : ℝ) : ℂ) * (ℓ y - a)) from rfl, hf.fderiv]
  simp [h]

variable {ℓ a} in
/-- **Fading** where the real part of the form stays below that of the bound. -/
theorem eventually_norm_iteratedFDeriv_expArray_le
    {L : Set (Fin k → EuclideanSpace ℝ (Fin n))} (hL : IsCompact L)
    (h : ∀ x ∈ L, (ℓ x).re < a.re) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ L, ‖iteratedFDeriv ℝ i (expArray C ℓ a j) x‖ ≤ ε :=
  eventually_norm_iteratedFDeriv_exp_le ℓ a (coefficientMap C) hL h i hε

/-- The derivative in one place multiplies the coefficients. -/
theorem slotDeriv_expArray (i : Fin k) (v : EuclideanSpace ℝ (Fin n)) :
    slotDeriv i v (expArray C ℓ a j) = expArray (fun α => j * ℓ (Pi.single i v) * C α) ℓ a j := by
  funext y α
  have hf := (coefficientMap C).hasFDerivAt.comp y
    (((ℓ.hasFDerivAt (x := y)).sub_const a).const_mul ((j : ℝ) : ℂ)).cexp
  rw [slotDeriv, show expArray C ℓ a j = coefficientMap C ∘ fun y =>
    Complex.exp (((j : ℝ) : ℂ) * (ℓ y - a)) from rfl, hf.fderiv, expArray_apply]
  refine congrArg Complex.re (?_ : Complex.exp _ * ((j : ℝ) * ℓ (Pi.single i v)) * C α = _)
  push_cast
  ring

/-- The places before the last ones. -/
def frontPlaces (k l : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (Fin k → V) →L[ℝ] Fin (k + l) → V :=
  ContinuousLinearMap.pi fun i => Fin.addCases (fun i => ContinuousLinearMap.proj i) (fun _ => 0) i

/-- With the last places fixed an exponential array stays one. -/
theorem firstSlice_expArray {l : ℕ} (C : (Fin (k + l) → Fin E.size) → ℂ)
    (ℓ : (Fin (k + l) → EuclideanSpace ℝ (Fin n)) →L[ℝ] ℂ) (z : Fin l → EuclideanSpace ℝ (Fin n))
    (δ : Fin l → Fin E.size) :
    firstSlice z δ (expArray C ℓ a j) = expArray (fun α => C (Fin.append α δ))
      (ℓ.comp (frontPlaces k l _)) (a - ℓ (Fin.append 0 z)) j := by
  funext x α
  have h : Fin.append x z = frontPlaces k l _ x + Fin.append (0 : Fin k → _) z := by
    funext i
    induction i using Fin.addCases <;> simp [frontPlaces]
  rw [firstSlice, expArray_apply, expArray_apply, h, map_add, ContinuousLinearMap.comp_apply,
    add_sub_assoc, ← neg_sub a, ← sub_eq_add_neg]

/-- **A constant field in front** of an exponential array. -/
theorem insertField_expArray (v : Fin E.size → ℝ) :
    insertField (fun _ => v) (expArray C ℓ a j) =
      expArray (fun α => v (α (Fin.castAdd k 0)) * C (α ∘ Fin.natAdd 1))
        (ℓ.comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd 1 i)))
          a j := by
  funext y α
  rw [insertField, expArray_apply, expArray_apply, ← Complex.re_ofReal_mul]
  exact congrArg Complex.re (mul_left_comm _ _ _)

end BVTheory
