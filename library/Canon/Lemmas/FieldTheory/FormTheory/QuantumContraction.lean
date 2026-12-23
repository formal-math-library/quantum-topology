/-
Contractions with vector fields act on the quantum observables of a free theory of forms.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Free.Derivation
import Canon.Lemmas.FieldTheory.BV.Quantum.Free.Differential
import Canon.Lemmas.FieldTheory.FormTheory.Scales

/-!
# Contractions act on quantum observables

The contraction with a vector field that annihilates the propagators, for instance with a constant
or with a radial one, acts on the quantum observables of a free theory of forms by a derivation of
degree minus one.  Its commutator with the differential is the Lie derivative and, in the next order
of `ħ`, the contraction with the image of the kernel of the BV Laplacian.

## Main definitions

* `BVTheory.PairedForms.derivation`: the derivation.

## Main results

* `BVTheory.PairedForms.isScaleDerivation_derivation`
* `BVTheory.PairedForms.scaleDifferential_derivation`: the commutator.
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples Set Filter

noncomputable section

namespace BVTheory.PairedForms

variable {n N : ℕ} (X : PairedForms n (Fin N)) {v : Rn n → Rn n} (hv : ContDiff ℝ ∞ v)

/-- The derivation that the contraction with a vector field makes on sequences of coefficients. -/
def derivation (v : Rn n → Rn n) : Jet X.fields →ₗ[ℝ] Jet X.fields :=
  affineDerivation 0 (X.contraction v)

include hv

theorem isOddFieldMap_contraction : IsOddFieldMap (-1) (X.contraction v) :=
  (X.isFieldOperator_contraction hv).isOddFieldMap odd_neg_one

/-- **Contractions that annihilate the propagators act on the quantum observables.** -/
theorem isScaleDerivation_derivation
    (h : ∀ σ τ, ∑ j, applyAt 1 (X.contraction v) j (X.propagator σ τ) = 0) :
    X.quantisation.IsScaleDerivation (fun j : ℕ => X.scale (-j)) (-1) fun _ => X.derivation v :=
  X.gaugeFixing.isScaleDerivation_affineDerivation rfl (X.isFieldOperator_contraction hv)
    odd_neg_one fun j P hP => by
      rw [hP.eq (X.isPropagatorDifference_propagator _ _)]
      exact h _ _

/-- Contractions anticommute. -/
theorem derivation_derivation {v' : Rn n → Rn n} (hv' : ContDiff ℝ ∞ v') {p : ℤ} {Y : Jet X.fields}
    (hY : IsClassicalObservable univ p Y) :
    X.derivation v (X.derivation v' Y) = -X.derivation v' (X.derivation v Y) :=
  eq_neg_of_add_eq_zero_left <|
    (X.isOddFieldMap_contraction hv).isOddAffineField.affineDerivation_anticomm_eq_zero hY
      (X.isOddFieldMap_contraction hv').isOddAffineField
      (by rw [(X.isOddFieldMap_contraction hv).isProperFieldMap.map_zero,
        (X.isOddFieldMap_contraction hv').isProperFieldMap.map_zero, add_zero])
      fun _ _ => funext fun _ => X.contractMap_anticomm _ _ _

/-- **The commutator of the contraction with the differential** at a scale. -/
theorem scaleDifferential_derivation {p : ℤ} {Y : Series X.fields}
    (hY : ∀ i, IsClassicalObservable univ p (Y i)) (σ : ℝ) (i : ℕ) {m : ℕ} {w : Kernel X.fields m}
    (hw : IsSmoothKernel w) :
    scaleDifferential X.deRham (X.regularised σ) 0 (fun i => X.derivation v (Y i)) i m w +
        X.derivation v (scaleDifferential X.deRham (X.regularised σ) 0 Y i) m w =
      -∑ j, Y i m (applyAt 0 (X.lieDeriv v) j w) +
        shiftSeq (observableContract (∑ j, applyAt 1 (X.contraction v) j (X.regularised σ))) Y i
          m w := by
  have hK := X.isRegularisedKernel_regularised σ
  have hKe : ∀ x α, X.fields.wordDegree α ≠ 1 → X.regularised σ x α = 0 := fun x _ =>
    hK.apply_of_wordDegree_ne x
  have hQ := X.isEllipticComplex_deRham.isFieldOperator
  have h1 := scaleDifferential_commutator hK.1 hK.isProper hKe hY (hQ.isOddFieldMap odd_one)
    (X.isOddFieldMap_contraction hv) i m hw
  have h2 (j : Fin m) := applyAt_congr_op (fun u hu =>
    (add_comm (X.deRham (X.contraction v u)) _).trans
      (X.contraction_deRham_add hv (contMDiff_iff_contDiff.1 hu))) 0 j hw
  have h3 : (fun i => X.derivation v (Y i)) =
      fun i => observableDerivation (X.contraction v) (Y i) :=
    funext fun i => affineDerivation_zero_left _ (hY i)
  have h4 : IsClassicalObservable univ (p + 1)
      (scaleDifferential X.deRham (X.regularised σ) 0 Y i) :=
    isClassicalObservable_of_coeff fun m => scaleDifferential_mem hQ hK.1 hK.isProper hKe
      (isInteraction_zero_series _) (fun j => (hY j).coeff) i m
  simp only [h2] at h1
  rw [h3, derivation, affineDerivation_zero_left _ h4, h1]

end BVTheory.PairedForms
