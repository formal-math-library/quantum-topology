/-
The vector fields that give the translations at a special scale of the theory of a weighted algebra.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.KernelField
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Ball
import Canon.Lemmas.FieldTheory.WeightedAlgebra.GaugeFixing
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Homotopy

/-!
# Translations at a special scale

In the theory of a weighted algebra with translation ghosts the derivative along an axis is the
commutator of the differential with a derivation and the bracket with a constant.  At the scale of
radius `r` a potential over balls enters the derivation.

## Main definitions

* `BVTheory.WeightedAlgebra.TranslationGhosts.scaleOp`: the derivation at the scale of radius `r`.
* `BVTheory.WeightedAlgebra.TranslationGhosts.IsCompatible`: contractions that are compatible with
  the constants and the derivations.
-/

open scoped ContDiff Matrix
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential FurtherNotions.ClassicalObservables

noncomputable section

namespace BVTheory.WeightedAlgebra.TranslationGhosts

variable {n : ℕ} {A : WeightedAlgebra (n + 1)} (G : A.TranslationGhosts) (K : A.Contractions)

/-- The matrix of the product with a constant. -/
def ghostMatrix (i : Fin (n + 1)) : Matrix (Fin A.size) (Fin A.size) ℝ :=
  .of fun a c => ∑ b, G.ghost i b * A.mul b c a

/-- The bracket with minus the constant: minus the product with it after the derivative in the
first coordinate. -/
def ghostOp (i : Fin (n + 1)) : FieldOp A.fields :=
  fun u x => -(G.ghostMatrix i *ᵥ partialDeriv 0 u x)

/-- Contractions that are compatible with the constants and the derivations. -/
structure IsCompatible : Prop where
  matrix_anticomm : ∀ i j, G.matrix i * K.matrix j + K.matrix j * G.matrix i = 0
  ghostMatrix_comm : ∀ i j, G.ghostMatrix i * K.matrix j = K.matrix j * G.ghostMatrix i
  /-- The derivations preserve the counit. -/
  sum_der_counit : ∀ i b, ∑ a, G.der i b a * A.counit a = 0

/-- The linear part of the vector field at the scale of radius `r`. -/
def scaleOp (i : Fin (n + 1)) (r : ℝ) : FieldOp A.fields :=
  matrixOp (G.matrix i) + (K.gaugeOp ∘ ballPotential r ∘ G.ghostOp i : FieldOp A.fields)

/-- The quadratic functional that the constant makes of the interaction. -/
def ghostTerm (i : Fin (n + 1)) : Jet A.fields := fun m => onSmooth fun w =>
  (toClassicalTheory A.theory).interaction (1 + m)
    (insertField (fun _ a => -G.ghost i a) (BVTheory.parity w))

end BVTheory.WeightedAlgebra.TranslationGhosts
