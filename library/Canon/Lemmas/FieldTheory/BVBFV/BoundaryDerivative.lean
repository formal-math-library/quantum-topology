/-
The exterior derivative of boundary fields as a map given by components.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.FieldTheory.BVBFV.GradedLinearMap
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian

/-!
# The derivative of boundary fields

The vector field of the boundary operator sends each homogeneous part to one part, so it is given by
components, and the operator is computed from them.

## Main definitions

* `BVBFV.boundaryDerivative P`: the vector field `t β ↦ (-1) ^ |t| t dβ`, given by components.

## Main results

* `BVBFV.abelianBoundaryOperator_eq`: the boundary operator is its derivation.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The vector field `t β ↦ (-1) ^ |t| t dβ` on the fields, zero on residual fields `V`, given by
components. -/
def boundaryDerivative (P : PolarisedManifold n) :
    GradedMap ((GradedSpace.ofDegrees V).prod (boundaryFields P))
      ((GradedSpace.ofDegrees V).prod (boundaryFields P)) (-1) where
  components
    | Sum.inl _ => []
    | Sum.inr (Sum.inl q) => [⟨Sum.inr (Sum.inl (q + 1)),
        ((((1 : ℤ) - q).negOnePow : ℤˣ) : ℤ) • formsOnDeriv P P.aPart P.isClopen_aPart q⟩]
    | Sum.inr (Sum.inr q) => [⟨Sum.inr (Sum.inr (q + 1)),
        ((((n : ℤ) - 1 - q).negOnePow : ℤˣ) : ℤ) •
          formsOnDeriv P P.bPart P.isClopen_aPart.compl q⟩]
  degree_eq
    | Sum.inl _, _, hc => by simp at hc
    | Sum.inr (Sum.inl q), c, hc => by
      obtain rfl := List.mem_singleton.1 hc
      show (1 : ℤ) - (q + 1 : ℕ) = 1 - q + -1
      push_cast; ring
    | Sum.inr (Sum.inr q), c, hc => by
      obtain rfl := List.mem_singleton.1 hc
      show (n : ℤ) - 1 - (q + 1 : ℕ) = n - 1 - q + -1
      push_cast; ring

/-- The derivation given by a linear vector field is linear. -/
theorem GradedLinearMap.derivation_smul_add {W : GradedSpace} {R : Type} [CommRing R] {s : ℤ}
    (L : GradedLinearMap W W s) (c : R) (f g : List W.Point → R) :
    L.derivation (c • f + g) = c • L.derivation f + L.derivation g := by
  funext l
  induction l generalizing f g with
  | nil => simp [GradedLinearMap.derivation]
  | cons x l ih =>
    have h : L.sumImage x (fun y => c * f (y :: l) + g (y :: l)) =
        c * L.sumImage x (fun y => f (y :: l)) + L.sumImage x fun y => g (y :: l) :=
      Finset.sum_add_distrib.trans (congrArg (· + _) (Finset.mul_sum ..).symm)
    refine (congrArg₂ (fun a b => a + koszulSign R s (W.degree x.1) * b) h
      (ih (fun k => f (x :: k)) fun k => g (x :: k))).trans ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, GradedLinearMap.derivation]
    ring

theorem linear_boundaryDerivative (P : PolarisedManifold n) :
    (boundaryDerivative (V := V) P).linear = boundaryVectorField P := by
  refine congrArg GradedLinearMap.mk (funext fun i => ?_)
  rcases i with i | q | q
  · rfl
  · exact add_zero (toDegreePart _ _ _)
  · exact add_zero (toDegreePart _ _ _)

/-- The values of a function at the image of a vector, for one that vanishes at zero. -/
theorem sumImage_boundaryVectorField (P : PolarisedManifold n) {R : Type} [CommRing R]
    {g : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → R}
    (hg : ∀ i : (boundaryFields P).Index, g ⟨Sum.inr i, (0 : (boundaryFields P).space i)⟩ = 0)
    (x : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    (boundaryVectorField P).sumImage x g = (((boundaryDerivative P).apply x).map g).sum := by
  classical
  have h := fun (i : (boundaryFields P).Index) v hi => DFinsupp.sum_single_index
    (i := (⟨Sum.inr i, hi⟩ : {i // ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree i =
      ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x.1 + -1}))
    (b := v) (h := fun i v => g ⟨i.1, v⟩) (hg i)
  obtain ⟨i | q | q, v⟩ := x
  · exact DFinsupp.sum_zero_index
  · exact (h (Sum.inl (q + 1)) _ _).trans (add_zero _).symm
  · exact (h (Sum.inr (q + 1)) _ _).trans (add_zero _).symm

/-- **The boundary operator** is a multiple of the derivation of the derivative of fields. -/
theorem abelianBoundaryOperator_eq (P : PolarisedManifold n) (ħ : ℝ)
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : f ∈ formalFunctions _ ℂ) :
    abelianBoundaryOperator P ħ f =
      (Complex.I * ħ * (-1) ^ (n + 1)) • derivation (boundaryDerivative P) f := by
  rw [abelianBoundaryOperator, ← linear_boundaryDerivative, GradedMap.derivation_linear _ hf]

variable {P : PolarisedManifold n} {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {ħ : ℝ}

/-- The quantum operator is linear. -/
theorem quantumOperator_smul_add (hb : IsOddSymplectic b) (c : ℂ)
    (f f' : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    quantumOperator b ħ (c • f + f') = c • quantumOperator b ħ f + quantumOperator b ħ f' := by
  rw [quantumOperator, laplacian_add hb, laplacian_smul hb, abelianBoundaryOperator,
    GradedLinearMap.derivation_smul_add, quantumOperator, quantumOperator, abelianBoundaryOperator,
    abelianBoundaryOperator]
  module

/-- The quantum operator is additive. -/
theorem quantumOperator_add (hb : IsOddSymplectic b)
    (f f' : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    quantumOperator b ħ (f + f') = quantumOperator b ħ f + quantumOperator b ħ f' := by
  simpa using quantumOperator_smul_add hb 1 f f'

/-- The quantum operator is homogeneous. -/
theorem quantumOperator_smul (hb : IsOddSymplectic b) (ħ : ℝ) (c : ℂ)
    (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    quantumOperator b ħ (c • f) = c • quantumOperator b ħ f := by
  simpa [sub_smul] using quantumOperator_smul_add (ħ := ħ) hb (c - 1) f f

end BVBFV
