import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.StandardSmooth

/-!
# Affine space is smooth

`𝔸(n; S) ⟶ S` is smooth of relative dimension the number of coordinates.

## Main results

* `Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial`: the polynomial algebra.
* `AlgebraicGeometry.AffineSpace.smoothOfRelativeDimension_over`: affine space.
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

universe u

namespace Algebra

/-- A polynomial algebra in finitely many variables is standard smooth of relative dimension the
number of variables. -/
theorem isStandardSmoothOfRelativeDimension_mvPolynomial (R : Type u) [CommRing R] (n : Type*)
    [Finite n] : IsStandardSmoothOfRelativeDimension (Nat.card n) R (MvPolynomial n R) := by
  let P : SubmersivePresentation R (MvPolynomial n R) n PEmpty.{1} :=
    { toGenerators := Generators.mvPolynomial R n
      relation := PEmpty.elim
      span_range_relation_eq_ker := by
        rw [Set.range_eq_empty, Ideal.span_empty, Generators.ker_eq_ker_aeval_val]
        ext x
        simp [Generators.mvPolynomial]
      map := PEmpty.elim
      map_inj := fun a => a.elim
      jacobian_isUnit := by
        classical
        simp [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det] }
  exact P.isStandardSmoothOfRelativeDimension (by simp [Presentation.dimension])

end Algebra

namespace AlgebraicGeometry.AffineSpace

/-- Affine space is smooth of relative dimension the number of coordinates. -/
theorem smoothOfRelativeDimension_over (n : Type u) [Finite n] (S : Scheme.{u}) :
    SmoothOfRelativeDimension (Nat.card n) (𝔸(n; S) ↘ S) := by
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  have hs := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (Nat.card n)
  have := @MorphismProperty.IsStableUnderBaseChange.respectsIso _ _ _ hs
  have hC : SmoothOfRelativeDimension (Nat.card n)
      (Spec.map (CommRingCat.ofHom (C : ULift.{u} ℤ →+* MvPolynomial n (ULift.{u} ℤ)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Nat.card n)),
      CommRingCat.hom_ofHom, ← algebraMap_eq]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2
        (Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial _ _))
  have hT : SmoothOfRelativeDimension (Nat.card n)
      (terminal.from (Spec (CommRingCat.of (MvPolynomial n (ULift.{u} ℤ))))) := by
    rw [← terminal.comp_from (Spec.map (CommRingCat.ofHom
        (C : ULift.{u} ℤ →+* MvPolynomial n (ULift.{u} ℤ)))),
      MorphismProperty.cancel_right_of_respectsIso
        (P := @SmoothOfRelativeDimension.{u} (Nat.card n))]
    exact hC
  exact hs.of_isPullback (IsPullback.of_hasPullback _ _).flip hT

end AlgebraicGeometry.AffineSpace

end
