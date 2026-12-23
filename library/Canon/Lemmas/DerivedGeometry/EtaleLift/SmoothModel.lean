import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardModel
import Mathlib.RingTheory.RingHom.StandardSmooth

/-!
# Models of standard smooth algebras

A standard smooth algebra over `H₀(A)` is étale over a polynomial algebra, so it is `H₀` of a flat
extension of `A`: free variables of degree zero followed by square cells with invertible Jacobian.

## Main results

* `CommDGAlgCat.exists_standard_smooth_model`: the models.
-/

universe u

open CategoryTheory DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

/-- **Models of standard smooth algebras.** -/
theorem exists_standard_smooth_model {B₀ : Type u} [CommRing B₀] (φ : A.homologyZero →+* B₀)
    (hφ : φ.IsStandardSmooth) :
    ∃ (d n : ℕ) (f : Fin n → MvPolynomial (Fin n) (zeroCycles (adjoinVariables A (Fin d))))
      (E : CommDGAlgCat.{u} k) (F : adjoinVariables A (Fin d) ⟶ E) (e : B₀ ≃+* E.homologyZero),
      (∀ c, e (φ c) = homologyZeroMap (toAdjoinVariables A (Fin d) ≫ F) c) ∧
        IsFlatMap (toAdjoinVariables A (Fin d) ≫ F) ∧
          ∃ (P : SquareExtension F f) (t : zeroCycles E),
            t * P.jacobian - 1 ∈ zeroBoundaries E := by
  obtain ⟨d, ψ, hψC, hψ⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial hφ
  let p := RingEquiv.ofBijective _ (variablesPresentation_bijective A (Fin d))
  have hψ' : (ψ.comp p.symm.toRingHom).Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective p.symm.bijective) hψ
  obtain ⟨n, f, E, F, e, he, hF, P, t, ht⟩ := exists_standard_model _ hψ'
  refine ⟨d, n, f, E, F, e, fun c => ?_,
    (isFlatMap_toAdjoinVariables A (Fin d)).comp hF, P, t, ht⟩
  rw [homologyZeroMap_comp, RingHom.comp_apply, ← he]
  refine congrArg e ?_
  rw [← hψC, RingHom.comp_apply, RingHom.comp_apply]
  refine congrArg ψ (p.eq_symm_apply.2 ?_)
  obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
  exact MvPolynomial.eval₂Hom_C _ _ _

end CommDGAlgCat
