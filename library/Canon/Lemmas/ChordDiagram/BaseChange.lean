/-
Change of coefficients for the space of chord diagrams.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.ChordDiagram.Product
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Change of coefficients for chord diagrams

The four-term relations have integer coefficients, so the space of chord diagrams with
coefficients in an algebra `A` over `R` is the extension of scalars of the space with coefficients
in `R`.

* `ChordDiagram.Space.exists_baseChange_linearEquiv`: the linear equivalence between
  `A ⊗[R] Space R k` and `Space A k` that matches the classes of the chord diagrams.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (k : ℕ)

/-- Change of coefficients for the space of chord diagrams: the space with coefficients in an
algebra `A` over `R` is the extension of scalars to `A` of the space with coefficients in `R`, by
a linear equivalence that matches the classes of the chord diagrams. -/
theorem Space.exists_baseChange_linearEquiv :
    ∃ e : A ⊗[R] Space R k ≃ₗ[A] Space A k,
      ∀ (a : A) (D : OnCircles k), e (a ⊗ₜ[R] Space.of R D) = a • Space.of A D := by
  let _ : Module R (Space A k) := Module.compHom _ (algebraMap R A)
  have : IsScalarTower R A (Space A k) := ⟨fun r a x => by
    change (r • a) • x = algebraMap R A r • (a • x)
    rw [Algebra.smul_def, mul_smul]⟩
  obtain ⟨φ, hφ⟩ := Space.exists_linearMap_of_diagram R (N := Space A k)
    (fun D => Space.of A D) (Space.of_sub_of_add_of_sub_of A)
  obtain ⟨ψ, hψ⟩ := Space.exists_linearMap_of_diagram A (N := A ⊗[R] Space R k)
    (fun D => 1 ⊗ₜ[R] Space.of R D) (by
      intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
      rw [← TensorProduct.tmul_sub, ← TensorProduct.tmul_add, ← TensorProduct.tmul_sub,
        Space.of_sub_of_add_of_sub_of R w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne,
        TensorProduct.tmul_zero])
  have h1 : ∀ (a : A) (v : Space R k), LinearMap.liftBaseChange A φ (a ⊗ₜ v) = a • φ v :=
    fun a v => LinearMap.liftBaseChange_tmul A φ a v
  have h2 : (ψ.restrictScalars R) ∘ₗ φ = TensorProduct.mk R A (Space R k) 1 :=
    Space.hom_ext fun D => by
      rw [LinearMap.comp_apply, hφ]
      exact hψ D
  refine ⟨LinearEquiv.ofLinearMap (LinearMap.liftBaseChange A φ) ψ ?_ ?_, fun a D => ?_⟩
  · refine Space.hom_ext fun D => ?_
    rw [LinearMap.comp_apply, hψ, h1, one_smul, hφ, LinearMap.id_apply]
  · refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
    rw [LinearMap.comp_apply, h1, map_smul, LinearMap.id_apply,
      show ψ (φ v) = 1 ⊗ₜ v from DFunLike.congr_fun h2 v, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  · exact (h1 a _).trans (by rw [hφ])

end ChordDiagram

end
