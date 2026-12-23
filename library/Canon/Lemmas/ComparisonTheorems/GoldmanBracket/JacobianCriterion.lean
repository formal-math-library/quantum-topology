/-
The Jacobian criterion for smoothness at a point.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The Jacobian criterion for smoothness

## Main results

* `MvPolynomial.isSmoothAt_of_surjective_jacobian`: the quotient of a polynomial ring over a field
  by finitely many polynomials is smooth at a common zero where their Jacobian is surjective.
-/

open Algebra

namespace MvPolynomial

variable {k : Type*} [Field k] {σ : Type*} {ι : Type*}

/-- A surjective Jacobian has a non-zero maximal minor. -/
theorem exists_injective_det_ne_zero [Fintype σ] [Fintype ι] [DecidableEq ι] (r : ι → σ → k)
    (hJ : Function.Surjective fun (v : σ → k) (i : ι) => ∑ j, v j * r i j) :
    ∃ a : ι → σ, Function.Injective a ∧ (Matrix.of fun i j => r j (a i)).det ≠ 0 := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k fun (l : σ) (i : ι) => r i l
  have htop : ⊤ ≤ Submodule.span k (Set.range ((fun (l : σ) (i : ι) => r i l) ∘ a)) := by
    rw [hspan]
    rintro y -
    obtain ⟨v, rfl⟩ := hJ y
    have h : (fun i => ∑ j, v j * r i j) = ∑ j, v j • fun i => r i j := by
      funext i
      simp
    change (fun i => ∑ j, v j * r i j) ∈ _
    rw [h]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let e : ι ≃ κ := (Pi.basisFun k ι).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

/-- **Jacobian criterion for smoothness.**  The quotient by finitely many polynomials is smooth at
a common zero `x` where their Jacobian is surjective. -/
theorem isSmoothAt_of_surjective_jacobian [Fintype σ] [Fintype ι] (F : ι → MvPolynomial σ k)
    (x : σ → k)
    (hJ : Function.Surjective fun (v : σ → k) (i : ι) => ∑ j, v j * eval x (pderiv j (F i)))
    (p : Ideal (MvPolynomial σ k ⧸ Ideal.span (Set.range F))) [p.IsPrime]
    (hp : ∀ q, Ideal.Quotient.mk _ q ∈ p → eval x q = 0) : IsSmoothAt k p := by
  classical
  obtain ⟨a, ha, hdet⟩ := exists_injective_det_ne_zero (fun i j => eval x (pderiv j (F i))) hJ
  have : FinitePresentation k (MvPolynomial σ k ⧸ Ideal.span (Set.range F)) :=
    FinitePresentation.quotient (Submodule.fg_span (Set.finite_range F))
  let P : PreSubmersivePresentation k (MvPolynomial σ k ⧸ Ideal.span (Set.range F)) σ ι :=
    PreSubmersivePresentation.naive a ha
  have hPp : P.jacobian ∉ p := by
    intro h
    rw [P.jacobian_eq_jacobiMatrix_det] at h
    have h0 := hp _ h
    rw [RingHom.map_det] at h0
    refine hdet (Eq.trans ?_ h0)
    congr 1
    ext i j
    simp [P]
  let Q := (PreSubmersivePresentation.localizationAway (Localization.Away P.jacobian)
    P.jacobian).comp P
  have hQ : IsUnit Q.jacobian := by
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit _).mul (IsLocalization.Away.algebraMap_isUnit _)
  have : IsStandardSmooth k (Localization.Away P.jacobian) :=
    (SubmersivePresentation.mk Q hQ).isStandardSmooth
  have h : (⟨p, inferInstance⟩ : PrimeSpectrum _) ∈ smoothLocus k _ :=
    basicOpen_subset_smoothLocus_iff_smooth.2 inferInstance hPp
  exact h

end MvPolynomial
