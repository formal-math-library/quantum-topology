import Canon.DerivedGeometry.QuasiSmooth.SingularityIdeal
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tests of the singularity ideal

The universal property in terms of the cotangent space, and the values for a smooth equation, a
double point and the empty list of equations.
-/

namespace DerivedGeometry.SingularityIdealSanity

open MvPolynomial TensorProduct

universe u v w x

variable (k : Type u) [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
  {ι : Type w} [Fintype ι] [Module.Projective R Ω[R⁄k]]

/-- A pair `(z, ξ)` with values in `S` lies on the closed subscheme exactly when `∑ ξ_i dφ_i`
is zero in the cotangent space `S ⊗ Ω` of `U` at `z`. -/
theorem le_ker_iff {S : Type x} [CommRing S] [Algebra R S] (φ : ι → R)
    (g : MvPolynomial ι (R ⧸ Ideal.span (Set.range φ)) →+* S)
    (hg : ∀ r, g (C (Ideal.Quotient.mk _ r)) = algebraMap R S r) :
    singularityIdeal k φ ≤ RingHom.ker g ↔
      ∑ i, g (X i) ⊗ₜ[R] KaehlerDifferential.D k R (φ i) = 0 := by
  rw [singularityIdeal, Ideal.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_sum, map_mul, hg]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (Module.projective_def'.mp
      (inferInstance : Module.Projective R Ω[R⁄k]))
    have hinj : Function.Injective (s.baseChange S) := fun a b hab => by
      have := congrArg ((Finsupp.linearCombination R id).baseChange S) hab
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs] at this
      simpa [LinearMap.baseChange_id] using this
    classical
    apply hinj
    rw [map_zero, map_sum]
    apply (TensorProduct.finsuppScalarRight R S S Ω[R⁄k]).injective
    ext j
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, Finsupp.finsetSum_apply,
      LinearMap.baseChange_tmul, TensorProduct.finsuppScalarRight_apply_tmul_apply]
    have hj := h (((Finsupp.lapply j).comp s).compDer (KaehlerDifferential.D k R))
    simpa [Algebra.smul_def, mul_comm] using hj
  · intro h D
    have h' := congrArg
      ((TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp
        (D.liftKaehlerDifferential.baseChange S)) h
    simpa [Algebra.smul_def, mul_comm] using h'

/-- With no equations the ideal is zero: `Sing` is the smooth scheme itself. -/
theorem eq_bot_of_isEmpty [IsEmpty ι] (φ : ι → R) : singularityIdeal k φ = ⊥ := by
  rw [singularityIdeal, Ideal.span_eq_bot]
  rintro _ ⟨D, rfl⟩
  simp

/-- Every point of the zero section satisfies the equations. -/
theorem zeroSection_mem (φ : ι → R) :
    singularityIdeal k φ ≤ RingHom.ker (eval (0 : ι → R ⧸ Ideal.span (Set.range φ))) := by
  rw [singularityIdeal, Ideal.span_le]
  rintro _ ⟨D, rfl⟩
  simp

section values

variable (K : Type u) [Field K]

private abbrev line (f : MvPolynomial (Fin 1) K) : Fin 1 → MvPolynomial (Fin 1) K := fun _ => f

/-- For the double point `x² = 0` the covector `ξ = 1` at the origin is a singular point. -/
theorem doublePoint :
    ∃ g : MvPolynomial (Fin 1) (MvPolynomial (Fin 1) K ⧸
        Ideal.span (Set.range (line K (X 0 ^ 2)))) →+* K,
      g (X 0) = 1 ∧ singularityIdeal K (line K (X 0 ^ 2)) ≤ RingHom.ker g := by
  let g₀ : (MvPolynomial (Fin 1) K ⧸ Ideal.span (Set.range (line K (X 0 ^ 2)))) →+* K :=
    Ideal.Quotient.lift _ (eval 0) fun a ha => by
      have hle : Ideal.span (Set.range (line K (X 0 ^ 2))) ≤ RingHom.ker (eval 0) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simp [line]
      exact hle ha
  refine ⟨eval₂Hom g₀ fun _ => 1, by simp, ?_⟩
  rw [singularityIdeal, Ideal.span_le]
  rintro _ ⟨D, rfl⟩
  simp [g₀, line]

/-- For the regular equation `x = 0` the covector vanishes: the only points have `ξ = 0`. -/
theorem smoothPoint :
    (X 0 : MvPolynomial (Fin 1) (MvPolynomial (Fin 1) K ⧸
        Ideal.span (Set.range (line K (X 0))))) ∈ singularityIdeal K (line K (X 0)) :=
  Ideal.subset_span ⟨pderiv 0, by simp [line]⟩

/-- For the repeated equation `(x, x)` the covector `(1, -1)` is singular: only the sum of the
contributions of the equations has to vanish. -/
theorem repeatedEquation :
    ∃ g : MvPolynomial (Fin 2) (MvPolynomial (Fin 1) K ⧸
        Ideal.span (Set.range fun _ : Fin 2 => (X 0 : MvPolynomial (Fin 1) K))) →+* K,
      g (X 0) = 1 ∧
        singularityIdeal K (fun _ : Fin 2 => (X 0 : MvPolynomial (Fin 1) K)) ≤ RingHom.ker g := by
  let g₀ : (MvPolynomial (Fin 1) K ⧸
      Ideal.span (Set.range fun _ : Fin 2 => (X 0 : MvPolynomial (Fin 1) K))) →+* K :=
    Ideal.Quotient.lift _ (eval 0) fun a ha => by
      have hle : Ideal.span (Set.range fun _ : Fin 2 => (X 0 : MvPolynomial (Fin 1) K)) ≤
          RingHom.ker (eval 0) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simp
      exact hle ha
  refine ⟨eval₂Hom g₀ ![1, -1], by simp, ?_⟩
  rw [singularityIdeal, Ideal.span_le]
  rintro _ ⟨D, rfl⟩
  simp [g₀, Fin.sum_univ_two]

end values

end DerivedGeometry.SingularityIdealSanity
