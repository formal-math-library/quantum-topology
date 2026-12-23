import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.GraphChart
import Canon.Lemmas.ClassicalLanglands.Picard.LocallyPrincipal
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.Flat

/-!
# The ideal of a section of a constant family of affine curves

Let `A` be standard smooth of dimension one over a ring `k`. A map `e` from `A` to a `k`-algebra
`R` is a section of the constant family `Spec (R ⊗ A)` of curves over `Spec R`. In an étale
coordinate `x` of `A` its ideal is generated near the section by `1 ⊗ x - e(x) ⊗ 1`, which is not a
zero divisor, and elsewhere by `1`. So the ideal is an invertible module.

## Main results

* `ClassicalLanglands.Picard.exists_etale_coordinate`: an étale coordinate.
* `ClassicalLanglands.Picard.invertible_ker_valuesAlong`: the ideal of a section is invertible.
-/

open Polynomial
open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- A standard smooth algebra of dimension one is étale over the polynomials in some element. -/
theorem exists_etale_coordinate [Algebra.IsStandardSmoothOfRelativeDimension 1 k A] :
    ∃ x : A, (aeval x : k[X] →ₐ[k] A).toRingHom.Etale := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 k A
  let σ := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm
  refine ⟨g (σ X), ?_⟩
  rw [show (aeval (g (σ X)) : k[X] →ₐ[k] A) = g.comp σ.toAlgHom from algHom_ext (by simp)]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective σ.bijective) hg

variable {k A} {R : Type u} [CommRing R] [Algebra k R] (e : A →ₐ[k] R)

/-- The values of functions on `Spec R × Spec A` along the section `e`. -/
noncomputable def valuesAlong : R ⊗[k] A →ₐ[R] R :=
  Algebra.TensorProduct.lift (AlgHom.id R R) e fun _ _ => Commute.all _ _

/-- The value of a pure tensor. -/
theorem valuesAlong_tmul (r : R) (a : A) : valuesAlong e (r ⊗ₜ a) = r * e a :=
  Algebra.TensorProduct.lift_tmul _ _ _ r a

/-- The functions that vanish along a section of a constant family of smooth affine curves form an
invertible module. -/
theorem invertible_ker_valuesAlong [Algebra.IsStandardSmoothOfRelativeDimension 1 k A] :
    Module.Invertible (R ⊗[k] A) (RingHom.ker (valuesAlong e)) := by
  obtain ⟨x, hx⟩ := exists_etale_coordinate k A
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := A)
  obtain ⟨t, ht, hspan⟩ := BeilinsonDrinfeldGrassmannian.exists_mem_ker_mul_mem_span
    ((1 : R) ⊗ₜ[k] x) (BeilinsonDrinfeldGrassmannian.formallyUnramified_aeval_one_tmul R
      hx.formallyUnramified) (valuesAlong e)
  refine invertible_of_locally_principal _ fun q hq => ?_
  by_cases h : t ∈ q
  · refine ⟨1 - t, fun h' => hq.ne_top ((Ideal.eq_top_iff_one q).2 ?_),
      (1 : R) ⊗ₜ[k] x - algebraMap R (R ⊗[k] A) (valuesAlong e (1 ⊗ₜ x)),
      RingHom.mem_ker.2 (by rw [map_sub, AlgHom.commutes]; exact sub_self _),
      fun j hj => (Ideal.mem_span_singleton'.1 (hspan j hj)).imp fun _ => Eq.symm, fun a ha => ?_⟩
    · simpa using q.add_mem h' h
    · have hreg := BeilinsonDrinfeldGrassmannian.isSMulRegular_aeval ((1 : R) ⊗ₜ[k] x)
        (BeilinsonDrinfeldGrassmannian.flat_aeval_one_tmul R
          ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hx).2.flat)
        (monic_X_sub_C (valuesAlong e (1 ⊗ₜ x)))
      rw [hreg.right_eq_zero_of_smul (x := a) (by simpa [mul_comm] using ha), mul_zero]
  · exact ⟨t, h, t, ht, fun j _ => ⟨j, mul_comm _ _⟩, fun a ha => by rw [mul_comm, ha]⟩

end ClassicalLanglands.Picard
