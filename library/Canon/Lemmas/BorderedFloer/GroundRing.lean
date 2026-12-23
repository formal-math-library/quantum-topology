import Canon.BorderedFloer.GroundedAlgebra
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Idempotents

/-!
# The ground ring of a differential algebra as a subalgebra

The algebras of bordered Floer homology are differential algebras over the field `F₂` with two
elements in which a ground ring, a sum of finitely many copies of `F₂`, is identified with a
subalgebra that has the same unit, and the differential is a homomorphism of bimodules over it.
This file proves that `BorderedFloer.GroundedDGA`, which names the idempotents of the ground ring,
says the same.

## Main results

* `BorderedFloer.GroundedDGA.exists_iff_exists_algHom`: the structures with a given differential and
  given idempotents, in terms of the ground ring.
-/

namespace BorderedFloer.GroundedDGA

variable {A I : Type*} [Ring A] [Algebra (ZMod 2) A] [Fintype I] [DecidableEq I]

/-- The copy of the ground ring in a differential algebra, as an embedding of algebras: a tuple of
scalars goes to the combination of the idempotents with these coefficients. -/
theorem exists_algHom (D : GroundedDGA A I) :
    ∃ φ : (I → ZMod 2) →ₐ[ZMod 2] A, Function.Injective φ ∧ ∀ k, φ k = ∑ i, k i • D.ι i := by
  let L := Fintype.linearCombination (ZMod 2) D.ι
  have hL (k : I → ZMod 2) : L k = ∑ i, k i • D.ι i := Fintype.linearCombination_apply _ _ _
  have hmul (i : I) (k : I → ZMod 2) : D.ι i * L k = k i • D.ι i := by
    simp [hL, Finset.mul_sum, D.ι_mul_ι]
  refine ⟨AlgHom.ofLinearMap L (by simpa [hL] using D.sum_ι) fun k l => ?_, fun k l h => ?_, hL⟩
  · rw [hL k, Finset.sum_mul, hL]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, hmul, smul_smul, Pi.mul_apply]
  · exact funext fun i => smul_left_injective (ZMod 2) (D.ι_ne_zero i)
      ((hmul i k).symm.trans ((congrArg (D.ι i * ·) h).trans (hmul i l)))

/-- A differential algebra over its ground ring is a differential algebra `A` over the field with
two elements with an embedding of the ring `F₂^I` in `A`, as algebras with the same unit, for which
the differential is a homomorphism of bimodules over `F₂^I`. -/
theorem exists_iff_exists_algHom (d : A →ₗ[ZMod 2] A) (ι : I → A) :
    (∃ D : GroundedDGA A I, D.d = d ∧ D.ι = ι) ↔
      (∀ a, d (d a) = 0) ∧ (∀ a b, d (a * b) = d a * b + a * d b) ∧
        ∃ φ : (I → ZMod 2) →ₐ[ZMod 2] A, Function.Injective φ ∧
          (∀ k l a, d (φ k * a * φ l) = φ k * d a * φ l) ∧ ∀ i, φ (Pi.single i 1) = ι i := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    obtain ⟨φ, hφ, hι⟩ := D.exists_algHom
    have hd (k : I → ZMod 2) : D.d (φ k) = 0 := by simp [hι, D.d_ι]
    exact ⟨D.d_d, D.d_mul, φ, hφ, fun k l a => by simp [D.d_mul, hd],
      fun i => by simp [hι, Pi.single_apply, ite_smul]⟩
  · rintro ⟨hd, hmul, φ, hφ, hlin, hι⟩
    obtain rfl : ⇑φ ∘ (Pi.single · 1) = ι := funext hι
    have he := (CompleteOrthogonalIdempotents.single fun _ : I => ZMod 2).map φ.toRingHom
    have hone : d 1 = 0 := by simpa using hmul 1 1
    exact ⟨⟨d, hd, hmul, _, he.mul_eq, he.complete,
      fun i => by simpa [hone] using hlin (Pi.single i 1) 1 1,
      fun i => by simpa using (map_ne_zero_iff φ hφ).2 (by simp)⟩, rfl, rfl⟩

end BorderedFloer.GroundedDGA
