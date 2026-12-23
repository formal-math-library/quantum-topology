/-
Hamiltonian reductions are unique up to isomorphism.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.HamiltonianReduction
import Mathlib.Algebra.Algebra.Equiv

/-!
# Uniqueness of Hamiltonian reductions

The algebras which are the Hamiltonian reduction of two given algebras along given quantum moment
maps form one class of isomorphism.

## Main results

* `Bimod.IsHamiltonianReduction.iff_nonempty_algEquiv`
-/

open CategoryTheory Limits MonoidalCategory

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] [HasCoequalizers 𝒞]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {k : Type*} [CommSemiring k]
  [Preadditive 𝒞] [Linear k 𝒞] {F : BraidedCategory.CoendAlgebra 𝒞} {B C : Mon 𝒞}
  {φ : F.toMon ⟶ B} {ψ : F.toMon ⟶ C} {𝔸 𝔹 : Type*} [Semiring 𝔸] [Algebra k 𝔸] [Semiring 𝔹]
  [Algebra k 𝔹]

/-- The algebras which are a given Hamiltonian reduction are those isomorphic to one of them. -/
theorem Bimod.IsHamiltonianReduction.iff_nonempty_algEquiv
    (h : Bimod.IsHamiltonianReduction k 𝔹 φ ψ) :
    Bimod.IsHamiltonianReduction k 𝔸 φ ψ ↔ Nonempty (𝔸 ≃ₐ[k] 𝔹) := by
  obtain ⟨hφ, hψ, e, he⟩ := h
  refine ⟨?_, fun ⟨f⟩ => ⟨hφ, hψ, f.toLinearEquiv.trans e, fun a b h => ?_⟩⟩
  · rintro ⟨-, -, e', he'⟩
    let f := e'.trans e.symm
    have hf : ∀ a, e (f a) = e' a := fun a => e.apply_symm_apply _
    have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => e.injective (by
      rw [hf]
      exact (he (f a) (f b) _).1 (by rw [hf, hf]; exact (he' a b _).2 rfl))
    obtain ⟨x, hx⟩ := f.surjective 1
    refine ⟨AlgEquiv.ofLinearEquiv f ?_ hmul⟩
    have h := hmul 1 x
    rwa [one_mul, hx, mul_one, eq_comm] at h
  · exact (he (f a) (f b) h).trans (by rw [← map_mul]; rfl)
