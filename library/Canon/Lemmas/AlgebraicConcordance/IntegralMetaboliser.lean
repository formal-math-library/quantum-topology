/-
Integral metabolisers from rational isotropic subspaces.
-/
import Canon.Lemmas.AlgebraicConcordance.Integral
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Integral metabolisers from rational isotropic subspaces

An integer matrix of size `2 g` which vanishes on a rational subspace of dimension at least `g`
vanishes on a direct summand of `ℤ ^ (2 g)` of rank `g`.

## Main results

* `Matrix.exists_isCompl_of_isotropic_rat`.
-/

open Matrix Module

namespace Matrix

/-- An integer matrix of size `2 g` which vanishes on a rational subspace of dimension at least
`g` vanishes on a direct summand of rank `g` of the lattice. -/
theorem exists_isCompl_of_isotropic_rat {g : ℕ} (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (K : Submodule ℚ (Fin (2 * g) → ℚ)) (hK : 2 * g ≤ 2 * finrank ℚ K)
    (h0 : ∀ x ∈ K, ∀ y ∈ K, x ⬝ᵥ S.map (Int.castRingHom ℚ) *ᵥ y = 0) :
    ∃ M N : Submodule ℤ (Fin (2 * g) → ℤ), IsCompl M N ∧ finrank ℤ M = g ∧
      ∀ x ∈ M, ∀ y ∈ M, x ⬝ᵥ S *ᵥ y = 0 := by
  -- a subspace of dimension exactly `g`
  let b := Module.finBasis ℚ K
  let L : Submodule ℚ (Fin (2 * g) → ℚ) :=
    Submodule.span ℚ (Set.range fun i : Fin g => (b (Fin.castLE (by omega) i) : Fin (2 * g) → ℚ))
  have hLK : L ≤ K := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (b _).2)
  have hL : finrank ℚ L = g := by
    rw [finrank_span_eq_card, Fintype.card_fin]
    exact (b.linearIndependent.map' K.subtype K.ker_subtype).comp _ (Fin.castLE_injective _)
  let ι : (Fin (2 * g) → ℤ) →ₗ[ℤ] Fin (2 * g) → ℚ :=
    LinearMap.pi fun i => (Int.castAddHom ℚ).toIntLinearMap.comp (LinearMap.proj i)
  have hι : ∀ x, ι x = fun i => (x i : ℚ) := fun x => rfl
  have hιinj : Function.Injective ι := fun x y h =>
    funext fun i => Int.cast_injective (congrFun h i)
  obtain ⟨M₁, M₂, hc, ⟨f⟩, hM⟩ := (LinearMap.BilinForm.isMetabolic_iff_hasMetaboliser
    (Matrix.toBilin' S) ι hιinj (fun v => by
      obtain ⟨⟨N, hN⟩, hint⟩ :=
        IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ v
      choose x hx using fun i => hint i (Finset.mem_univ i)
      refine ⟨N, nonZeroDivisors.ne_zero hN, x, funext fun i => ?_⟩
      simpa [hι] using hx i)
    (Matrix.toBilin' (S.map (Int.castRingHom ℚ))) (fun x y => by
      rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', hι, hι]
      simp [dotProduct, mulVec, Finset.mul_sum])).2
    ⟨L, fun x hx y hy => (Matrix.toBilin'_apply' _ x y).trans (h0 x (hLK hx) y (hLK hy)),
      by rw [hL, Module.finrank_fin_fun]⟩
  refine ⟨M₁, M₂, hc, ?_, fun x hx y hy => (Matrix.toBilin'_apply' S x y).symm.trans (hM x hx y hy)⟩
  have := (Submodule.prodEquivOfIsCompl M₁ M₂ hc).finrank_eq
  rw [Module.finrank_prod, ← f.finrank_eq, Module.finrank_fin_fun] at this
  omega

end Matrix
