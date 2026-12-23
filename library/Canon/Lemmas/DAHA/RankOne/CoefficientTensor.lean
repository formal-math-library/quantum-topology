/-
Extending the coefficients of a module over the crossed product is taking its tensor product.
-/
import Canon.DAHA.RankOne.InducedModule

/-!
# Extension of coefficients as a tensor product

A map `N → N'` extends the coefficients of a module over the crossed product exactly when it makes
`N'` the tensor product `S ⊗ N`, with `X`, `Y` and the involution acting on the second factor.

## Main results

* `DAHA.RankOne.isCoefficientExtension_iff_exists_equiv`
-/

open scoped TensorProduct

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] {q : Rˣ} {S : Type*} [CommRing S] [Algebra R S] {q' : Sˣ}
  {N N' : Type*} [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
  [IsScalarTower R (CrossedProduct R q) N] [AddCommGroup N'] [Module (CrossedProduct S q') N']
  [Module S N'] [Module R N'] [IsScalarTower S (CrossedProduct S q') N'] [IsScalarTower R S N']

/-- **Extension of coefficients is the tensor product**: where `q'` is the image of `q`, the map `ψ`
makes `N'` the module obtained from `N` by extending the coefficients exactly when `N'` is `S ⊗ N`,
with `X`, `Y` and `s` acting on the second factor. -/
theorem isCoefficientExtension_iff_exists_equiv (hq : algebraMap R S q = q') (ψ : N →ₗ[R] N') :
    @IsCoefficientExtension R _ q S _ _ q' N N' _ _ _ _ _ _ _ _ _ _ ψ ↔
      ∃ e : S ⊗[R] N ≃ₗ[S] N', ∀ r x, e (r ⊗ₜ x) = r • ψ x ∧
        X q' • e (r ⊗ₜ x) = e (r ⊗ₜ (X q • x)) ∧ Y q' • e (r ⊗ₜ x) = e (r ⊗ₜ (Y q • x)) ∧
          s q' • e (r ⊗ₜ x) = e (r ⊗ₜ (s q • x)) := by
  have key (a : CrossedProduct S q') (r : S) (y : N') : a • r • y = r • a • y := by
    rw [← smul_one_smul (CrossedProduct S q') r y, smul_smul, mul_smul_comm, mul_one, smul_assoc]
  constructor
  · rintro ⟨h, hX, hY, hs, -⟩
    refine ⟨h.equiv, fun r x => ?_⟩
    simp only [IsBaseChange.equiv_tmul, key, hX, hY, hs, and_self]
  · rintro ⟨e, he⟩
    have h1 (x) : e (1 ⊗ₜ x) = ψ x := by rw [(he 1 x).1, one_smul]
    refine ⟨IsBaseChange.of_equiv e h1, fun x => ?_, fun x => ?_, fun x => ?_, hq⟩
    · rw [← h1, ← h1, (he 1 x).2.1]
    · rw [← h1, ← h1, (he 1 x).2.2.1]
    · rw [← h1, ← h1, (he 1 x).2.2.2]

end DAHA.RankOne
