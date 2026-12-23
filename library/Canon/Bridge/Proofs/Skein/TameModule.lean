import Canon.Lemmas.Tame.CyclicSum
import Canon.Skein.Tame
import Canon.Other.Proofs.Skein.Tame
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Tame modules in the two parts of the library

`Skein.IsTame` asks for an internal sum of cyclic submodules, `Canon.Skein.IsTame` for an
isomorphism with a sum of quotients of the ring by ideals.  The first gives the second, also
along a linear equivalence.

## Main results

* `Skein.IsTame.toOther`
* `Skein.eq_zero_of_pow_smul_eq_zero`
-/

open scoped DirectSum LaurentPolynomial

namespace Skein

universe u v

variable {S : Type u} [AddCommGroup S] [Module ℚ[T;T⁻¹] S]
  {S' : Type v} [AddCommGroup S'] [Module ℚ[T;T⁻¹] S']

/-- A tame module in the sense of this library is tame in the sense of the other, and so is every
module isomorphic to it. -/
theorem IsTame.toOther (h : IsTame S) (e : S ≃ₗ[ℚ[T;T⁻¹]] S') : Canon.Skein.IsTame S' := by
  classical
  obtain ⟨⟨g, hg⟩, N, hN, hp⟩ := h
  refine ⟨?_, N, hN, fun f hf => ?_⟩
  · let g' : Set S' := e '' g
    let σ : g ≃ g' := (e.toEquiv.image g)
    let K : g' → Ideal ℚ[T;T⁻¹] := fun y =>
      LinearMap.ker (LinearMap.toSpanSingleton ℚ[T;T⁻¹] S ((σ.symm y : g) : S))
    refine ⟨g', K, ⟨?_⟩⟩
    let c : ∀ x : g, Submodule.span ℚ[T;T⁻¹] {(x : S)} ≃ₗ[ℚ[T;T⁻¹]]
        (ℚ[T;T⁻¹] ⧸ LinearMap.ker (LinearMap.toSpanSingleton ℚ[T;T⁻¹] S (x : S))) := fun x =>
      (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton (R := ℚ[T;T⁻¹]) (x : S))).symm.trans
        (LinearMap.quotKerEquivRange (LinearMap.toSpanSingleton ℚ[T;T⁻¹] S (x : S))).symm
    exact (e.symm.trans (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun x : g => Submodule.span ℚ[T;T⁻¹] {(x : S)}) hg).symm).trans
      ((DFinsupp.mapRange.linearEquiv c).trans
        (DirectSum.lequivCongrLeft ℚ[T;T⁻¹] σ))
  · exact (hp (LinearMap.range (e.symm.toLinearMap.comp f))).false
      (LinearEquiv.ofInjective (e.symm.toLinearMap.comp f)
        (e.symm.injective.comp hf)).symm

/-- When the `(A + 1)`-torsion of an isomorphic module vanishes, powers of `A + 1` kill nothing
but zero. -/
theorem eq_zero_of_pow_smul_eq_zero (e : S ≃ₗ[ℚ[T;T⁻¹]] S')
    (h : Canon.Skein.plusOneTorsion S' = ⊥) (y : S) (n : ℕ)
    (hy : (LaurentPolynomial.T 1 + 1 : ℚ[T;T⁻¹]) ^ n • y = 0) : y = 0 := by
  have hmem : e y ∈ Canon.Skein.plusOneTorsion S' := by
    rw [Canon.Skein.plusOneTorsion, Submodule.mem_torsion'_iff]
    refine ⟨⟨_, n, rfl⟩, ?_⟩
    show (LaurentPolynomial.T 1 + 1 : ℚ[T;T⁻¹]) ^ n • e y = 0
    rw [← map_smul, hy, map_zero]
  rw [h, Submodule.mem_bot] at hmem
  exact e.injective (hmem.trans (map_zero e).symm)

end Skein
