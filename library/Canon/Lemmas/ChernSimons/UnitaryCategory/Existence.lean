/-
The modular category of U(N) at level k.
-/
import Canon.Lemmas.ChernSimons.UnitaryCategory.Colours
import Canon.Lemmas.ChernSimons.UnitaryCategory.Condensation
import Canon.Lemmas.ChernSimons.UnitaryCategory.SpecialUnitary
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Vacuum

/-!
# The modular category of `U(N)` at level `k`

* `ChernSimons.exists_isModularTensorCategory_unitary`: the colours of `U(N)` at level `k`, with
  their twists, dimensions and S-matrix, are the simple objects of a modular category.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Real ComplexConjugate

namespace ChernSimons

/-- **The modular category of `U(N)` at level `k`**, `N ≥ 1`: a modular tensor category whose simple
objects are the colours of `U(N)` at level `k`, with the twists `unitaryTwist`, the dimensions
`unitaryDimension` and the complex conjugate of the S-matrix `unitarySMatrix`, normalised at the
vacuum. -/
theorem exists_isModularTensorCategory_unitary (N k : ℕ) (hN : 0 < N) :
    ∃ (D : LinearRibbonCat.{1, 0} ℂ) (e : SimpleClass D.Obj ≃ ⋃ s, unitaryColours N k s),
      IsModularTensorCategory ℂ D.twist ∧
      (∀ c, twistScalar ℂ D.twist c.out = unitaryTwist N k (e c).1) ∧
      (∀ c, ribbonScalarDim ℂ D.twist c.out = unitaryDimension N k (e c).1) ∧
      ∀ c d, sMatrix ℂ D.twist c d = conj (unitarySMatrix N k (e c).1 (e d).1 /
        unitarySMatrix N k (weylVector N) (weylVector N)) := by
  obtain ⟨C, eC, hC, hCθ, hCd, hCS⟩ := exists_modular_specialUnitary N k hN
  obtain ⟨E, cls, hE, hsurj, hinj, hθ, hd, hS⟩ := exists_isModular_weights.{1, 1} hN
    ((isModularTensorCategory_iff ℂ).1 hC) eC hCθ hCd hCS
  obtain ⟨ε, n, hε, hk, h⟩ : ∃ ε n : ℕ, ε * n = 2 * N ∧ Even (ε * (k + 1)) ∧
      (Odd k ∧ ε = 1 ∨ Even k ∧ ε = 2) := by
    rcases Nat.even_or_odd k with hk | hk
    · exact ⟨2, N, rfl, even_two_mul _, Or.inr ⟨hk, rfl⟩⟩
    · exact ⟨1, 2 * N, one_mul _, by rw [one_mul]; exact hk.add_one, Or.inl ⟨hk, rfl⟩⟩
  obtain ⟨D, e, hD, hDθ, hDd, hDS⟩ :=
    exists_isModular_current hN hE cls hsurj hinj hθ hd hS ε n hε hk _
      (mem_iUnion_unitaryColours_iff hN h)
  refine ⟨D, e, hD, hDθ, fun c => ?_, fun c d => by
    rw [hDS, unitarySMatrix_div hN, Complex.conj_conj]⟩
  rw [hDd, hopfDet_comm, ← FurtherTheory.UnitaryPlumbing.conj_unitaryDimension, unitaryDimension,
    unitarySMatrix_div hN, Complex.conj_conj]

end ChernSimons
