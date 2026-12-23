/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.ConformalBlocks.Sanity
import Canon.KTheory.SurfaceCorrespondence.LineBundleIndex
import Canon.Lemmas.KTheory.GenusTwoIndex
import Canon.Lemmas.KTheory.LineBundleIndex

/-!
# Tests for the index of the line bundles on the moduli of flat connections

* On the projective line the value at zero of the Hilbert polynomial of `O(-m)` is `1 - m`, its
  Euler characteristic, where it has no sections for `m > 0`.  Numbers that grow too fast have no
  such value, and no numbers have two.
* Every function that is a polynomial along the powers of one line bundle, and that counts the
  sections of all high powers, has the index as its value, as the Euler characteristic does.
* The index of `O(h)` is the dimension of the space of conformal blocks, for every `h ≥ 0`.
* On a torus the moduli space of `SU(n + 2)` is `ℙⁿ⁺¹`, and on a surface of genus two that of `SU(2)`
  is `ℙ³`: the index is that of the line bundle `O(h)` of the projective space.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter LieAlgebra.IsKilling Module Polynomial QuantumGroup
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace KTheory.ConjugationTwisting.LineBundleIndexSanity

open ConformalBlocksSanity SpecialUnitary

/-- **The Euler characteristic and not the number of sections**: on the projective line `O(k - m)`
has `k - m + 1` independent sections for `k ≥ m`, and none below.  The value at `k = 0` of the
Hilbert polynomial is `1 - m`. -/
theorem isHilbertValue_projectiveLine (m : ℕ) :
    IsHilbertValue (fun k => k + 1 - m) 0 (1 - m) := by
  refine ⟨1, X + C (1 - m : ℚ), one_pos, ?_, by simp⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have : 0 + n * 1 + 1 - m = n + 1 - m := by omega
  rw [this, Nat.cast_sub (by omega)]
  simp
  ring

/-- Powers of two have no Hilbert polynomial. -/
theorem not_isHilbertValue_two_pow (h : ℕ) (i : ℤ) : ¬ IsHilbertValue (fun k => 2 ^ k) h i := by
  rintro ⟨d, p, hd, hp, -⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  have heq : p.comp (X + 1) = C ((2 : ℚ) ^ d) * p := by
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((N + n : ℕ) : ℚ)) (fun m n hmn => by simpa using hmn) fun n => ?_)
    have h1 := hN (N + n) (Nat.le_add_right _ _)
    have h2 := hN (N + n + 1) (by omega)
    simp only [Set.mem_ofPred_eq, eval_comp, eval_add, eval_X, eval_one, eval_mul, eval_C]
    rw [← Nat.cast_succ, h1, h2]
    push_cast
    ring
  have h0 : p ≠ 0 := by
    rintro rfl
    have h1 := hN N le_rfl
    rw [eval_zero] at h1
    push_cast at h1
    exact (pow_pos two_pos _).ne h1
  have hl := congrArg leadingCoeff heq
  rw [leadingCoeff_comp (by rw [← C_1, natDegree_X_add_C]; exact one_ne_zero), ← C_1,
    leadingCoeff_X_add_C, one_pow, mul_one, leadingCoeff_mul, leadingCoeff_C] at hl
  exact (one_lt_pow₀ (one_lt_two (α := ℚ)) hd.ne').ne
    (mul_right_cancel₀ (leadingCoeff_ne_zero.2 h0) ((one_mul _).trans hl))

variable {n L : Type} [Fintype n] [DecidableEq n] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsSimple ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)

/-- **No choice matters**: every Hilbert polynomial of `O(h)` has the index as its value at zero. -/
theorem isHilbertValue_iff_eq_lineBundleIndex (h : ℕ) (i : ℤ) :
    IsHilbertValue (conformalBlockDim hG X) h i ↔ i = lineBundleIndex hG X h := by
  have := hG.compactSpace
  have : FiniteDimensional ℂ L := Module.Finite.of_injective φ hG.injective
  obtain ⟨g, hX⟩ := exists_isOfType X
  obtain ⟨H, _, _, b, N, C, e, he, hint⟩ :=
    FurtherProofs.VerlindeRow.exists_isFactorDecomposition_unit G L φ hG
  have hi := isHilbertValue_conformalBlockDim hG he hint hX h
  rw [lineBundleIndex_eq_conformalBlockDim hG he hint hX]
  exact ⟨fun h' => h'.unique hi, fun h' => h' ▸ hi⟩

/-- **The index is the Euler characteristic**, given the theorems of Snapper and Serre: along the line
bundles `O(h + m d)` the Euler characteristic is a polynomial in `m`, and for all large `k` it is the
dimension of the space of sections of `O(k)`.  Every function `χ` with these two properties has the
index of `O(h)` as its value at `h`. -/
theorem lineBundleIndex_eq_of_polynomial {h d : ℕ} (hd : 0 < d) (χ : ℕ → ℤ) (p : ℚ[X])
    (hp : ∀ m : ℕ, p.eval (m : ℚ) = χ (h + m * d))
    (hχ : ∀ᶠ k in atTop, χ k = conformalBlockDim hG X k) : lineBundleIndex hG X h = χ h := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hχ
  refine ((isHilbertValue_iff_eq_lineBundleIndex hG h (χ h)).1
    ⟨d, p, hd, eventually_atTop.2 ⟨N, fun m hm => ?_⟩, by simpa using hp 0⟩).symm
  rw [hp m, hN _ (hm.trans ((Nat.le_mul_of_pos_right m hd).trans (Nat.le_add_left _ h)))]
  exact Int.cast_natCast _

/-- **The indexes are the dimensions of the spaces of conformal blocks**, for all `h ≥ 0`. -/
theorem lineBundleIndex_eq_dim (h : ℕ) : lineBundleIndex hG X h = conformalBlockDim hG X h := by
  have := hG.compactSpace
  have : FiniteDimensional ℂ L := Module.Finite.of_injective φ hG.injective
  obtain ⟨g, hX⟩ := exists_isOfType X
  obtain ⟨H, _, _, b, N, C, e, he, hint⟩ :=
    FurtherProofs.VerlindeRow.exists_isFactorDecomposition_unit G L φ hG
  exact lineBundleIndex_eq_conformalBlockDim hG he hint hX h

/-- On a torus the moduli space of `SU(n + 2)` is `ℙⁿ⁺¹`, and the index of `O(h)` is the number of
homogeneous polynomials of degree `h`. -/
theorem lineBundleIndex_su_torus (n : ℕ) (hX : Surface.IsOfType (analyticPoints X) 1 0 0) (h : ℕ) :
    lineBundleIndex (isSimplyConnectedCompactForm_su (n + 2)) X h = (n + 1 + h).choose h := by
  rw [lineBundleIndex_eq_dim, conformalBlockDim_su_torus n hX h]

/-- On a surface of genus two the moduli space of `SU(2)` is `ℙ³`: the first indexes are the numbers
`1`, `4` and `10` of monomials in four variables. -/
theorem exists_lineBundleIndex_su_two : ∃ (X : Over (Spec (CommRingCat.of ℂ)))
    (_ : IsSmoothProjectiveCurve X.hom) (hG : IsSimplyConnectedCompactForm
      ((su 2).toSubmonoid.map (Matrix.unitaryGroup (Fin 2) ℂ).subtype) (incl 2)),
    Surface.IsOfType (analyticPoints X) 2 0 0 ∧ lineBundleIndex hG X 0 = 1 ∧
      lineBundleIndex hG X 1 = 4 ∧ lineBundleIndex hG X 2 = 10 := by
  obtain ⟨X, _, hG, hX, h0, h1⟩ := exists_conformalBlockDim_su_two 2
  have h2 : conformalBlockDim hG X 2 = 10 := by
    have h := (conformalBlockDim_su_eq_number 0 hX 2).trans FurtherNotions.number_typeA_one_level_two
    exact_mod_cast h
  refine ⟨X, inferInstance, hG, hX, ?_⟩
  simp only [lineBundleIndex_eq_dim, h0, h1, h2]
  norm_num

end KTheory.ConjugationTwisting.LineBundleIndexSanity

namespace Supplements.LineBundleIndex

open KTheory.ConjugationTwisting ConformalBlocksSanity LineBundleIndexSanity KTheory.SpecialUnitary

/-- On every surface of genus two the index of `O(h)` for `SU(2)` is that of the line bundle `O(h)`
of `ℙ³`, the number of monomials of degree `h` in four variables. -/
theorem lineBundleIndex_su_two {X : Over (Spec (CommRingCat.of ℂ))}
    [IsSmoothProjectiveCurve X.hom] (hX : Surface.IsOfType (analyticPoints X) 2 0 0) (h : ℕ) :
    lineBundleIndex (isSimplyConnectedCompactForm_su 2) X h = (h + 3).choose 3 := by
  have h2 := (conformalBlockDim_su_eq_number 0 hX h).trans (number_typeA_one_genus_two h)
  rw [lineBundleIndex_eq_dim]
  exact_mod_cast h2

/-- There is a surface of genus two, on which the line bundle `O(h)` for `SU(2)` has as many sections
as there are monomials of degree `h` in four variables, and this number is its index. -/
theorem exists_sections_eq_lineBundleIndex : ∃ (X : Over (Spec (CommRingCat.of ℂ)))
    (_ : IsSmoothProjectiveCurve X.hom) (hG : IsSimplyConnectedCompactForm
      ((su 2).toSubmonoid.map (Matrix.unitaryGroup (Fin 2) ℂ).subtype) (incl 2)),
    Surface.IsOfType (analyticPoints X) 2 0 0 ∧ ∀ h : ℕ,
      conformalBlockDim hG X h = (h + 3).choose 3 ∧ lineBundleIndex hG X h = (h + 3).choose 3 := by
  obtain ⟨X, _, hG, hX, -⟩ := exists_conformalBlockDim_su_two 2
  refine ⟨X, inferInstance, hG, hX, fun h => ?_⟩
  have h2 : conformalBlockDim hG X h = (h + 3).choose 3 := by
    exact_mod_cast (conformalBlockDim_su_eq_number 0 hX h).trans (number_typeA_one_genus_two h)
  exact ⟨h2, by rw [lineBundleIndex_eq_dim, h2]⟩

end Supplements.LineBundleIndex

end
