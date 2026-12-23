/-
Two matrices with the braid relation and the traces of two words in them.
-/
import Canon.Lemmas.CharacterVariety.CommutatorTrace

/-!
# Traces of the peripheral words of a braid pair of matrices

The matrices `X = [[2, 1], [0, 1/2]]` and `Y = [[2, 0], [-13/4, 1/2]]` of `SL₂(ℂ)` satisfy the
braid relation `X Y X = Y X Y`.  With `W = X⁻³ Y X Y⁻¹ X Y`, the word of the longitude of the
trefoil knot in the presentation `⟨x, y | x y x = y x y⟩` of its group, the products `X W` and
`X W⁻¹` have different traces: the representation tells the longitude from its inverse.  The
product `X⁶ W` is central, but `X⁶ W⁻¹` is not, and `W` does not have trace `2`.

* `CharacterVariety.exists_braid_pair_traces`: the traces.
-/

namespace CharacterVariety

open Matrix

/-- For the matrices `X = !![2, 1; 0, 2⁻¹]` and `Y = !![2, 0; -13 / 4, 2⁻¹]` of `SL₂(ℂ)` the braid
relation `X Y X = Y X Y` holds and, with `L = X⁻³ Y X Y⁻¹ X Y`, the traces of `X L`, `X L⁻¹`, `X⁶
L⁻¹` and `L⁻¹` are `-1025 / 32`, `-16385 / 128`, `-16777217 / 4096` and `-4097 / 64`. -/
private theorem braid_pair_traces_aux (X Y : SpecialLinearGroup (Fin 2) ℂ)
    (hX : X.1 = !![2, 1; 0, 2⁻¹]) (hY : Y.1 = !![2, 0; -13 / 4, 2⁻¹]) :
    X * Y * X = Y * X * Y ∧
      (X * (X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y)).1.trace = -1025 / 32 ∧
      (X * (X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y)⁻¹).1.trace = -16385 / 128 ∧
      (X ^ (6 : ℤ) * (X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y)⁻¹).1.trace = -16777217 / 4096 ∧
      ((X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y)⁻¹).1.trace = -4097 / 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul, hX, hY, Matrix.mul_fin_two]
    norm_num
  · rw [_root_.zpow_neg, zpow_ofNat]
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, hX, hY, pow_succ, pow_zero,
      one_mul, Matrix.mul_fin_two, Matrix.adjugate_fin_two_of, Matrix.trace_fin_two_of]
    norm_num
  · rw [_root_.zpow_neg, zpow_ofNat]
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, hX, hY, pow_succ, pow_zero,
      one_mul, Matrix.mul_fin_two, Matrix.adjugate_fin_two_of, Matrix.trace_fin_two_of]
    norm_num
  · rw [_root_.zpow_neg, zpow_ofNat, zpow_ofNat]
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, hX, hY, pow_succ, pow_zero,
      one_mul, Matrix.mul_fin_two, Matrix.adjugate_fin_two_of, Matrix.trace_fin_two_of]
    norm_num
  · rw [_root_.zpow_neg, zpow_ofNat]
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, hX, hY, pow_succ, pow_zero,
      one_mul, Matrix.mul_fin_two, Matrix.adjugate_fin_two_of, Matrix.trace_fin_two_of]
    norm_num

/-- The matrices `X = [[2, 1], [0, 1/2]]` and `Y = [[2, 0], [-13/4, 1/2]]` of `SL₂(ℂ)` satisfy
the braid relation `X Y X = Y X Y`, and with `W = X⁻³ Y X Y⁻¹ X Y` the product `X W` has trace
`-1025/32` while `X W⁻¹` has trace `-16385/128`; moreover `X⁶ W⁻¹` has trace `-16777217/4096`
and `W⁻¹` has trace `-4097/64`. -/
theorem exists_braid_pair_traces :
    ∃ X Y : SpecialLinearGroup (Fin 2) ℂ, X * Y * X = Y * X * Y ∧
      (X * (X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y)).1.trace = -1025 / 32 ∧
      (X * (X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y)⁻¹).1.trace = -16385 / 128 ∧
      (X ^ (6 : ℤ) * (X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y)⁻¹).1.trace = -16777217 / 4096 ∧
      ((X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y)⁻¹).1.trace = -4097 / 64 :=
  ⟨⟨!![2, 1; 0, 2⁻¹], by norm_num [Matrix.det_fin_two_of]⟩,
    ⟨!![2, 0; -13 / 4, 2⁻¹], by norm_num [Matrix.det_fin_two_of]⟩,
    braid_pair_traces_aux _ _ rfl rfl⟩

end CharacterVariety
