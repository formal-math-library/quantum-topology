/-
The Weil representation is determined by two of its formulas.
-/
import Canon.Lemmas.ComplementaryLemmas.Weil.Similitudes

/-!
# The Weil representation is determined by two of its formulas

A representation of `SL(2, F)` is determined by the operators of the matrices `(1 z; 0 1)` and, up
to a scalar, the operator of `(0 1; -1 0)`. So a group of similitudes carries a representation to
its conjugates as soon as it does so, up to scalars, for these matrices.

## Main results

* `ComplementaryLemmas.Weil.eq_of_weyl_eq_smul`
* `ComplementaryLemmas.Weil.commutation_of_weyl_eq_smul`
-/

open Matrix

noncomputable section

namespace ComplementaryLemmas.Weil

variable {F k V : Type*} [Field F] [Field k] [AddCommGroup V] [Module k V]

theorem weyl_mul_upper_mul_weyl :
    weyl F * upper (-1) * weyl F = upper 1 * weyl F * upper 1 := by
  refine SpecialLinearGroup.ext _ _ fun i j => ?_
  simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [upper, weyl]

theorem torus_eq (a : Fˣ) :
    torus a = weyl F * upper (a : F)⁻¹ * weyl F * upper (a : F) * weyl F * upper (a : F)⁻¹ := by
  refine SpecialLinearGroup.ext _ _ fun i j => ?_
  simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [upper, weyl, torus]

/-- Two representations of `SL(2, F)` agree if they agree on the matrices `(1 z; 0 1)` and their
operators of `(0 1; -1 0)` are proportional. -/
theorem eq_of_weyl_eq_smul {r r' : Representation k (SpecialLinearGroup (Fin 2) F) V}
    (hu : ∀ z, r' (upper z) = r (upper z)) {c : k} (hw : r' (weyl F) = c • r (weyl F)) :
    r' = r := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact MonoidHom.ext fun g => Subsingleton.elim _ _
  have hinv (s : Representation k (SpecialLinearGroup (Fin 2) F) V) (g) : s g ≠ 0 := fun h => by
    refine one_ne_zero (α := Module.End k V) ?_
    rw [← map_one s, ← inv_mul_cancel g, map_mul, h, mul_zero]
  have h1 := congrArg r' (weyl_mul_upper_mul_weyl (F := F))
  have h2 := congrArg r (weyl_mul_upper_mul_weyl (F := F))
  simp only [map_mul, hu, hw, smul_mul_assoc, mul_smul_comm] at h1
  simp only [← map_mul] at h1
  rw [weyl_mul_upper_mul_weyl, smul_smul] at h1
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hinv r' _ (hw.trans (zero_smul _ _))
  have hc : c = 1 := mul_left_cancel₀ hc0 ((smul_left_injective k (hinv r _) h1).trans
    (mul_one c).symm)
  rw [hc, one_smul] at hw
  refine MonoidHom.ext fun g => ?_
  induction g using generator_induction with
  | hu x => exact hu x
  | ht a => simp only [torus_eq, map_mul, hu, hw]
  | hw => exact hw
  | hm g g' h h' => rw [map_mul, map_mul, h, h']

/-- **A group of similitudes carries a representation to its conjugates** if it does so for the
matrices `(1 z; 0 1)` and, up to scalars, for `(0 1; -1 0)`. -/
theorem commutation_of_weyl_eq_smul {H : Type*} [Group H] {ν : H →* Fˣ} {ρ : Representation k H V}
    {r : Representation k (SpecialLinearGroup (Fin 2) F) V}
    (hu : ∀ h z, ρ h * r (upper z) = r (upper (ν h * z)) * ρ h) {c : H → k}
    (hw : ∀ h, r (torus (ν h)) * r (weyl F) * ρ h = c h • (ρ h * r (weyl F))) (h : H) (g) :
    ρ h * r g = r (conjDiag (ν h) g) * ρ h := by
  have h1 : ρ h * ρ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : ρ h⁻¹ * ρ h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  let r' : Representation k (SpecialLinearGroup (Fin 2) F) V :=
    { toFun g := ρ h⁻¹ * r (conjDiag (ν h) g) * ρ h
      map_one' := by
        have : conjDiag (ν h) 1 = 1 := SpecialLinearGroup.ext _ _ fun i j => by
          fin_cases i <;> fin_cases j <;> simp [conjDiag]
        rw [this, map_one, mul_one, h2]
      map_mul' g g' := by
        rw [conjDiag_mul, map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc (ρ h) (ρ h⁻¹), h1, one_mul] }
  have key : r' = r := by
    refine eq_of_weyl_eq_smul (c := c h) (fun z => ?_) ?_
    · have : conjDiag (ν h) (upper z) = upper (ν h * z) := SpecialLinearGroup.ext _ _ fun i j => by
        fin_cases i <;> fin_cases j <;> simp [conjDiag, upper]
      change ρ h⁻¹ * r (conjDiag (ν h) (upper z)) * ρ h = _
      rw [this, mul_assoc, ← hu, ← mul_assoc, h2, one_mul]
    · have : conjDiag (ν h) (weyl F) = torus (ν h) * weyl F := by
        refine SpecialLinearGroup.ext _ _ fun i j => ?_
        rw [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [conjDiag, weyl, torus]
      change ρ h⁻¹ * r (conjDiag (ν h) (weyl F)) * ρ h = _
      rw [this, map_mul, mul_assoc, hw, mul_smul_comm, ← mul_assoc, h2, one_mul]
  have h3 : ρ h⁻¹ * r (conjDiag (ν h) g) * ρ h = r g := DFunLike.congr_fun key g
  rw [← h3, ← mul_assoc, ← mul_assoc, h1, one_mul]

end ComplementaryLemmas.Weil

end
