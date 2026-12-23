import Canon.Algebra.Vertex.Rational
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

open scoped MatrixGroups UpperHalfPlane

namespace UpperHalfPlane

/-- A matrix `g ∈ SL(2, ℤ)` acts on `τ ∈ ℍ` by `τ ↦ (g₀₀ τ + g₀₁)/(g₁₀ τ + g₁₁)`, written with
the integer entries cast to `ℂ`: the print's formula.
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory.

Catalogue: qt-def-modular-invariance. -/
theorem coe_modularGroup_smul (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]

/-- The kernel of the action of `SL(2, ℤ)` on `ℍ` is `{1, -1}`: a matrix fixes every point of
`ℍ` iff it is `±1`. So the action is that of `PSL(2, ℤ)` (Mathlib: `SL(2, ℤ)` modulo its
centre; centre `= {±1}` not shown here), faithfully, and
invariance under `SL(2, ℤ)` is the printed invariance under `PSL(2, ℤ)`.
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory.
Catalogue: qt-def-modular-invariance. -/
theorem modularGroup_smul_eq_self_iff (g : SL(2, ℤ)) :
    (∀ τ : ℍ, g • τ = τ) ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have key : ∀ τ : ℍ,
        (g 0 0 : ℂ) * τ + g 0 1 = (τ : ℂ) * ((g 1 0 : ℂ) * τ + g 1 1) := by
      intro τ
      have h1 := congrArg ((↑) : ℍ → ℂ) (h τ)
      rw [coe_modularGroup_smul] at h1
      have hd : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
        intro hz
        rw [hz, div_zero] at h1
        have := τ.im_pos
        rw [← coe_im, ← h1, Complex.zero_im] at this
        exact lt_irrefl 0 this
      rw [div_eq_iff hd] at h1
      rw [h1, mul_comm]
    have k1 := key I
    have k2 := key (mk (2 * Complex.I) (by simp))
    simp only [coe_I, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at k1 k2
    have hb : g 0 1 = -g 1 0 := by exact_mod_cast (by linarith [k1.1] : (g 0 1 : ℝ) = -g 1 0)
    have hb' : g 0 1 = -4 * g 1 0 := by
      exact_mod_cast (by linarith [k2.1] : (g 0 1 : ℝ) = -4 * g 1 0)
    have ha : g 0 0 = g 1 1 := by exact_mod_cast (by linarith [k1.2] : (g 0 0 : ℝ) = g 1 1)
    have hc : g 1 0 = 0 := by omega
    have hb0 : g 0 1 = 0 := by omega
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.det_coe
      rwa [Matrix.det_fin_two] at this
    rw [hb0, hc, ← ha, zero_mul, sub_zero] at hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h0 | h0
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, hb0, hc, ← ha]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, hb0, hc, ← ha]
  · rintro (rfl | rfl) τ
    · exact one_smul _ τ
    · rw [ModularGroup.SL_neg_smul, one_smul]

/-- Two matrices of `SL(2, ℤ)` induce the same map of `ℍ` iff they agree up to the sign `±1`.
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory.

Catalogue: qt-def-modular-invariance. -/
theorem modularGroup_smul_eq_smul_iff (g h : SL(2, ℤ)) :
    (∀ τ : ℍ, g • τ = h • τ) ↔ g = h ∨ g = -h := by
  have e : (∀ τ : ℍ, g • τ = h • τ) ↔ ∀ τ : ℍ, (h⁻¹ * g) • τ = τ := by
    refine forall_congr' fun τ => ?_
    rw [mul_smul, inv_smul_eq_iff]
  rw [e, modularGroup_smul_eq_self_iff, inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, mul_one,
    mul_neg, mul_one]

/-- Mathlib's `ModularGroup.S` renders the print's `S : τ ↦ -1/τ`: a matrix of `SL(2, ℤ)`
acts on `ℍ` as `τ ↦ -1/τ` iff it is `S` or `-S`. So `S` induces the printed map, and the printed
map fixes `S` up to the sign, the two lifts of the one class in `PSL(2, ℤ)`.
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory.
Catalogue: qt-def-modular-invariance. -/
theorem modularGroup_smul_eq_neg_inv_iff (g : SL(2, ℤ)) :
    (∀ τ : ℍ, ((g • τ : ℍ) : ℂ) = -1 / τ) ↔ g = ModularGroup.S ∨ g = -ModularGroup.S := by
  rw [← modularGroup_smul_eq_smul_iff]
  refine forall_congr' fun τ => ?_
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / τ := by
    rw [modular_S_smul, coe_mk, inv_neg, neg_div, one_div]
  rw [UpperHalfPlane.ext_iff, hS]

/-- Mathlib's `ModularGroup.T` renders the print's `T : τ ↦ τ + 1`: a matrix of
`SL(2, ℤ)` acts on `ℍ` as `τ ↦ τ + 1` iff it is `T` or `-T`. So `T` induces the printed map, and
the printed map fixes `T` up to the sign, the two lifts of the one class in `PSL(2, ℤ)`.
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory.
Catalogue: qt-def-modular-invariance. -/
theorem modularGroup_smul_eq_add_one_iff (g : SL(2, ℤ)) :
    (∀ τ : ℍ, ((g • τ : ℍ) : ℂ) = τ + 1) ↔ g = ModularGroup.T ∨ g = -ModularGroup.T := by
  rw [← modularGroup_smul_eq_smul_iff]
  refine forall_congr' fun τ => ?_
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = τ + 1 := by
    rw [modular_T_smul, coe_vadd, Complex.ofReal_one, add_comm]
  rw [UpperHalfPlane.ext_iff, hT]

/-- The print's generation by `T` and `S`, read in `PSL(2, ℤ)`
(Mathlib: `SL(2, ℤ)` modulo its centre; centre `= {±1}` not shown here): the classes of
Mathlib's `ModularGroup.S` and `ModularGroup.T` generate `PSL(2, ℤ)`. This is the image of
Mathlib's `SpecialLinearGroup.SL2Z_generators` (`S`, `T` generate `SL(2, ℤ)`) in the quotient.
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory.
Catalogue: qt-def-modular-invariance. -/
theorem modularGroup_psl_closure_S_T :
    Subgroup.closure {QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) ModularGroup.S,
      QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) ModularGroup.T} = (⊤ : Subgroup PSL(2, ℤ)) := by
  have h := congrArg (Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
    SpecialLinearGroup.SL2Z_generators
  rw [MonoidHom.map_closure, Set.image_pair,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
  exact h

/-- `UpperHalfPlane.IsModularInvariant` is the print's condition in its own coordinates:
`Z((aτ + b)/(cτ + d)) = Z(τ)` for all integers `a, b, c, d` with `ad - bc = 1` and all `τ ∈ ℍ`.
Here `Z` is any function on `ℂ` (values in any type `K`), read on `ℍ`.
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory.
Catalogue: qt-def-modular-invariance. -/
theorem isModularInvariant_iff_forall_int {K : Type*} (Z : ℂ → K) :
    IsModularInvariant (fun τ : ℍ => Z τ) ↔
      ∀ a b c d : ℤ, a * d - b * c = 1 →
        ∀ τ : ℍ, Z ((a * τ + b) / (c * τ + d)) = Z τ := by
  constructor
  · intro h a b c d hdet τ
    let g : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩
    have hg : Z ((g • τ : ℍ) : ℂ) = Z τ := h g τ
    rw [coe_modularGroup_smul] at hg
    simpa [g] using hg
  · intro h g τ
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.det_coe
      rwa [Matrix.det_fin_two] at this
    show Z ((g • τ : ℍ) : ℂ) = Z τ
    rw [coe_modularGroup_smul]
    exact h _ _ _ _ hdet τ

end UpperHalfPlane
