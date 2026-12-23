import Canon.Analysis.Complex.MobiusTransformation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.Parity
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Tests for Möbius transformations of the Riemann sphere

The clauses at the pole and at `∞`; the translations, dilatations, special conformal maps and the
inversion; composition is the matrix product, every Möbius transformation is a bijection, and two
matrices give the same transformation exactly when they agree up to sign (so the Möbius group is
`SL(2, ℂ) / {±1}`); the link with Mathlib's action of `GL(2, ℂ)` on `OnePoint ℂ`.
-/

namespace Matrix.SpecialLinearGroup

open scoped MatrixGroups OnePoint

/-! ### The clauses of the definition -/

/-- At a finite point that is not the pole, the value is `(a z + b) / (c z + d)`. -/
theorem mobiusMap_coe (g : SL(2, ℂ)) {z : ℂ} (h : g 1 0 * z + g 1 1 ≠ 0) :
    g.mobiusMap z = (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) : OnePoint ℂ) := by
  simp [mobiusMap, h]

/-- A finite point goes to `∞` exactly when it is the pole, `c z + d = 0`. -/
theorem mobiusMap_coe_eq_infty_iff (g : SL(2, ℂ)) (z : ℂ) :
    g.mobiusMap z = ∞ ↔ g 1 0 * z + g 1 1 = 0 := by
  by_cases h : g 1 0 * z + g 1 1 = 0 <;> simp [mobiusMap, h]

/-- When `c ≠ 0`, the point `-d / c` is sent to `∞`. -/
theorem mobiusMap_pole :
    ∀ g : SL(2, ℂ), g 1 0 ≠ 0 → g.mobiusMap ((-g 1 1 / g 1 0 : ℂ) : OnePoint ℂ) = ∞ := by
  intro g h
  rw [mobiusMap_coe_eq_infty_iff]
  field_simp
  ring

/-- When `c ≠ 0`, the point `∞` is sent to `a / c`. -/
theorem mobiusMap_infty :
    ∀ g : SL(2, ℂ), g 1 0 ≠ 0 → g.mobiusMap ∞ = ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ) := by
  intro g h
  simp [mobiusMap, h]

/-- The point `∞` is fixed exactly when `c = 0`. -/
theorem mobiusMap_infty_eq_infty_iff (g : SL(2, ℂ)) : g.mobiusMap ∞ = ∞ ↔ g 1 0 = 0 := by
  by_cases h : g 1 0 = 0 <;> simp [mobiusMap, h]

/-! ### The source's maps -/

/-- The translation `z ↦ z + a`, from the matrix `[[1, a], [0, 1]]`. -/
theorem mobiusMap_translation :
    ∀ a z : ℂ, mobiusMap ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩ (z : OnePoint ℂ) =
      ((z + a : ℂ) : OnePoint ℂ) := by
  intro a z
  simp [mobiusMap]

/-- A translation fixes `∞`. -/
theorem mobiusMap_translation_infty (a : ℂ) :
    mobiusMap ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩ ∞ = ∞ := by
  simp [mobiusMap]

/-- The dilatation or rotation `z ↦ l² z`, from the matrix `[[l, 0], [0, l⁻¹]]`. -/
theorem mobiusMap_dilatation (l : ℂ) (hl : l ≠ 0) (z : ℂ) :
    mobiusMap ⟨!![l, 0; 0, l⁻¹], by simp [Matrix.det_fin_two, hl]⟩ (z : OnePoint ℂ) =
      ((l ^ 2 * z : ℂ) : OnePoint ℂ) := by
  simp [mobiusMap, hl]
  field_simp

/-- Every dilatation or rotation `z ↦ l z`, `l ≠ 0`, is a Möbius transformation fixing `∞`. -/
theorem exists_mobiusMap_eq_mul (l : ℂ) (hl : l ≠ 0) :
    ∃ g : SL(2, ℂ), g.mobiusMap ∞ = ∞ ∧
      ∀ z : ℂ, g.mobiusMap (z : OnePoint ℂ) = ((l * z : ℂ) : OnePoint ℂ) := by
  obtain ⟨m, hm⟩ := IsAlgClosed.exists_eq_mul_self l
  have hm0 : m ≠ 0 := by rintro rfl; exact hl (by simpa using hm)
  refine ⟨⟨!![m, 0; 0, m⁻¹], by simp [Matrix.det_fin_two, hm0]⟩, ?_, fun z => ?_⟩
  · simp [mobiusMap]
  · rw [mobiusMap_dilatation m hm0, hm, sq]

/-- The special conformal map `z ↦ z / (1 - b z)`, from the matrix `[[1, 0], [-b, 1]]`. -/
theorem mobiusMap_specialConformal (b z : ℂ) (h : 1 - b * z ≠ 0) :
    mobiusMap ⟨!![1, 0; -b, 1], by simp [Matrix.det_fin_two]⟩ (z : OnePoint ℂ) =
      ((z / (1 - b * z) : ℂ) : OnePoint ℂ) := by
  simp [mobiusMap, h, neg_add_eq_sub]

/-- A special conformal map with `b ≠ 0` moves `∞`, to `-1 / b`, and sends `1 / b` to `∞`. -/
theorem mobiusMap_specialConformal_infty (b : ℂ) (hb : b ≠ 0) :
    mobiusMap ⟨!![1, 0; -b, 1], by simp [Matrix.det_fin_two]⟩ ∞ = ((-1 / b : ℂ) : OnePoint ℂ) ∧
    mobiusMap ⟨!![1, 0; -b, 1], by simp [Matrix.det_fin_two]⟩ ((1 / b : ℂ) : OnePoint ℂ) = ∞ := by
  refine ⟨?_, ?_⟩
  · simp [mobiusMap, hb]
    field_simp
  · simp [mobiusMap, hb]

/-- The inversion `z ↦ -1 / z`, from the matrix `[[0, -1], [1, 0]]`: it exchanges `0` and `∞`. -/
theorem mobiusMap_inversion :
    (∀ z : ℂ, z ≠ 0 → mobiusMap ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ (z : OnePoint ℂ) =
      ((-1 / z : ℂ) : OnePoint ℂ)) ∧
    mobiusMap ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ ((0 : ℂ) : OnePoint ℂ) = ∞ ∧
    mobiusMap ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · simp [mobiusMap, hz]
  · simp [mobiusMap]
  · simp [mobiusMap]

/-! ### Composition, and the link with Mathlib's action of `GL(2, ℂ)` -/

/-- The Möbius transformation of `g` is the action of `g` on `OnePoint ℂ` through Mathlib's action
of `GL(2, ℂ)` on the projective line. -/
theorem mobiusMap_eq_smul (g : SL(2, ℂ)) (z : OnePoint ℂ) :
    g.mobiusMap z = (g : GL (Fin 2) ℂ) • z := by
  cases z with
  | infty => rw [OnePoint.smul_infty_eq_ite]; rfl
  | coe z => rw [OnePoint.smul_some_eq_ite]; rfl

/-- The identity matrix gives the identity map. -/
theorem mobiusMap_one : (1 : SL(2, ℂ)).mobiusMap = id := by
  funext z
  rw [mobiusMap_eq_smul]
  exact (congrArg (· • z) (map_one toGL)).trans (one_smul _ z)

/-- The product of matrices gives the composite of the maps. -/
theorem mobiusMap_mul (g h : SL(2, ℂ)) : (g * h).mobiusMap = g.mobiusMap ∘ h.mobiusMap := by
  funext z
  rw [Function.comp_apply, mobiusMap_eq_smul, mobiusMap_eq_smul, mobiusMap_eq_smul]
  exact (congrArg (· • z) (map_mul toGL g h)).trans (mul_smul _ _ z)

/-- A Möbius transformation is a bijection of the sphere, with inverse given by the inverse
matrix. -/
theorem mobiusMap_bijective (g : SL(2, ℂ)) : Function.Bijective g.mobiusMap :=
  Function.bijective_iff_has_inverse.2 ⟨g⁻¹.mobiusMap,
    fun z => by rw [← Function.comp_apply (f := g⁻¹.mobiusMap), ← mobiusMap_mul, inv_mul_cancel,
      mobiusMap_one, id],
    fun z => by rw [← Function.comp_apply (f := g.mobiusMap), ← mobiusMap_mul, mul_inv_cancel,
      mobiusMap_one, id]⟩

/-- `-g` gives the same Möbius transformation as `g`. -/
theorem mobiusMap_neg (g : SL(2, ℂ)) : (-g).mobiusMap = g.mobiusMap := by
  funext z
  cases z with
  | infty =>
    by_cases h : g 1 0 = 0
    · simp [mobiusMap, h]
    · simp [mobiusMap, h, neg_div_neg_eq]
  | coe z =>
    by_cases h : g 1 0 * z + g 1 1 = 0
    · have h' : -(g 1 0 * z) + -g 1 1 = 0 := by rw [← neg_add, h, neg_zero]
      simp [mobiusMap, h, h']
    · have h' : -(g 1 0 * z) + -g 1 1 ≠ 0 := by rwa [← neg_add, neg_ne_zero]
      simp only [mobiusMap, OnePoint.elim_some, coe_neg, Matrix.neg_apply, neg_mul, h, h',
        if_false]
      rw [← neg_add, ← neg_add, neg_div_neg_eq]

/-- The kernel: a matrix gives the identity map exactly when it is `1` or `-1`. -/
theorem mobiusMap_eq_id_iff (g : SL(2, ℂ)) : g.mobiusMap = id ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have hc : g 1 0 = 0 := (mobiusMap_infty_eq_infty_iff g).1 (congrFun h ∞)
    have hdet : g 0 0 * g 1 1 = 1 := by
      have := g.det_coe
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at this
      exact this
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
    have h0 := congrFun h ((0 : ℂ) : OnePoint ℂ)
    have h1 := congrFun h ((1 : ℂ) : OnePoint ℂ)
    simp only [mobiusMap, OnePoint.elim_some, hc, zero_mul, zero_add, mul_zero, hd, if_false, id,
      OnePoint.coe_eq_coe, mul_one] at h0 h1
    have hb : g 0 1 = 0 := by
      rcases div_eq_zero_iff.1 h0 with h | h
      · exact h
      · exact absurd h hd
    have had : g 0 0 = g 1 1 := by
      rw [hb, add_zero, div_eq_one_iff_eq hd] at h1
      exact h1
    have hsq : g 1 1 * g 1 1 = 1 := by rw [← had]; rw [had] at hdet; rw [had]; exact hdet
    rcases mul_self_eq_one_iff.1 hsq with h11 | h11
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hb, had, h11]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hb, had, h11]
  · rintro (rfl | rfl)
    · exact mobiusMap_one
    · rw [mobiusMap_neg, mobiusMap_one]

/-- Two matrices give the same Möbius transformation exactly when they agree up to sign: the
group of Möbius transformations is `SL(2, ℂ) / {±1} = PSL(2, ℂ)`. -/
theorem mobiusMap_eq_mobiusMap_iff (g h : SL(2, ℂ)) :
    g.mobiusMap = h.mobiusMap ↔ g = h ∨ g = -h := by
  have key : g.mobiusMap = h.mobiusMap ↔ (h⁻¹ * g).mobiusMap = id := by
    constructor
    · intro e
      rw [mobiusMap_mul, e, ← mobiusMap_mul, inv_mul_cancel, mobiusMap_one]
    · intro e
      calc g.mobiusMap = (h * (h⁻¹ * g)).mobiusMap := by rw [mul_inv_cancel_left]
        _ = h.mobiusMap := by rw [mobiusMap_mul, e, Function.comp_id]
  rw [key, mobiusMap_eq_id_iff, inv_mul_eq_one, eq_comm (a := h), inv_mul_eq_iff_eq_mul, mul_neg,
    mul_one]

end Matrix.SpecialLinearGroup
