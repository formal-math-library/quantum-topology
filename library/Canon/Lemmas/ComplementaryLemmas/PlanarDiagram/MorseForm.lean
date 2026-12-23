/-
The graphic of the 2D Morse normal form.
-/
import Canon.Lemmas.Geometry.Manifold.CuspNormalForm

/-!
# The graphic of the 2D Morse normal form

The derivative and the second derivatives of the 2D Morse normal form `(x₀, σx₀² + τx₁², x₂)`, its
fold points with their indices, and its graphic, the parabola `y₁ = σy₀²` times the line.  The two
arms of the parabola have opposite fold indices.

## Main results

* `ComplementaryLemmas.MorseForm.graphic_morseF`, `ComplementaryLemmas.MorseForm.foldGraphic_morseF`: the graphic
  and its two arms.
-/

open Set Filter GenericMap
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.MorseForm

/-- The 2D Morse normal form `(x₀, σx₀² + τx₁², x₂)` with real coefficients `σ`, `τ`. -/
def morseF (σ τ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0, σ * x 0 ^ 2 + τ * x 1 ^ 2, x 2]

/-- The library's 2D Morse normal form of index `(ε, δ)` is `morseF ε δ`. -/
theorem normalForm_morse2D (ε : ℤˣ × ℤˣ) : SingularityType.morse2D.normalForm ε =
    morseF ((ε.1 : ℤ) : ℝ) ((ε.2 : ℤ) : ℝ) := rfl

/-- The derivative of the 2D Morse normal form along the line `t ↦ a + t • v`. -/
theorem hasDerivAt_morseF_line (σ τ : ℝ) (a v : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => morseF σ τ (a + t • v))
      ![v 0, 2 * σ * (a 0 + s * v 0) * v 0 + 2 * τ * (a 1 + s * v 1) * v 1, v 2] s := by
  have hl : ∀ i, HasDerivAt (fun t : ℝ => a i + t * v i) (v i) s := fun i => by
    simpa using HasDerivAt.const_add (a i) (HasDerivAt.mul_const (hasDerivAt_id s) (v i))
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hl 0
  · show HasDerivAt (fun t : ℝ => σ * (a 0 + t * v 0) ^ 2 + τ * (a 1 + t * v 1) ^ 2) _ s
    refine HasDerivAt.congr_deriv (((hl 0).fun_pow 2).const_mul σ |>.add
      (((hl 1).fun_pow 2).const_mul τ)) ?_
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    ring
  · exact hl 2

/-- The 2D Morse normal form is differentiable. -/
theorem differentiable_morseF (σ τ : ℝ) : Differentiable ℝ (morseF σ τ) := by
  intro x
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 0) x
    fun_prop
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => σ * x 0 ^ 2 + τ * x 1 ^ 2) x
    fun_prop
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 2) x
    fun_prop

/-- The derivative of the 2D Morse normal form at `a`. -/
theorem fderiv_morseF (σ τ : ℝ) (a u : Fin 3 → ℝ) :
    fderiv ℝ (morseF σ τ) a u = ![u 0, 2 * σ * a 0 * u 0 + 2 * τ * a 1 * u 1, u 2] := by
  rw [CuspForm.fderiv_apply_of_line (differentiable_morseF σ τ a)
    (hasDerivAt_morseF_line σ τ a u 0)]
  simp

/-- The derivative of the 2D Morse normal form at `a` is onto exactly off the plane `a₁ = 0`. -/
theorem surjective_fderiv_morseF_iff {σ τ : ℝ} (hτ : τ ≠ 0) (a : Fin 3 → ℝ) :
    Function.Surjective (fderiv ℝ (morseF σ τ) a) ↔ a 1 ≠ 0 := by
  constructor
  · intro h h0
    obtain ⟨u, hu⟩ := h ![0, 1, 0]
    rw [fderiv_morseF] at hu
    have hu0 : u 0 = 0 := by simpa using congrFun hu 0
    have := congrFun hu 1
    simp [h0, hu0] at this
  · intro h0 w
    refine ⟨![w 0, (w 1 - 2 * σ * a 0 * w 0) / (2 * τ * a 1), w 2], ?_⟩
    rw [fderiv_morseF]
    ext i
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      ring
    · rfl

/-- The second derivative of the 2D Morse normal form along the line `t ↦ a + t • v`, at `0`. -/
theorem iteratedDeriv_two_morseF_line (σ τ : ℝ) (a v : Fin 3 → ℝ) :
    iteratedDeriv 2 (fun t : ℝ => morseF σ τ (a + t • v)) 0 =
      ![0, 2 * σ * v 0 ^ 2 + 2 * τ * v 1 ^ 2, 0] := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv (fun t : ℝ => morseF σ τ (a + t • v)) = fun s =>
      ![v 0, 2 * σ * (a 0 + s * v 0) * v 0 + 2 * τ * (a 1 + s * v 1) * v 1, v 2] := by
    funext s
    exact (hasDerivAt_morseF_line σ τ a v s).deriv
  rw [hd]
  have hl : ∀ i, HasDerivAt (fun t : ℝ => a i + t * v i) (v i) 0 := fun i => by
    simpa using HasDerivAt.const_add (a i) (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (v i))
  have h2 : HasDerivAt (fun s : ℝ =>
      ![v 0, 2 * σ * (a 0 + s * v 0) * v 0 + 2 * τ * (a 1 + s * v 1) * v 1, v 2])
      ![0, 2 * σ * v 0 ^ 2 + 2 * τ * v 1 ^ 2, 0] 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_const _ _
    · refine HasDerivAt.congr_deriv ((((hl 0).const_mul (2 * σ)).mul_const (v 0)).add
        (((hl 1).const_mul (2 * τ)).mul_const (v 1))) ?_
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    · exact hasDerivAt_const _ _
  exact h2.deriv

/-- A point `a` is a fold point of index `ε` of the 2D Morse normal form exactly when `a₁ = 0` and
`ε` is the sign of `-στa₀`. -/
theorem isFoldOfIndexAt_morseF_iff {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0) (a : Fin 3 → ℝ) (ε : ℤˣ) :
    IsFoldOfIndexAt (morseF σ τ) a ε ↔ a 1 = 0 ∧ 0 < -(((ε : ℤ) : ℝ) * σ * τ * a 0) := by
  constructor
  · rintro ⟨hns, -, v, hv, hker, c, hc, u, hu⟩
    have h0 : a 1 = 0 := by
      by_contra h
      exact hns ((surjective_fderiv_morseF_iff hτ a).2 h)
    refine ⟨h0, ?_⟩
    rw [fderiv_morseF] at hker
    have hv0 : v 0 = 0 := by simpa using congrFun hker 0
    have hv2 : v 2 = 0 := by simpa using congrFun hker 2
    have hv1 : v 1 ≠ 0 := by
      intro h
      apply hv
      ext i
      fin_cases i
      · exact hv0
      · exact h
      · exact hv2
    rw [iteratedDeriv_two_morseF_line, fderiv_morseF] at hu
    have hu0 : 0 = c + u 0 := by simpa using congrFun hu 0
    have hu1 : 2 * τ * v 1 ^ 2 = 2 * σ * a 0 * u 0 := by
      simpa [h0, hv0] using congrFun hu 1
    have hpos : 0 < v 1 ^ 2 := by positivity
    have hτ2 : 0 < τ ^ 2 := by positivity
    -- `τ v₁² = -σ a₀ c`, so `-ε σ τ a₀` has the sign of `ε τ² v₁² c`
    have hk : τ * v 1 ^ 2 = -(σ * a 0 * c) := by
      have hu0' : u 0 = -c := by linarith
      rw [hu0'] at hu1
      linarith
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact lt_irrefl 0 hc
    have hc2 : 0 < c ^ 2 := by positivity
    have h1 : -(((ε : ℤ) : ℝ) * σ * τ * a 0) * c ^ 2 = ((ε : ℤ) : ℝ) * c * (τ ^ 2 * v 1 ^ 2) := by
      linear_combination (-(((ε : ℤ) : ℝ) * c * τ)) * hk
    have h2 : 0 < -(((ε : ℤ) : ℝ) * σ * τ * a 0) * c ^ 2 := by
      rw [h1]
      positivity
    exact pos_of_mul_pos_left h2 hc2.le
  · rintro ⟨h0, hε⟩
    have ha0 : a 0 ≠ 0 := by
      intro h
      rw [h, mul_zero, neg_zero] at hε
      exact lt_irrefl 0 hε
    refine ⟨fun h => (surjective_fderiv_morseF_iff hτ a).1 h h0,
      fun w => ⟨![w 1 / (2 * σ * a 0), 0, w 2], ?_, ?_⟩, Pi.single 1 1, ?_, ?_,
      -(τ / (σ * a 0)), ?_, ![τ / (σ * a 0), 0, 0], ?_⟩
    · rw [fderiv_morseF]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, add_zero]
      field_simp
    · rw [fderiv_morseF]
      rfl
    · intro h
      have := congrFun h 1
      simp at this
    · rw [fderiv_morseF]
      ext i
      fin_cases i
      · simp
      · simp [h0]
      · simp
    · have hs : 0 < (σ * a 0) ^ 2 := by positivity
      have h1 : ((ε : ℤ) : ℝ) * -(τ / (σ * a 0)) =
          -(((ε : ℤ) : ℝ) * σ * τ * a 0) / (σ * a 0) ^ 2 := by
        field_simp
      rw [h1]
      exact div_pos hε hs
    · rw [iteratedDeriv_two_morseF_line, fderiv_morseF]
      ext i
      fin_cases i
      · simp
      · simp [h0]
        field_simp
      · simp

/-- The graphic of the 2D Morse normal form: the parabola `y₁ = σy₀²` times the line. -/
theorem graphic_morseF {σ τ : ℝ} (hτ : τ ≠ 0) :
    Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (morseF σ τ) = {z | z 1 = σ * z 0 ^ 2} := by
  ext z
  simp only [Manifold.graphic, Manifold.criticalSet, mfderiv_eq_fderiv, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h0 : a 1 = 0 := by
      by_contra h
      exact ha ((surjective_fderiv_morseF_iff hτ a).2 h)
    show σ * a 0 ^ 2 + τ * a 1 ^ 2 = σ * a 0 ^ 2
    rw [h0]
    ring
  · intro hz
    refine ⟨![z 0, 0, z 2], fun h => (surjective_fderiv_morseF_iff hτ _).1 h rfl, ?_⟩
    ext i
    fin_cases i
    · rfl
    · show σ * z 0 ^ 2 + τ * 0 ^ 2 = z 1
      rw [hz]
      ring
    · rfl

/-- The fold graphic of index `ε` of the 2D Morse normal form: the arm of the parabola on which
`-στy₀` has the sign `ε`. -/
theorem foldGraphic_morseF {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0) (ε : ℤˣ) :
    foldGraphic (morseF σ τ) ε =
      {z | z 1 = σ * z 0 ^ 2 ∧ 0 < -(((ε : ℤ) : ℝ) * σ * τ * z 0)} := by
  ext z
  simp only [foldGraphic, mem_image, mem_ofPred_eq, isFoldOfIndexAt_morseF_iff hσ hτ]
  constructor
  · rintro ⟨a, ⟨h0, hε⟩, rfl⟩
    refine ⟨?_, hε⟩
    show σ * a 0 ^ 2 + τ * a 1 ^ 2 = σ * a 0 ^ 2
    rw [h0]
    ring
  · rintro ⟨hz, hε⟩
    refine ⟨![z 0, 0, z 2], ⟨rfl, hε⟩, ?_⟩
    ext i
    fin_cases i
    · rfl
    · show σ * z 0 ^ 2 + τ * 0 ^ 2 = z 1
      rw [hz]
      ring
    · rfl

end ComplementaryLemmas.MorseForm

end
