/-
The graphic of the cusp flip normal form.
-/
import Canon.Lemmas.Geometry.Manifold.CuspNormalForm

/-!
# The graphic of the cusp flip normal form

The derivative of the cusp flip normal form `(x₀, x₁³ + σx₁x₀ + τx₁²x₂, x₂)`, its fold points with
their indices, and its graphic: a surface with one parameter `s` in each time slice.

## Main results

* `ComplementaryLemmas.FlipForm.graphic_flipF`, `ComplementaryLemmas.FlipForm.foldGraphic_flipF`: the graphic and
  its fold surfaces.
-/

open Set Filter GenericMap
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.FlipForm

/-- The cusp flip normal form `(x₀, x₁³ + σx₁x₀ + τx₁²x₂, x₂)` with real coefficients. -/
def flipF (σ τ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 1 ^ 3 + σ * x 1 * x 0 + τ * x 1 ^ 2 * x 2, x 2]

/-- The library's cusp flip normal form of index `(ε, δ)` is `flipF ε δ`. -/
theorem normalForm_cuspFlip (ε : ℤˣ × ℤˣ) : SingularityType.cuspFlip.normalForm ε =
    flipF ((ε.1 : ℤ) : ℝ) ((ε.2 : ℤ) : ℝ) := rfl

/-- The derivative of the cusp flip normal form at `a`. -/
theorem fderiv_flipF (σ τ : ℝ) (a u : Fin 3 → ℝ) : fderiv ℝ (flipF σ τ) a u =
    ![u 0, (3 * a 1 ^ 2 + σ * a 0 + 2 * τ * a 1 * a 2) * u 1 + σ * a 1 * u 0 + τ * a 1 ^ 2 * u 2,
      u 2] := by
  have ha (i : Fin 3) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) i a
  have h1 := (((ha 1).pow 3).add (((ha 1).const_mul σ).mul (ha 0))).add
    ((((ha 1).pow 2).const_mul τ).mul (ha 2))
  have h (i : Fin 3) : DifferentiableAt ℝ (fun x => flipF σ τ x i) a := by
    fin_cases i
    exacts [(ha 0).differentiableAt, h1.differentiableAt, (ha 2).differentiableAt]
  rw [fderiv_pi h]
  funext i
  fin_cases i
  · exact congrArg (· u) (ha 0).fderiv
  · refine (congrArg (· u) h1.fderiv).trans ?_
    simp
    ring
  · exact congrArg (· u) (ha 2).fderiv

/-- The derivative in the direction of `x₁`. The cusp flip normal form is singular where it is
zero. -/
def slope (σ τ : ℝ) (a : Fin 3 → ℝ) : ℝ := 3 * a 1 ^ 2 + σ * a 0 + 2 * τ * a 1 * a 2

theorem surjective_fderiv_flipF_iff (σ τ : ℝ) (a : Fin 3 → ℝ) :
    Function.Surjective (fderiv ℝ (flipF σ τ) a) ↔ slope σ τ a ≠ 0 := by
  constructor
  · intro h h0
    obtain ⟨u, hu⟩ := h ![0, 1, 0]
    rw [fderiv_flipF] at hu
    have hu0 : u 0 = 0 := congrFun hu 0
    have hu2 : u 2 = 0 := congrFun hu 2
    have h1 : slope σ τ a * u 1 + σ * a 1 * u 0 + τ * a 1 ^ 2 * u 2 = 1 := congrFun hu 1
    simp [h0, hu0, hu2] at h1
  · intro h0 w
    refine ⟨![w 0, (w 1 - σ * a 1 * w 0 - τ * a 1 ^ 2 * w 2) / slope σ τ a, w 2], ?_⟩
    rw [fderiv_flipF]
    funext i
    fin_cases i
    · rfl
    · show slope σ τ a * (_ / slope σ τ a) + σ * a 1 * w 0 + τ * a 1 ^ 2 * w 2 = w 1
      rw [mul_div_cancel₀ _ h0]
      ring
    · rfl

/-- The second derivative along the lines on which `x₀` and `x₂` are constant. -/
theorem iteratedDeriv_flipF (σ τ : ℝ) (a v : Fin 3 → ℝ) (h0 : v 0 = 0) (h2 : v 2 = 0) :
    iteratedDeriv 2 (fun t : ℝ => flipF σ τ (a + t • v)) 0 =
      ![0, (6 * a 1 + 2 * τ * a 2) * v 1 ^ 2, 0] := by
  have hF : (fun t : ℝ => flipF σ τ (a + t • v)) = fun t =>
      ![a 0, (a 1 + t * v 1) ^ 3 + σ * a 0 * (a 1 + t * v 1) + τ * a 2 * (a 1 + t * v 1) ^ 2,
        a 2] := by
    funext t
    simp only [flipF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h2, mul_zero, add_zero]
    congr 2
    ring
  have hl (s : ℝ) : HasDerivAt (fun t : ℝ => a 1 + t * v 1) (v 1) s := by
    simpa using HasDerivAt.const_add (a 1) (HasDerivAt.mul_const (hasDerivAt_id s) (v 1))
  have hd : deriv (fun t : ℝ => ![a 0, (a 1 + t * v 1) ^ 3 + σ * a 0 * (a 1 + t * v 1) +
      τ * a 2 * (a 1 + t * v 1) ^ 2, a 2]) = fun s =>
        ![0, (3 * (a 1 + s * v 1) ^ 2 + σ * a 0 + 2 * τ * a 2 * (a 1 + s * v 1)) * v 1, 0] := by
    funext s
    refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact hasDerivAt_const _ _
    · refine ((((hl s).fun_pow 3).add ((hl s).const_mul (σ * a 0))).add
        (((hl s).fun_pow 2).const_mul (τ * a 2))).congr_deriv ?_
      simp
      ring
    · exact hasDerivAt_const _ _
  rw [hF, iteratedDeriv_succ, iteratedDeriv_one, hd]
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact hasDerivAt_const _ _
  · refine (((((hl 0).fun_pow 2).const_mul 3).add_const (σ * a 0)).add
      ((hl 0).const_mul (2 * τ * a 2))).mul_const (v 1) |>.congr_deriv ?_
    simp
    ring
  · exact hasDerivAt_const _ _

/-- A point `a` is a fold point of index `ε` of the cusp flip normal form exactly when it is
singular and `ε` is the sign of `-σa₁(3a₁ + τa₂)`. -/
theorem isFoldOfIndexAt_flipF_iff {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ) (a : Fin 3 → ℝ) (ε : ℤˣ) :
    IsFoldOfIndexAt (flipF σ τ) a ε ↔
      slope σ τ a = 0 ∧ 0 < -(((ε : ℤ) : ℝ) * σ * a 1 * (3 * a 1 + τ * a 2)) := by
  constructor
  · rintro ⟨hns, hw, v, hv, hker, c, hc, u, hu⟩
    have h0 : slope σ τ a = 0 := by
      by_contra h
      exact hns ((surjective_fderiv_flipF_iff σ τ a).2 h)
    have ha : a 1 ≠ 0 := by
      intro ha
      obtain ⟨u, h1, -⟩ := hw ![0, 1, 0]
      have h1 : slope σ τ a * u 1 + σ * a 1 * u 0 + τ * a 1 ^ 2 * u 2 = 1 := by
        rw [fderiv_flipF] at h1
        exact h1
      simp [h0, ha] at h1
    refine ⟨h0, ?_⟩
    rw [fderiv_flipF] at hker
    have v0 : v 0 = 0 := congrFun hker 0
    have v2 : v 2 = 0 := congrFun hker 2
    have v1 : v 1 ≠ 0 := fun h => hv (funext fun i => by fin_cases i; exacts [v0, h, v2])
    rw [iteratedDeriv_flipF σ τ a v v0 v2, fderiv_flipF] at hu
    have hu0 : 0 = c + u 0 := by simpa using congrFun hu 0
    have hu2 : 0 = u 2 := by simpa using congrFun hu 2
    have hu1 : (6 * a 1 + 2 * τ * a 2) * v 1 ^ 2 = c * 0 + (slope σ τ a * u 1 + σ * a 1 * u 0 +
      τ * a 1 ^ 2 * u 2) := by simpa [slope] using congrFun hu 1
    rw [h0, ← hu2, show u 0 = -c by linarith] at hu1
    -- `2(3a₁ + τa₂)v₁² = -σa₁c`
    have e : -(((ε : ℤ) : ℝ) * σ * a 1 * (3 * a 1 + τ * a 2)) * (2 * v 1 ^ 2) =
        ((ε : ℤ) : ℝ) * c * (σ * a 1) ^ 2 := by
      linear_combination (-(((ε : ℤ) : ℝ) * σ * a 1)) * hu1
    have h := mul_pos hc (pow_pos (abs_pos.2 (mul_ne_zero hσ ha)) 2)
    rw [sq_abs, ← e] at h
    exact pos_of_mul_pos_left h (by positivity)
  · rintro ⟨h0, hε⟩
    have ha : a 1 ≠ 0 := fun h => by simp [h] at hε
    have hσa : σ * a 1 ≠ 0 := mul_ne_zero hσ ha
    refine ⟨fun h => (surjective_fderiv_flipF_iff σ τ a).1 h h0,
      fun w => ⟨![(w 1 - τ * a 1 ^ 2 * w 2) / (σ * a 1), 0, w 2], ?_, ?_⟩, Pi.single 1 1, ?_, ?_,
      -((6 * a 1 + 2 * τ * a 2) / (σ * a 1)), ?_,
      ![(6 * a 1 + 2 * τ * a 2) / (σ * a 1), 0, 0], ?_⟩
    · rw [fderiv_flipF]
      show slope σ τ a * 0 + σ * a 1 * (_ / (σ * a 1)) + τ * a 1 ^ 2 * w 2 = w 1
      rw [mul_div_cancel₀ _ hσa]
      ring
    · rw [fderiv_flipF]
      rfl
    · intro h
      simpa using congrFun h 1
    · rw [fderiv_flipF]
      funext i
      fin_cases i
      · simp
      · simpa [slope] using h0
      · simp
    · have e : ((ε : ℤ) : ℝ) * -((6 * a 1 + 2 * τ * a 2) / (σ * a 1)) =
          -(((ε : ℤ) : ℝ) * σ * a 1 * (3 * a 1 + τ * a 2)) * 2 / (σ * a 1) ^ 2 := by
        field_simp
        ring
      rw [e]
      positivity
    · rw [iteratedDeriv_flipF σ τ a _ (by simp) (by simp), fderiv_flipF]
      funext i
      fin_cases i
      · simp
      · show (6 * a 1 + 2 * τ * a 2) * (Pi.single 1 1 : Fin 3 → ℝ) 1 ^ 2 =
          _ * (Pi.single 0 1 : Fin 3 → ℝ) 1 + (slope σ τ a * 0 + σ * a 1 * (_ / (σ * a 1)) +
            τ * a 1 ^ 2 * 0)
        rw [mul_div_cancel₀ _ hσa]
        simp
      · simp

/-- The values at the singular points with `x₁ = s`. -/
theorem eq_flipF_iff {σ : ℝ} (hσ : σ ^ 2 = 1) (τ s : ℝ) (z : Fin 3 → ℝ) :
    (∃ a, slope σ τ a = 0 ∧ a 1 = s ∧ flipF σ τ a = z) ↔
      z 0 = -σ * (3 * s ^ 2 + 2 * τ * s * z 2) ∧ z 1 = -(s ^ 2 * (2 * s + τ * z 2)) := by
  constructor
  · rintro ⟨a, h, rfl, rfl⟩
    have h0 : a 0 = -σ * (3 * a 1 ^ 2 + 2 * τ * a 1 * a 2) := by
      unfold slope at h
      linear_combination σ * h - a 0 * hσ
    refine ⟨h0, ?_⟩
    show a 1 ^ 3 + σ * a 1 * a 0 + τ * a 1 ^ 2 * a 2 = -(a 1 ^ 2 * (2 * a 1 + τ * a 2))
    rw [h0]
    linear_combination (-(a 1 * (3 * a 1 ^ 2 + 2 * τ * a 1 * a 2))) * hσ
  · rintro ⟨h0, h1⟩
    refine ⟨![z 0, s, z 2], ?_, rfl, ?_⟩
    · show 3 * s ^ 2 + σ * z 0 + 2 * τ * s * z 2 = 0
      rw [h0]
      linear_combination (-(3 * s ^ 2 + 2 * τ * s * z 2)) * hσ
    · funext i
      fin_cases i
      · rfl
      · show s ^ 3 + σ * s * z 0 + τ * s ^ 2 * z 2 = z 1
        rw [h0, h1]
        linear_combination (-(s * (3 * s ^ 2 + 2 * τ * s * z 2))) * hσ
      · rfl

/-- The graphic of the cusp flip normal form (`σ² = 1`). -/
theorem graphic_flipF {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : ℝ) :
    Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (flipF σ τ) =
      {z | ∃ s, z 0 = -σ * (3 * s ^ 2 + 2 * τ * s * z 2) ∧
        z 1 = -(s ^ 2 * (2 * s + τ * z 2))} := by
  ext z
  simp only [Manifold.graphic, Manifold.criticalSet, mfderiv_eq_fderiv, mem_image, mem_ofPred_eq,
    ← eq_flipF_iff hσ]
  have h (a : Fin 3 → ℝ) := (surjective_fderiv_flipF_iff σ τ a).not_left
  exact ⟨fun ⟨a, ha, e⟩ => ⟨a 1, a, (h a).1 ha, rfl, e⟩, fun ⟨_, a, ha, _, e⟩ => ⟨a, (h a).2 ha, e⟩⟩

/-- The fold graphic of index `ε` of the cusp flip normal form (`σ² = 1`). -/
theorem foldGraphic_flipF {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : ℝ) (ε : ℤˣ) :
    foldGraphic (flipF σ τ) ε =
      {z | ∃ s, 0 < -(((ε : ℤ) : ℝ) * σ * s * (3 * s + τ * z 2)) ∧
        z 0 = -σ * (3 * s ^ 2 + 2 * τ * s * z 2) ∧ z 1 = -(s ^ 2 * (2 * s + τ * z 2))} := by
  have h0 : σ ≠ 0 := fun h => by simp [h] at hσ
  ext z
  simp only [foldGraphic, mem_image, mem_ofPred_eq, isFoldOfIndexAt_flipF_iff h0,
    ← eq_flipF_iff hσ]
  constructor
  · rintro ⟨a, ⟨h, hε⟩, rfl⟩
    exact ⟨a 1, hε, a, h, rfl, rfl⟩
  · rintro ⟨_, hε, a, h, rfl, rfl⟩
    exact ⟨a, ⟨h, hε⟩, rfl⟩

end ComplementaryLemmas.FlipForm
