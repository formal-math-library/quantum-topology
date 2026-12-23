import Canon.AlgebraicTopology.InstantonFloer.Cobordism.Moduli.Tied
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace InstantonFloerCobordismModuliTiedSanity

open InstantonFloer.Cobordism

/-- Evaluation at `t = 2` extends by zero from the outgoing end `[0, ∞)`.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem isEndExtension_one_eval_two :
    IsEndExtension 1 (LinearMap.proj 2 : (ℝ → ℝ) →ₗ[ℝ] ℝ) :=
  fun f hf => hf 2 (by norm_num)

/-- Evaluation at `t = -2` extends by zero from the incoming end `(-∞, 0]`.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem isEndExtension_neg_one_eval_neg_two :
    IsEndExtension (-1) (LinearMap.proj (-2) : (ℝ → ℝ) →ₗ[ℝ] ℝ) :=
  fun f hf => hf (-2) (by norm_num)

/-- Evaluation at `t = -1` does not extend by zero from the outgoing end: `f = 0` on `[0, ∞)` and
`f = 1` on `(-∞, 0)` has `f (-1) = 1 ≠ 0`.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem not_isEndExtension_one_eval_neg_one :
    ¬ IsEndExtension 1 (LinearMap.proj (-1) : (ℝ → ℝ) →ₗ[ℝ] ℝ) := by
  intro h
  have := h (fun t => if 0 ≤ t then 0 else 1) (fun t ht => if_pos (by linarith))
  norm_num at this

/-- Without `IsEndExtension 1 ext₀`, `ext₀` may read `t < 0`, where `EndCutoffs` does not
constrain `φ`: with `ext₀` the evaluation at `t = -1`, every end cutoff `c` has a second one that
agrees with it on `[0, ∞)` (and in `ψ`) and gives another perturbation.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem exists_perturbation_ne_eval_neg_one (c : EndCutoffs) :
    ∃ c' : EndCutoffs, (∀ t, 0 ≤ t → c'.φ t = c.φ t) ∧ c'.ψ = c.ψ ∧
      perturbation c' (0 : (ℝ → ℝ) →ₗ[ℝ] ℝ) (LinearMap.proj (-1) : (ℝ → ℝ) →ₗ[ℝ] ℝ) 0 0
          (fun A _ => A) 0 (1 : ℝ) ≠
        perturbation c (0 : (ℝ → ℝ) →ₗ[ℝ] ℝ) (LinearMap.proj (-1) : (ℝ → ℝ) →ₗ[ℝ] ℝ) 0 0
          (fun A _ => A) 0 (1 : ℝ) := by
  refine ⟨{ φ := fun t => c.φ t + expNegInvGlue (-t)
            ψ := c.ψ
            contDiff_φ := c.contDiff_φ.add (expNegInvGlue.contDiff.comp contDiff_neg)
            contDiff_ψ := c.contDiff_ψ
            φ_eq_one := fun t ht => by
              rw [c.φ_eq_one t ht, expNegInvGlue.zero_of_nonpos (by linarith), add_zero]
            φ_eq_zero := by
              obtain ⟨δ, hδ, h⟩ := c.φ_eq_zero
              exact ⟨δ, hδ, fun t ht => by
                rw [h t ht, expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr ht.1), add_zero]⟩
            support_ψ := c.support_ψ
            ψ_ne_zero := c.ψ_ne_zero }, fun t ht => ?_, rfl, ?_⟩
  · change c.φ t + expNegInvGlue (-t) = c.φ t
    rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr ht), add_zero]
  · norm_num [perturbation, EndCutoffs.endTerm]

/-- With `ext₁` the evaluation at `t = -2` and `ext₀` at `t = 2` (each reads its own end), and
`(π, π') = (A, 0)` on both ends, `V̂(A) = 2A`; with `F_A^+ = A` equation (16) reads `3A = 0`:
`A = 0` solves it and `A = 1` does not.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem isCobordismASD_eval (c : EndCutoffs) :
    IsCobordismASD c (LinearMap.proj (-2) : (ℝ → ℝ) →ₗ[ℝ] ℝ)
        (LinearMap.proj 2 : (ℝ → ℝ) →ₗ[ℝ] ℝ) (fun A _ => A) 0 (fun A _ => A) 0
        (fun A : ℝ => A) 0 ∧
      ¬ IsCobordismASD c (LinearMap.proj (-2) : (ℝ → ℝ) →ₗ[ℝ] ℝ)
        (LinearMap.proj 2 : (ℝ → ℝ) →ₗ[ℝ] ℝ) (fun A _ => A) 0 (fun A _ => A) 0
        (fun A : ℝ => A) 1 := by
  have h2 : c.φ 2 = 1 := c.φ_eq_one 2 (by norm_num)
  refine ⟨?_, ?_⟩
  · norm_num [IsCobordismASD, IsPerturbedASD, perturbation, EndCutoffs.endTerm]
  · norm_num [IsCobordismASD, IsPerturbedASD, perturbation, EndCutoffs.endTerm, h2]

/-- Toy bundle maps over one bundle: `ℝˣ`. -/
abbrev Gau : Unit → Unit → Type := fun _ _ => ℝˣ

/-- Scaling by a unit. -/
def scale : ∀ P P' : Unit, Gau P P' → ℝ → ℝ := fun _ _ u x => (u : ℝ) * x

/-- `ℝˣ` scaling boundary connections, with `detOne u` meaning `u² = 1` (the maps `±1`), is a
gauge groupoid over the gauge classes `x ↦ x²`: each map is its own inverse, composites are
products.
Catalogue: qt-def-isomorphism-of-marked-bundle-choices-and-the-class-z-on-a-co. -/
theorem isGaugeGroupoid_sign :
    IsGaugeGroupoid Gau (fun _ _ u => (u : ℝ) ^ 2 = 1) scale scale (fun x : ℝ => x ^ 2)
      (fun x : ℝ => x ^ 2) :=
  { refl := fun _ => ⟨(1 : ℝˣ), by norm_num, fun B => by norm_num [scale],
      fun B => by norm_num [scale]⟩
    symm := fun _ _ u hu => ⟨u, hu, fun B => by rw [scale, scale, ← mul_assoc, ← sq, hu, one_mul],
      fun B => by rw [scale, scale, ← mul_assoc, ← sq, hu, one_mul]⟩
    trans := fun _ _ _ u v hu hv => ⟨(u : ℝˣ) * (v : ℝˣ),
      by rw [Units.val_mul, mul_pow, hu, hv, one_mul],
      fun B => by rw [scale, scale, scale, Units.val_mul, mul_assoc],
      fun B => by rw [scale, scale, scale, Units.val_mul, mul_assoc]⟩
    q_act := fun _ _ u hu => ⟨fun B => by rw [scale, mul_pow, hu, one_mul],
      fun B => by rw [scale, mul_pow, hu, one_mul]⟩ }

/-- A near miss: with `detOne u` meaning `u = 2`, no determinant-1 map acts as the identity, so
`refl` fails.
Catalogue: qt-def-isomorphism-of-marked-bundle-choices-and-the-class-z-on-a-co. -/
theorem not_isGaugeGroupoid_two :
    ¬ IsGaugeGroupoid Gau (fun _ _ u => (u : ℝ) = 2) scale scale (fun x : ℝ => x ^ 2)
      (fun x : ℝ => x ^ 2) := by
  intro h
  obtain ⟨u, hu, h₁, -⟩ := h.refl ()
  have := h₁ 1
  rw [scale, hu] at this
  norm_num at this

/-- Over a gauge groupoid, isomorphism of marked choices is an equivalence relation.
Catalogue: qt-def-isomorphism-of-marked-bundle-choices-and-the-class-z-on-a-co. -/
theorem iso_equivalence_of_isGaugeGroupoid {Bun 𝒞₁ 𝒞₀ B₁ B₀ : Type} {Gau : Bun → Bun → Type}
    {detOne : ∀ P P', Gau P P' → Prop} {act₁ : ∀ P P', Gau P P' → 𝒞₁ → 𝒞₁}
    {act₀ : ∀ P P', Gau P P' → 𝒞₀ → 𝒞₀} {adm : Bun → Prop} {q₁ : 𝒞₁ → B₁} {q₀ : 𝒞₀ → B₀}
    {β₁ : B₁} {β₀ : B₀} (h : IsGaugeGroupoid Gau detOne act₁ act₀ q₁ q₀) :
    Equivalence (MarkedChoice.Iso Gau detOne act₁ act₀ (adm := adm) (q₁ := q₁) (q₀ := q₀)
      (β₁ := β₁) (β₀ := β₀)) := by
  refine ⟨fun c => ?_, fun {c c'} hc => ?_, fun {c c' c''} hc hc' => ?_⟩
  · obtain ⟨u, hu, h₁, h₀⟩ := h.refl c.bundle
    exact ⟨u, hu, h₁ _, h₀ _⟩
  · obtain ⟨u, hu, h₁, h₀⟩ := hc
    obtain ⟨v, hv, k₁, k₀⟩ := h.symm _ _ u hu
    exact ⟨v, hv, by rw [← h₁, k₁], by rw [← h₀, k₀]⟩
  · obtain ⟨u, hu, h₁, h₀⟩ := hc
    obtain ⟨v, hv, k₁, k₀⟩ := hc'
    obtain ⟨w, hw, l₁, l₀⟩ := h.trans _ _ _ u v hu hv
    exact ⟨w, hw, by rw [l₁, k₁, h₁], by rw [l₀, k₀, h₀]⟩

end InstantonFloerCobordismModuliTiedSanity
