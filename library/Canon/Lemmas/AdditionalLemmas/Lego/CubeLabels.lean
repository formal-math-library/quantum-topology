/-
Labels of a set on which a group with one relator acts.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Labels
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Labels and one relator

Two elements which generate a group lead from each point of a set to others.  If the group has one
relator of length six and the labels of these steps cancel along it, then the labels are the
differences of a function.

## Main results

* `AdditionalLemmas.Lego.exists_function_of_cube`: the function.
-/

namespace AdditionalLemmas.Lego

variable {Γ A V G : Type*} [Group Γ] [Group A] [Group G] {Λ : Γ →* A} {v : Γ → V} {x s : Γ}
  {θ : V → V → G}

/-- Let a group act transitively on a set, through its image in another group, and let two elements
generate the image with one relator of length six.  Labels of the steps of these two elements which
cancel along the relator are the differences of a function on the set. -/
theorem exists_function_of_cube (hv : ∀ h k, v h = v k ↔ Λ h = Λ k) (hv' : Function.Surjective v)
    (hgen : ∀ h, ∃ w : FreeGroup (Fin 2), FreeGroup.lift ![Λ x, Λ s] w = Λ h)
    (hker : ∀ w : FreeGroup (Fin 2), FreeGroup.lift ![Λ x, Λ s] w = 1 →
      w ∈ Subgroup.normalClosure {.of 0 * .of 1 * .of 0 * .of 1 * .of 0 * (.of 1)⁻¹})
    (hrel : Λ (x * s * x * s * x * s⁻¹) = 1) (hθ : ∀ a b, θ a b * θ b a = 1)
    (hcube : ∀ q₀ q₁ q₂ q₃ q₄ q₅ q₆, Λ q₁ = Λ (q₀ * x) → Λ q₂ = Λ (q₁ * s) → Λ q₃ = Λ (q₂ * x) →
      Λ q₄ = Λ (q₃ * s) → Λ q₅ = Λ (q₄ * x) → Λ q₅ = Λ (q₆ * s) → Λ q₆ = Λ q₀ →
      θ (v q₀) (v q₁) * θ (v q₁) (v q₂) * θ (v q₂) (v q₃) * θ (v q₃) (v q₄) * θ (v q₄) (v q₅) *
        θ (v q₅) (v q₆) = 1) :
    ∃ F : V → G, (∀ p q, Λ q = Λ (p * x) → θ (v p) (v q) = (F (v p))⁻¹ * F (v q)) ∧
      ∀ p q, Λ q = Λ (p * s) → θ (v p) (v q) = (F (v p))⁻¹ * F (v q) := by
  let t : Fin 2 → Λ.range := ![Λ.rangeRestrict x, Λ.rangeRestrict s]
  have hr {h k} : Λ.rangeRestrict h = Λ.rangeRestrict k ↔ Λ h = Λ k := Subtype.ext_iff
  have hsub : Λ.range.subtype.comp (FreeGroup.lift t) = FreeGroup.lift ![Λ x, Λ s] :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [t]
  have hrel' : t 0 * t 1 * t 0 * t 1 * t 0 * (t 1)⁻¹ = 1 := Subtype.ext (by
    simpa [t] using hrel)
  choose d hd using fun β : Λ.range => β.2
  have hd' (h) : v (d (Λ.rangeRestrict h)) = v h := (hv _ _).2 (hd _)
  have h0 {β γ : Λ.range} (e : γ = β * t 0) : Λ (d γ) = Λ (d β * x) := by
    rw [hd, e, map_mul, hd]
    rfl
  have h1 {β γ : Λ.range} (e : γ = β * t 1) : Λ (d γ) = Λ (d β * s) := by
    rw [hd, e, map_mul, hd]
    rfl
  obtain ⟨f, hf⟩ := exists_potential (s := t)
    (R := {.of 0 * .of 1 * .of 0 * .of 1 * .of 0 * (.of 1)⁻¹})
    (l := fun i p => θ (v (d p)) (v (d (p * t i))))
    (fun ⟨β, h, hβ⟩ => by
      obtain ⟨w, hw⟩ := hgen h
      exact ⟨w, Subtype.ext ((DFunLike.congr_fun hsub w).trans (hw.trans hβ))⟩)
    (fun w hw => hker w (by rw [← hsub, MonoidHom.comp_apply, hw, map_one]))
    (by
      rintro _ rfl
      simpa using hrel')
    (by
      rintro _ rfl p
      simp only [label_mul, label_inv, label_of, map_mul, FreeGroup.lift_apply_of,
        inv_mul_cancel_right, ← mul_assoc]
      rw [← eq_inv_of_mul_eq_one_left (hθ _ _)]
      refine hcube _ _ _ _ _ _ _ (h0 rfl) (h1 rfl) (h0 rfl) (h1 rfl) (h0 rfl)
        (h1 (inv_mul_cancel_right _ _).symm) ?_
      have e := congrArg (p * ·) hrel'
      simp only [← mul_assoc, mul_one] at e
      rw [hd, hd, e])
  choose c hc using hv'
  have hcr (h) : Λ.rangeRestrict (c (v h)) = Λ.rangeRestrict h := hr.2 ((hv _ _).1 (hc _))
  have key (i : Fin 2) (p q) (e : Λ.rangeRestrict q = Λ.rangeRestrict p * t i) :
      θ (v p) (v q) = (f (Λ.rangeRestrict (c (v p))))⁻¹ * f (Λ.rangeRestrict (c (v q))) := by
    have := hf i (Λ.rangeRestrict p)
    rw [← e, hd', hd'] at this
    rw [hcr, hcr, this, inv_mul_cancel_left]
  exact ⟨fun a => f (Λ.rangeRestrict (c a)),
    fun p q e => key 0 p q ((hr.2 e).trans (map_mul _ _ _)),
    fun p q e => key 1 p q ((hr.2 e).trans (map_mul _ _ _))⟩

end AdditionalLemmas.Lego
