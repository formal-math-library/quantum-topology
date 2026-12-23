/-
Antisymmetric contractions along the steps of chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepBasis

/-!
# Antisymmetric contractions along the steps of chains

A step of a chain has rank one, so antisymmetric expressions in two vectors of it, or in two forms
on it, vanish there.  Two steps of one chain and two of another between the same members have bases
whose matrix of pairings has unit determinant: both give the determinant of the same quotient of
rank two, as used in the pitchfork moves.

## Main results

* `CautisKamnitzer.Chain.IsStepBasis.contract_mem`
* `CautisKamnitzer.Chain.IsStepBasis.dotProduct_mul_comm`
* `CautisKamnitzer.Chain.isUnit_dotProduct_det`
-/

noncomputable section

namespace CautisKamnitzer.Chain

open Matrix

variable {A : Type} [CommRing A] {N n k : ℕ} {L K : Chain A N n}
  {c₀ e₀ c c' x y : Fin 2 × Fin N → A}

/-- The value on a step of a form vanishing below it is a multiple of that on the basis. -/
theorem IsStepBasis.dotProduct_eq_mul (h : IsStepBasis L k c₀ e₀) (hx : x ∈ L.member (k + 1))
    (hc : c ∈ annihilatorVectors (L.member k)) : c ⬝ᵥ x = (c₀ ⬝ᵥ x) * (c ⬝ᵥ e₀) := by
  have h0 : c ⬝ᵥ (x - (c₀ ⬝ᵥ x) • e₀) = 0 := hc _ (h.2.2.2 x hx)
  rwa [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero] at h0

/-- **Two forms on a step commute.** -/
theorem IsStepBasis.dotProduct_mul_comm (h : IsStepBasis L k c₀ e₀) (hx : x ∈ L.member (k + 1))
    (hy : y ∈ L.member (k + 1)) (hc : c ∈ annihilatorVectors (L.member k))
    (hc' : c' ∈ annihilatorVectors (L.member k)) :
    (c ⬝ᵥ x) * (c' ⬝ᵥ y) = (c' ⬝ᵥ x) * (c ⬝ᵥ y) := by
  rw [h.dotProduct_eq_mul hx hc, h.dotProduct_eq_mul hy hc', h.dotProduct_eq_mul hx hc',
    h.dotProduct_eq_mul hy hc]
  ring

/-- **The antisymmetric contraction of two vectors of a step lies below it.** -/
theorem IsStepBasis.contract_mem (h : IsStepBasis L k c₀ e₀) (hx : x ∈ L.member (k + 1))
    (hy : y ∈ L.member (k + 1)) (hc : c ∈ annihilatorVectors (L.member k)) :
    (c ⬝ᵥ x) • y - (c ⬝ᵥ y) • x ∈ L.member k := by
  rw [show (c ⬝ᵥ x) • y - (c ⬝ᵥ y) • x =
      (c ⬝ᵥ e₀) • ((c₀ ⬝ᵥ x) • (y - (c₀ ⬝ᵥ y) • e₀) - (c₀ ⬝ᵥ y) • (x - (c₀ ⬝ᵥ x) • e₀)) by
    rw [h.dotProduct_eq_mul hx hc, h.dotProduct_eq_mul hy hc]
    module]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (h.2.2.2 y hy))
    (Submodule.smul_mem _ _ (h.2.2.2 x hx)))

/-- Bases of a step are those of any step between the same members. -/
theorem IsStepBasis.of_member_eq {m l : ℕ} {M : Chain A N m} (h : IsStepBasis L k c₀ e₀)
    (h₀ : M.member l = L.member k) (h₁ : M.member (l + 1) = L.member (k + 1)) :
    IsStepBasis M l c₀ e₀ :=
  ⟨h₁ ▸ h.1, h.2.1, fun x hx => h.2.2.1 x (h₀ ▸ hx), fun x hx => h₀ ▸ h.2.2.2 x (h₁ ▸ hx)⟩

variable {c₁ e₁ d₀ f₀ d₁ f₁ : Fin 2 × Fin N → A}

/-- **The bases of two pairs of steps between the same members** pair to a matrix of unit
determinant. -/
theorem isUnit_dotProduct_det (hb₀ : IsStepBasis L k c₀ e₀) (hb₁ : IsStepBasis L (k + 1) c₁ e₁)
    (hf₀ : IsStepBasis K k d₀ f₀) (hf₁ : IsStepBasis K (k + 1) d₁ f₁)
    (h₀ : L.member k = K.member k) (h₂ : L.member (k + 2) = K.member (k + 2)) :
    IsUnit ((c₀ ⬝ᵥ f₀) * (c₁ ⬝ᵥ f₁) - (c₀ ⬝ᵥ f₁) * (c₁ ⬝ᵥ f₀)) := by
  have key (c : Fin 2 × Fin N → A) (hc : c ∈ annihilatorVectors (L.member k))
      (x : Fin 2 × Fin N → A) (hx : x ∈ L.member (k + 2)) :
      c ⬝ᵥ x = (d₀ ⬝ᵥ (x - (d₁ ⬝ᵥ x) • f₁)) * (c ⬝ᵥ f₀) + (d₁ ⬝ᵥ x) * (c ⬝ᵥ f₁) := by
    rw [← hf₀.dotProduct_eq_mul (hf₁.2.2.2 x (h₂ ▸ hx)) (h₀ ▸ hc), dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_add_cancel]
  have hc₀ : c₀ ∈ annihilatorVectors (L.member k) := fun x hx => hb₀.2.2.1 x hx
  have hc₁ : c₁ ∈ annihilatorVectors (L.member k) :=
    fun x hx => hb₁.2.2.1 x (L.member_mono k.le_succ hx)
  have he₀ : e₀ ∈ L.member (k + 2) := L.member_mono (k + 1).le_succ hb₀.1
  have e₀₀ := key c₀ hc₀ e₀ he₀
  have e₀₁ := key c₁ hc₁ e₀ he₀
  have e₁₀ := key c₀ hc₀ e₁ hb₁.1
  have e₁₁ := key c₁ hc₁ e₁ hb₁.1
  rw [hb₀.2.1] at e₀₀
  rw [hb₁.2.2.1 e₀ hb₀.1] at e₀₁
  rw [hb₁.2.1] at e₁₁
  refine IsUnit.of_mul_eq_one
    ((d₀ ⬝ᵥ (e₀ - (d₁ ⬝ᵥ e₀) • f₁)) * (d₁ ⬝ᵥ e₁) -
      (d₁ ⬝ᵥ e₀) * (d₀ ⬝ᵥ (e₁ - (d₁ ⬝ᵥ e₁) • f₁))) ?_
  linear_combination (-((d₀ ⬝ᵥ (e₁ - (d₁ ⬝ᵥ e₁) • f₁)) * (c₁ ⬝ᵥ f₀) +
      (d₁ ⬝ᵥ e₁) * (c₁ ⬝ᵥ f₁))) * e₀₀ - e₁₁ +
    ((d₀ ⬝ᵥ (e₁ - (d₁ ⬝ᵥ e₁) • f₁)) * (c₀ ⬝ᵥ f₀) + (d₁ ⬝ᵥ e₁) * (c₀ ⬝ᵥ f₁)) * e₀₁

end CautisKamnitzer.Chain

end
