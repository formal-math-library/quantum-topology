import Canon.CategoryTheory.Idempotents.KaroubiMonoidal
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Pi

open CategoryTheory MonoidalCategory TensorProduct Idempotents
open scoped CategoryTheory.Idempotents.Karoubi

namespace KaroubiMonoidalSanity

attribute [local instance] Karoubi.monoidalCategory

/-- The idempotent `diag(1, 0)` of `ℚ²`: projection onto the first coordinate. -/
noncomputable def π : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.single ℚ (fun _ : Fin 2 => ℚ) 0 ∘ₗ LinearMap.proj 0

/-- The first basis vector of `ℚ²`. -/
def e₀ : Fin 2 → ℚ := Pi.single 0 1

/-- The second basis vector of `ℚ²`. -/
def e₁ : Fin 2 → ℚ := Pi.single 1 1

theorem π_apply (x : Fin 2 → ℚ) : π x = Pi.single 0 (x 0) := rfl

theorem π_e₀ : π e₀ = e₀ := by simp [π_apply, e₀]

theorem π_e₁ : π e₁ = 0 := by simp [π_apply, e₁]

theorem e₀_tmul_e₁_ne_zero : (e₀ ⊗ₜ[ℚ] e₁ : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) ≠ 0 := by
  intro h
  have := congrArg
    (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1))) h
  simp [e₀, e₁] at this

/-- `ℚ²` as an object of `ModuleCat ℚ`. -/
abbrev V : ModuleCat ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- The object `P = (ℚ², diag(1, 0))` of `Karoubi (ModuleCat ℚ)`. -/
noncomputable def P : Karoubi (ModuleCat ℚ) where
  X := V
  p := ModuleCat.ofHom π
  idem := by
    ext x
    simp [π_apply]

/-- The idempotent of `P ⊗ P` fixes `e₀ ⊗ e₀` (so it is not zero on the image of `e₀ ⊗ e₀`). -/
theorem tensor_p_apply_e₀_e₀ : ((P ⊗ P).p : V ⊗ V ⟶ V ⊗ V) (e₀ ⊗ₜ e₀) = e₀ ⊗ₜ e₀ := by
  change π e₀ ⊗ₜ[ℚ] π e₀ = e₀ ⊗ₜ[ℚ] e₀
  rw [π_e₀]

/-- The idempotent of `P ⊗ P` kills `e₀ ⊗ e₁` (it is `p ⊗ p`, not `p ⊗ 𝟙`). -/
theorem tensor_p_apply_e₀_e₁ : ((P ⊗ P).p : V ⊗ V ⟶ V ⊗ V) (e₀ ⊗ₜ e₁) = 0 := by
  change π e₀ ⊗ₜ[ℚ] π e₁ = (0 : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
  rw [π_e₁, tmul_zero]

/-- The idempotent of `P ⊗ P` kills `e₁ ⊗ e₀` (it is `p ⊗ p`, not `𝟙 ⊗ p`). -/
theorem tensor_p_apply_e₁_e₀ : ((P ⊗ P).p : V ⊗ V ⟶ V ⊗ V) (e₁ ⊗ₜ e₀) = 0 := by
  change π e₁ ⊗ₜ[ℚ] π e₀ = (0 : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
  rw [π_e₁, zero_tmul]

/-- The idempotent of `P ⊗ P` kills `e₁ ⊗ e₁`: with the three values above, it fixes exactly the
line spanned by `e₀ ⊗ e₀` among the four basis tensors, so it has rank 1. -/
theorem tensor_p_apply_e₁_e₁ : ((P ⊗ P).p : V ⊗ V ⟶ V ⊗ V) (e₁ ⊗ₜ e₁) = 0 := by
  change π e₁ ⊗ₜ[ℚ] π e₁ = (0 : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
  rw [π_e₁, zero_tmul]

/-- Degenerate case: the unit of `Karoubi M` is `(𝟙_ M, 𝟙)`. -/
theorem tensorUnit_X_p (M : Type*) [Category M] [MonoidalCategory M] :
    (𝟙_ (Karoubi M)).X = 𝟙_ M ∧ (𝟙_ (Karoubi M)).p = 𝟙 (𝟙_ M) :=
  ⟨rfl, rfl⟩

/-- Degenerate case: if `P` has zero idempotent (so `P ≅ 0`), then so has `P ⊗ Q`. -/
theorem tensor_p_eq_zero_of_p_eq_zero {M : Type*} [Category M] [MonoidalCategory M]
    [Preadditive M] [MonoidalPreadditive M] (P Q : Karoubi M) (h : P.p = 0) : (P ⊗ Q).p = 0 := by
  rw [Karoubi.tensorObj_p, h]
  exact MonoidalPreadditive.zero_tensor _

/-- Non-instance: the idempotent of `P ⊗ P` (rank 1) is not `p ⊗ 𝟙` (rank 2): they differ at
`e₀ ⊗ e₁`, which the first kills and the second fixes. -/
theorem tensor_p_ne_whiskerRight : ((P ⊗ P).p : V ⊗ V ⟶ V ⊗ V) ≠ P.p ▷ V := by
  intro h
  have h₁ : ((P ⊗ P).p : V ⊗ V ⟶ V ⊗ V) (e₀ ⊗ₜ e₁) = 0 := by
    change π e₀ ⊗ₜ[ℚ] π e₁ = (0 : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
    rw [π_e₁, tmul_zero]
  have h₂ : (P.p ▷ V : (V ⊗ V : ModuleCat ℚ) ⟶ V ⊗ V) (e₀ ⊗ₜ e₁) = e₀ ⊗ₜ e₁ := by
    change π e₀ ⊗ₜ[ℚ] e₁ = e₀ ⊗ₜ[ℚ] e₁
    rw [π_e₀]
  rw [h] at h₁
  exact e₀_tmul_e₁_ne_zero (h₂.symm.trans h₁)

/-- Scalars act on the component: `((2 : ℚ) • 𝟙 P).f e₀ = 2 • e₀`. -/
theorem two_smul_id_f_apply : (((2 : ℚ) • 𝟙 P).f : V ⟶ V) e₀ = (2 : ℚ) • e₀ := by
  change ((2 : ℚ) • (ModuleCat.ofHom π : V ⟶ V)).hom e₀ = _
  rw [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_ofHom, π_e₀]

/-- Left whiskering is `ℚ`-linear on components: `P ◁ (2 • 𝟙 P)` has component `2 • (P ◁ 𝟙 P).f`. -/
theorem whiskerLeft_two_smul_f : (P ◁ ((2 : ℚ) • 𝟙 P)).f = (2 : ℚ) • (P ◁ 𝟙 P).f := by
  rw [MonoidalLinear.whiskerLeft_smul]
  rfl

/-- The tensorator `[V] ⊗ [V] ≅ [V ⊗ V]` of `toKaroubi` is the identity: it sends `e₀ ⊗ e₁` to
itself. -/
theorem toKaroubi_μ_apply :
    ((Functor.LaxMonoidal.μ (toKaroubi (ModuleCat ℚ)) V V).f : V ⊗ V ⟶ V ⊗ V) (e₀ ⊗ₜ e₁) =
      e₀ ⊗ₜ e₁ := by
  rfl

/-- The inverse tensorator `[V ⊗ V] ⟶ [V] ⊗ [V]` of `toKaroubi` is the identity too. -/
theorem toKaroubi_δ_apply :
    ((Functor.OplaxMonoidal.δ (toKaroubi (ModuleCat ℚ)) V V).f : V ⊗ V ⟶ V ⊗ V) (e₀ ⊗ₜ e₁) =
      e₀ ⊗ₜ e₁ := by
  rfl

end KaroubiMonoidalSanity
