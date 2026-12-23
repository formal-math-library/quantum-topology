import Canon.Lemmas.ComplementaryLemmas.EquivariantForms.Cochains
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Tensor

/-!
# The action of a group on the cochains of a Lie algebra

Let a group `K` act on a Lie algebra `L` and on an `L`-module `V`, compatibly. Then `K` acts on the
forms on `L` with values in `V`; the action commutes with the differential and moves contractions
and Lie derivatives. If `K` is an affine group and the actions are algebraic, the derivative of the
action on forms is the Lie derivative.
-/

noncomputable section

open AlternatingMap ClassicalLanglands HopfAlgebra

namespace ComplementaryLemmas.EquivariantForms

variable {k : Type*} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L] {V : Type*} [AddCommGroup V]
  [Module k V] {K : Type*} [Group K] (α : Representation k K L) (ρ : Representation k K V)

/-- The action of `K` on the forms on `L` with values in `V`. -/
def forms (p : ℕ) : Representation k K (L [⋀^Fin p]→ₗ[k] V) where
  toFun x :=
    { toFun := fun θ => (ρ x).compAlternatingMap (θ.compLinearMap (α x⁻¹))
      map_add' := fun θ η => by ext v; simp
      map_smul' := fun a θ => by ext v; simp }
  map_one' := by ext θ v; simp
  map_mul' x y := by ext θ v; simp

/-- The values of a translated form. -/
theorem forms_apply (p : ℕ) (x : K) (θ : L [⋀^Fin p]→ₗ[k] V) (v : Fin p → L) :
    forms α ρ p x θ v = ρ x (θ fun i => α x⁻¹ (v i)) :=
  rfl

/-- The contraction of a translated form. -/
theorem contraction_forms (p : ℕ) (x : K) (y : L) (θ : L [⋀^Fin (p + 1)]→ₗ[k] V) :
    contraction k V p y (forms α ρ (p + 1) x θ) = forms α ρ p x (contraction k V p (α x⁻¹ y) θ) :=
  congrArg (ρ x).compAlternatingMap (curryLeft_compLinearMap (α x⁻¹) θ y)

/-- Translations move contractions by the action on the Lie algebra. -/
theorem forms_contraction (p : ℕ) (x : K) (y : L) (θ : L [⋀^Fin (p + 1)]→ₗ[k] V) :
    forms α ρ p x (contraction k V p y θ) = contraction k V p (α x y) (forms α ρ (p + 1) x θ) := by
  rw [contraction_forms, Representation.inv_self_apply]

variable {α ρ} [LieRingModule L V] [LieModule k L V]

/-- Translations move Lie derivatives by the action on the Lie algebra. -/
theorem forms_lieDerivative (hα : ∀ x y z, α x ⁅y, z⁆ = ⁅α x y, α x z⁆)
    (hρ : ∀ x (y : L) (v : V), ρ x ⁅y, v⁆ = ⁅α x y, ρ x v⁆) (p : ℕ) (x : K) (y : L)
    (θ : L [⋀^Fin p]→ₗ[k] V) :
    forms α ρ p x (lieDerivative V p y θ) = lieDerivative V p (α x y) (forms α ρ p x θ) := by
  induction p with
  | zero =>
    refine DeRhamForm.ext_zero ?_
    have e : (fun i => α x⁻¹ (![] i)) = (![] : Fin 0 → L) := Subsingleton.elim _ _
    rw [lieDerivative_zero_apply, forms_apply, forms_apply, e, lieDerivative_zero_apply, hρ]
  | succ p ih =>
    refine ext_curryLeft fun z => ?_
    change contraction k V p z _ = contraction k V p z _
    have h₁ := lieDerivative_contraction p y (α x⁻¹ z) θ
    have h₂ := lieDerivative_contraction p (α x y) z (forms α ρ (p + 1) x θ)
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at h₁ h₂
    rw [contraction_forms, ← h₁, ← h₂, contraction_forms, contraction_forms, map_sub, ih, hα,
      Representation.inv_self_apply]

/-- Translations commute with the differential. -/
theorem forms_differential (hα : ∀ x y z, α x ⁅y, z⁆ = ⁅α x y, α x z⁆)
    (hρ : ∀ x (y : L) (v : V), ρ x ⁅y, v⁆ = ⁅α x y, ρ x v⁆) (p : ℕ) (x : K)
    (θ : L [⋀^Fin p]→ₗ[k] V) :
    forms α ρ (p + 1) x (differential k L V p θ) = differential k L V p (forms α ρ p x θ) := by
  induction p with
  | zero =>
    refine ext_curryLeft fun z => ?_
    change contraction k V 0 z _ = contraction k V 0 z _
    rw [contraction_forms, contraction_differential_zero, contraction_differential_zero,
      forms_lieDerivative hα hρ, Representation.self_inv_apply]
  | succ p ih =>
    refine ext_curryLeft fun z => ?_
    change contraction k V (p + 1) z _ = contraction k V (p + 1) z _
    have h₁ := contraction_differential p (α x⁻¹ z) θ
    have h₂ := contraction_differential p z (forms α ρ (p + 1) x θ)
    rw [← eq_sub_iff_add_eq] at h₁ h₂
    rw [contraction_forms, h₁, h₂, contraction_forms, map_sub, ih, forms_lieDerivative hα hρ,
      Representation.self_inv_apply]

end ComplementaryLemmas.EquivariantForms
