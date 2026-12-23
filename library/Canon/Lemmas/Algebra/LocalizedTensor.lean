import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localization of tensor products

Let `A → A'` be the localization at `u`, and let `f : X → X'` and `g : N → N'` be semilinear maps
that are localizations at `u`.  Then so is the map `X ⊗[A] N → X' ⊗[A'] N'`.
-/

open scoped TensorProduct

namespace LocalizedTensor

section Linear

variable {A X X' : Type*} [CommRing A] {u : A} [AddCommGroup X] [Module A X] [AddCommGroup X']
  [Module A X']

/-- A map to a module on which `u` acts bijectively is a localization at `u` if every element of
the target is in the image up to a power of `u`, and the kernel is killed by powers of `u`. -/
theorem isLocalizedModule_powers_iff (A' : Type*) [CommRing A'] [Algebra A A']
    [IsLocalization.Away u A'] [Module A' X'] [IsScalarTower A A' X'] {f : X →ₗ[A] X'} :
    IsLocalizedModule (Submonoid.powers u) f ↔
      (∀ y, ∃ (k : ℕ) (x : X), f x = u ^ k • y) ∧ ∀ x, f x = 0 → ∃ k : ℕ, u ^ k • x = 0 := by
  refine ⟨fun h => ⟨fun y => ?_, fun x hx => ?_⟩,
    fun h => ⟨fun s => ?_, fun y => ?_, fun {x y} e => ?_⟩⟩
  · obtain ⟨⟨x, _, k, rfl⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers u) f y
    exact ⟨k, x, hx.symm⟩
  · obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers u) f).1 hx
    exact ⟨k, hk⟩
  · rw [← (Algebra.lsmul A (A := A') A X').commutes]
    exact (IsLocalization.map_units A' s).map _
  · obtain ⟨k, x, hx⟩ := h.1 y
    exact ⟨⟨x, _, k, rfl⟩, hx.symm⟩
  · obtain ⟨k, hk⟩ := h.2 (x - y) (by rw [map_sub, e, sub_self])
    exact ⟨⟨_, k, rfl⟩, sub_eq_zero.1 ((smul_sub _ _ _).symm.trans hk)⟩

end Linear

variable {A A' X X' N N' : Type*} [CommRing A] [CommRing A'] {φ : A →+* A'} {u : A}
  [AddCommGroup X] [Module A X] [AddCommGroup X'] [Module A' X']
  [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A' N']

variable (u) in
/-- A semilinear map that is a localization at `u`, where `u` acts bijectively on the target. -/
structure IsLocalized (f : X →ₛₗ[φ] X') : Prop where
  exists_apply_eq : ∀ y, ∃ (k : ℕ) (x : X), f x = φ u ^ k • y
  exists_smul_eq_zero : ∀ x, f x = 0 → ∃ k : ℕ, u ^ k • x = 0

/-- The tensor product of localizations is a localization. -/
theorem IsLocalized.map (hφ : let _ := φ.toAlgebra; IsLocalization.Away u A') {f : X →ₛₗ[φ] X'}
    {g : N →ₛₗ[φ] N'} (hf : IsLocalized u f) (hg : IsLocalized u g) :
    IsLocalized u (TensorProduct.map f g) := by
  let _ := φ.toAlgebra
  have := hφ
  let _ : Module A X' := Module.compHom X' φ
  let _ : Module A N' := Module.compHom N' φ
  have : IsScalarTower A A' X' := ⟨fun a b x => mul_smul (φ a) b x⟩
  have : IsScalarTower A A' N' := ⟨fun a b x => mul_smul (φ a) b x⟩
  let f₀ : X →ₗ[A] X' := { f with map_smul' := fun a x => f.map_smulₛₗ a x }
  let g₀ : N →ₗ[A] N' := { g with map_smul' := fun a x => g.map_smulₛₗ a x }
  have hu : ∀ (k : ℕ) (y : X'), φ u ^ k • y = u ^ k • y := fun k y => by
    rw [← map_pow]
    rfl
  have hu' : ∀ (k : ℕ) (y : N'), φ u ^ k • y = u ^ k • y := fun k y => by
    rw [← map_pow]
    rfl
  have h₁ : IsLocalizedModule (Submonoid.powers u) f₀ := (isLocalizedModule_powers_iff A').2
    ⟨fun y => let ⟨k, x, hx⟩ := hf.1 y; ⟨k, x, hx.trans (hu k y)⟩, hf.2⟩
  have h₂ : IsLocalizedModule (Submonoid.powers u) g₀ := (isLocalizedModule_powers_iff A').2
    ⟨fun y => let ⟨k, x, hx⟩ := hg.1 y; ⟨k, x, hx.trans (hu' k y)⟩, hg.2⟩
  have h := (isLocalizedModule_powers_iff (u := u) A'
    (f := TensorProduct.map f₀ g₀)).1 inferInstance
  let e := IsLocalization.moduleTensorEquiv (Submonoid.powers u) A' X' N'
  have he : ∀ z, e (TensorProduct.map f g z) = TensorProduct.map f₀ g₀ z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x n => rfl
    | add z z' hz hz' => rw [map_add, map_add, map_add, hz, hz']
  refine ⟨fun y => ?_, fun z hz => h.2 z (by rw [← he, hz, map_zero])⟩
  obtain ⟨k, z, hz⟩ := h.1 (e y)
  refine ⟨k, z, e.injective ?_⟩
  rw [he, hz, map_smul, ← map_pow]
  rfl

end LocalizedTensor
