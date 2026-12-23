import Canon.AlgebraicTopology.TQFT.Spin.ModularCategory.SpinTQFT
import Canon.Skein.Algebra.Twisting
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open Set Bundle ClosedOrientedManifold QuantumSl2
open scoped Manifold ContDiff TensorProduct LaurentPolynomial

noncomputable section

universe u v

namespace SpinTQFT

variable {C : SpinBordismCategory.{u} 2} (Zs : SpinTQFT.{u, v} C)

/-- Degenerate case: the state space of the empty spin surface is a line. -/
theorem finrank_of_isEmpty (Y : SpinClosedManifold.{u} 2)
    (h : IsEmpty Y.toClosedOrientedManifold) : Module.finrank ℂ (Zs.V Y) = 1 := by
  rw [(Zs.unit Y h).finrank_eq, Module.finrank_self]

/-- Degenerate case: the state space of the empty spin surface is purely even (the parity is
the identity, as `Vˢ(∅) ≅ ℂ` is even and injective). -/
theorem parity_eq_self_of_isEmpty (Y : SpinClosedManifold.{u} 2)
    (h : IsEmpty Y.toClosedOrientedManifold) (x : Zs.V Y) : Zs.parity Y x = x :=
  (Zs.unit Y h).injective (Zs.unit_parity Y h x)

/-- Characterisation: an amplitude to the empty spin surface kills the odd states (`Zˢ(W)` is
even and `Vˢ(∅)` is purely even). -/
theorem Z_eq_zero_of_odd_of_isEmpty {Y₀ E : SpinClosedManifold.{u} 2}
    (W : SpinCobordismClass Y₀ E) (hE : IsEmpty E.toClosedOrientedManifold) (x : Zs.V Y₀)
    (hx : Zs.parity Y₀ x = -x) : Zs.Z W x = 0 := by
  have h1 : Zs.Z W (Zs.parity Y₀ x) = Zs.Z W x := by
    rw [Zs.Z_parity, Zs.parity_eq_self_of_isEmpty E hE]
  rw [hx, map_neg] at h1
  have h2 : (2 : ℂ) • Zs.Z W x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Characterisation: the dimension is multiplicative under spin disjoint union,
`dim Vˢ(Y₁ ⊔ Y₂) = dim Vˢ(Y₁) · dim Vˢ(Y₂)`. -/
theorem finrank_eq_mul_of_isDisjointUnion {Y₁ Y₂ Y : SpinClosedManifold.{u} 2}
    (i₁ : Y₁.toClosedOrientedManifold → Y.toClosedOrientedManifold)
    (i₂ : Y₂.toClosedOrientedManifold → Y.toClosedOrientedManifold)
    (F₁ : Y₁.spin.P → Y.spin.P) (F₂ : Y₂.spin.P → Y.spin.P)
    (h : SpinClosedManifold.IsDisjointUnion i₁ i₂ F₁ F₂) :
    Module.finrank ℂ (Zs.V Y) =
      Module.finrank ℂ (Zs.V Y₁) * Module.finrank ℂ (Zs.V Y₂) := by
  have := Zs.finite Y₁
  have := Zs.finite Y₂
  rw [← (Zs.tensor i₁ i₂ F₁ F₂ h).finrank_eq, Module.finrank_tensorProduct]

/-- Characterisation (from `Z_tensor`): `Zˢ(W ⊔ W')` vanishes iff `Zˢ(W) ⊗ Zˢ(W')` does. -/
theorem Z_eq_zero_iff_of_isDisjointUnion
    {Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ : SpinClosedManifold.{u} 2}
    (V : SpinCobordism Z₀ Z₁) (W : SpinCobordism Y₀ Y₁) (W' : SpinCobordism Y₀' Y₁')
    (a : Y₀.toClosedOrientedManifold → Z₀.toClosedOrientedManifold)
    (a' : Y₀'.toClosedOrientedManifold → Z₀.toClosedOrientedManifold)
    (b : Y₁.toClosedOrientedManifold → Z₁.toClosedOrientedManifold)
    (b' : Y₁'.toClosedOrientedManifold → Z₁.toClosedOrientedManifold)
    (G₀ : Y₀.spin.P → Z₀.spin.P) (G₀' : Y₀'.spin.P → Z₀.spin.P)
    (G₁ : Y₁.spin.P → Z₁.spin.P) (G₁' : Y₁'.spin.P → Z₁.spin.P)
    (h₀ : SpinClosedManifold.IsDisjointUnion a a' G₀ G₀')
    (h₁ : SpinClosedManifold.IsDisjointUnion b b' G₁ G₁')
    (hV : V.IsDisjointUnion W W' a a' b b' G₀ G₀' G₁ G₁') :
    Zs.Z (Quot.mk _ V) = 0 ↔
      TensorProduct.map (Zs.Z (Quot.mk _ W)) (Zs.Z (Quot.mk _ W')) = 0 := by
  have hκ := Zs.Z_tensor V W W' a a' b b' G₀ G₀' G₁ G₁' h₀ h₁ hV
  constructor
  · intro h0
    refine LinearMap.ext fun z => ?_
    have hz := LinearMap.congr_fun hκ z
    rw [h0, LinearMap.zero_comp, LinearMap.comp_apply, LinearMap.zero_apply,
      LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at hz
    exact hz
  · intro h0
    refine LinearMap.ext fun y => ?_
    have hy := LinearMap.congr_fun hκ ((Zs.tensor a a' G₀ G₀' h₀).symm y)
    rw [h0, LinearMap.comp_zero, LinearMap.zero_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hy
    rw [LinearMap.zero_apply]
    exact hy.symm

/-- Characterisation: every state is the sum of an even and an odd state. -/
theorem exists_eq_add_of_parity (Y : SpinClosedManifold.{u} 2) (x : Zs.V Y) :
    ∃ x₀ x₁, x = x₀ + x₁ ∧ Zs.parity Y x₀ = x₀ ∧ Zs.parity Y x₁ = -x₁ := by
  refine ⟨(1 / 2 : ℂ) • (x + Zs.parity Y x), (1 / 2 : ℂ) • (x - Zs.parity Y x), by module,
    ?_, ?_⟩
  · rw [map_smul, map_add, Zs.parity_parity, add_comm]
  · rw [map_smul, map_sub, Zs.parity_parity]
    module

/-- Characterisation (Koszul sign rule for all states): the two presentations of `Y₁ ⊔ Y₂`, with
the same lifts, differ by `y ⊗ x ↦ x ⊗ y - 2 x₁ ⊗ y₁`, `x₁ = (x - (-1)^F x)/2` the odd part. -/
theorem tensor_swap_eq {Y₁ Y₂ Y : SpinClosedManifold.{u} 2}
    (i₁ : Y₁.toClosedOrientedManifold → Y.toClosedOrientedManifold)
    (i₂ : Y₂.toClosedOrientedManifold → Y.toClosedOrientedManifold)
    (F₁ : Y₁.spin.P → Y.spin.P) (F₂ : Y₂.spin.P → Y.spin.P)
    (h : SpinClosedManifold.IsDisjointUnion i₁ i₂ F₁ F₂)
    (h' : SpinClosedManifold.IsDisjointUnion i₂ i₁ F₂ F₁) (x : Zs.V Y₁) (y : Zs.V Y₂) :
    Zs.tensor i₂ i₁ F₂ F₁ h' (y ⊗ₜ x) = Zs.tensor i₁ i₂ F₁ F₂ h (x ⊗ₜ y) -
      (1 / 2 : ℂ) •
        Zs.tensor i₁ i₂ F₁ F₂ h ((x - Zs.parity Y₁ x) ⊗ₜ (y - Zs.parity Y₂ y)) := by
  obtain ⟨x₀, x₁, rfl, hx₀, hx₁⟩ := Zs.exists_eq_add_of_parity Y₁ x
  obtain ⟨y₀, y₁, rfl, hy₀, hy₁⟩ := Zs.exists_eq_add_of_parity Y₂ y
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add,
    map_add, map_add, Zs.tensor_comm_even i₁ i₂ F₁ F₂ h h' x₀ y₀ (Or.inl hx₀),
    Zs.tensor_comm_even i₁ i₂ F₁ F₂ h h' x₁ y₀ (Or.inr hy₀),
    Zs.tensor_comm_even i₁ i₂ F₁ F₂ h h' x₀ y₁ (Or.inl hx₀),
    Zs.tensor_comm_odd i₁ i₂ F₁ F₂ h h' x₁ y₁ hx₁ hy₁, map_add, map_add,
    hx₀, hx₁, hy₀, hy₁]
  have ex : x₀ + x₁ - (x₀ + -x₁) = (2 : ℂ) • x₁ := by module
  have ey : y₀ + y₁ - (y₀ + -y₁) = (2 : ℂ) • y₁ := by module
  rw [ex, ey, TensorProduct.smul_tmul_smul, map_smul, TensorProduct.add_tmul,
    TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, map_add]
  module

/-- Characterisation (unit law): `Vˢ(∅ ⊔ Y) ≅ Vˢ(Y)`, along `id` with the lift `id`, is
`Vˢ(∅) ⊗ Vˢ(Y) ≅ ℂ ⊗ Vˢ(Y) ≅ Vˢ(Y)`, `unit ⊗ id` followed by the scalar action. -/
theorem tensor_eq_lid {E Y : SpinClosedManifold.{u} 2} (hE : IsEmpty E.toClosedOrientedManifold)
    (i : E.toClosedOrientedManifold → Y.toClosedOrientedManifold) (F : E.spin.P → Y.spin.P)
    (h : SpinClosedManifold.IsDisjointUnion (Y₁ := E) (Y₂ := Y) (Y := Y) i id F id) :
    Zs.tensor i id F id h = (TensorProduct.congr (Zs.unit E hE) (LinearEquiv.refl ℂ (Zs.V Y))).trans
      (TensorProduct.lid ℂ (Zs.V Y)) := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun e y => ?_)
  simp [Zs.tensor_unit hE]

/-- Characterisation (strict monoidality): for a spin disjoint union `V = W ⊔ W'`,
`Zˢ(V) = tensor ∘ (Zˢ(W) ⊗ Zˢ(W')) ∘ tensor⁻¹`, with no scalar. -/
theorem Z_eq_comp_symm_of_isDisjointUnion
    {Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ : SpinClosedManifold.{u} 2}
    (V : SpinCobordism Z₀ Z₁) (W : SpinCobordism Y₀ Y₁) (W' : SpinCobordism Y₀' Y₁')
    (a : Y₀.toClosedOrientedManifold → Z₀.toClosedOrientedManifold)
    (a' : Y₀'.toClosedOrientedManifold → Z₀.toClosedOrientedManifold)
    (b : Y₁.toClosedOrientedManifold → Z₁.toClosedOrientedManifold)
    (b' : Y₁'.toClosedOrientedManifold → Z₁.toClosedOrientedManifold)
    (G₀ : Y₀.spin.P → Z₀.spin.P) (G₀' : Y₀'.spin.P → Z₀.spin.P)
    (G₁ : Y₁.spin.P → Z₁.spin.P) (G₁' : Y₁'.spin.P → Z₁.spin.P)
    (h₀ : SpinClosedManifold.IsDisjointUnion a a' G₀ G₀')
    (h₁ : SpinClosedManifold.IsDisjointUnion b b' G₁ G₁')
    (hV : V.IsDisjointUnion W W' a a' b b' G₀ G₀' G₁ G₁') :
    Zs.Z (Quot.mk _ V) = (Zs.tensor b b' G₁ G₁' h₁).toLinearMap ∘ₗ
      TensorProduct.map (Zs.Z (Quot.mk _ W)) (Zs.Z (Quot.mk _ W')) ∘ₗ
        (Zs.tensor a a' G₀ G₀' h₀).symm.toLinearMap := by
  refine LinearMap.ext fun y => ?_
  have hy := LinearMap.congr_fun (Zs.Z_tensor V W W' a a' b b' G₀ G₀' G₁ G₁' h₀ h₁ hV)
    ((Zs.tensor a a' G₀ G₀' h₀).symm y)
  calc Zs.Z (Quot.mk _ V) y
      = Zs.Z (Quot.mk _ V) (Zs.tensor a a' G₀ G₀' h₀ ((Zs.tensor a a' G₀ G₀' h₀).symm y)) := by
        rw [LinearEquiv.apply_symm_apply]
    _ = _ := hy.symm

/-- Characterisation (composition up to a phase): on empty spin surfaces the amplitudes are
numbers `zˢ(W) = Zˢ(W)(1)`, and `|zˢ(W₁W₂)| = |zˢ(W₁)| · |zˢ(W₂)|`. -/
theorem norm_unit_Z_comp_of_isEmpty {E₀ E₁ E₂ : SpinClosedManifold.{u} 2}
    (h₀ : IsEmpty E₀.toClosedOrientedManifold) (h₁ : IsEmpty E₁.toClosedOrientedManifold)
    (h₂ : IsEmpty E₂.toClosedOrientedManifold)
    (W₁ : SpinCobordismClass E₀ E₁) (W₂ : SpinCobordismClass E₁ E₂) :
    ‖Zs.unit E₂ h₂ (Zs.Z (C.comp W₁ W₂) ((Zs.unit E₀ h₀).symm 1))‖ =
      ‖Zs.unit E₁ h₁ (Zs.Z W₁ ((Zs.unit E₀ h₀).symm 1))‖ *
        ‖Zs.unit E₂ h₂ (Zs.Z W₂ ((Zs.unit E₁ h₁).symm 1))‖ := by
  obtain ⟨κ, hκ, h⟩ := Zs.Z_comp W₁ W₂
  have key : Zs.Z W₁ ((Zs.unit E₀ h₀).symm 1) =
      Zs.unit E₁ h₁ (Zs.Z W₁ ((Zs.unit E₀ h₀).symm 1)) • (Zs.unit E₁ h₁).symm 1 := by
    apply (Zs.unit E₁ h₁).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [h, LinearMap.smul_apply, LinearMap.comp_apply, key]
  rw [map_smul, map_smul, map_smul, norm_smul, norm_smul, hκ, one_mul]

end SpinTQFT

