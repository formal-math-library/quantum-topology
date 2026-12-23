import Canon.AlgebraicTopology.TQFT.Spin.ModularCategory


open Set Bundle ClosedOrientedManifold QuantumSl2
open scoped Manifold ContDiff TensorProduct LaurentPolynomial

noncomputable section

universe u v

variable {n : ℕ}

structure SpinBordismCategory (n : ℕ) where
  id : ∀ Y : SpinClosedManifold.{u} n, SpinCobordismClass Y Y
  comp : ∀ {Y₀ Y₁ Y₂ : SpinClosedManifold.{u} n},
    SpinCobordismClass Y₀ Y₁ → SpinCobordismClass Y₁ Y₂ → SpinCobordismClass Y₀ Y₂
  exists_isGluing : ∀ {Y₀ Y₁ Y₂ : SpinClosedManifold.{u} n} (W₁ : SpinCobordism Y₀ Y₁)
    (W₂ : SpinCobordism Y₁ Y₂),
    ∃ W, W₁.IsGluing W₂ W ∧ comp (Quot.mk _ W₁) (Quot.mk _ W₂) = Quot.mk _ W
  id_comp : ∀ {Y₀ Y₁ : SpinClosedManifold.{u} n} (f : SpinCobordismClass Y₀ Y₁),
    comp (id Y₀) f = f
  comp_id : ∀ {Y₀ Y₁ : SpinClosedManifold.{u} n} (f : SpinCobordismClass Y₀ Y₁),
    comp f (id Y₁) = f
  assoc : ∀ {Y₀ Y₁ Y₂ Y₃ : SpinClosedManifold.{u} n} (f : SpinCobordismClass Y₀ Y₁)
    (g : SpinCobordismClass Y₁ Y₂) (h : SpinCobordismClass Y₂ Y₃),
    comp (comp f g) h = comp f (comp g h)

structure SpinTQFT (C : SpinBordismCategory.{u} 2) where
  V : SpinClosedManifold.{u} 2 → Type v
  [addCommGroup : ∀ Y, AddCommGroup (V Y)]
  [module : ∀ Y, Module ℂ (V Y)]
  parity : ∀ Y, V Y →ₗ[ℂ] V Y
  Z : ∀ {Y₀ Y₁}, SpinCobordismClass Y₀ Y₁ → V Y₀ →ₗ[ℂ] V Y₁
  tensor : ∀ {Y₁ Y₂ Y : SpinClosedManifold.{u} 2} (i₁ i₂ F₁ F₂),
    SpinClosedManifold.IsDisjointUnion (Y₁ := Y₁) (Y₂ := Y₂) (Y := Y) i₁ i₂ F₁ F₂ →
      V Y₁ ⊗[ℂ] V Y₂ ≃ₗ[ℂ] V Y
  unit : ∀ Y : SpinClosedManifold.{u} 2, IsEmpty Y.toClosedOrientedManifold →
    V Y ≃ₗ[ℂ] ℂ
  finite : ∀ Y, Module.Finite ℂ (V Y)
  parity_parity : ∀ Y x, parity Y (parity Y x) = x
  Z_parity : ∀ {Y₀ Y₁} (W : SpinCobordismClass Y₀ Y₁) x,
    Z W (parity Y₀ x) = parity Y₁ (Z W x)
  Z_id : ∀ Y, Z (C.id Y) = LinearMap.id
  Z_comp : ∀ {Y₀ Y₁ Y₂} (W₁ : SpinCobordismClass Y₀ Y₁)
    (W₂ : SpinCobordismClass Y₁ Y₂),
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ Z (C.comp W₁ W₂) = κ • (Z W₂ ∘ₗ Z W₁)
  tensor_parity : ∀ {Y₁ Y₂ Y} i₁ i₂ F₁ F₂ h x y,
    tensor (Y := Y) i₁ i₂ F₁ F₂ h (parity Y₁ x ⊗ₜ parity Y₂ y) =
      parity Y (tensor i₁ i₂ F₁ F₂ h (x ⊗ₜ y))
  tensor_comm_even : ∀ {Y₁ Y₂ Y} i₁ i₂ F₁ F₂ h h' x y,
    (parity Y₁ x = x ∨ parity Y₂ y = y) →
    tensor (Y := Y) i₂ i₁ F₂ F₁ h' (y ⊗ₜ x) = tensor i₁ i₂ F₁ F₂ h (x ⊗ₜ y)
  tensor_comm_odd : ∀ {Y₁ Y₂ Y} i₁ i₂ F₁ F₂ h h' x y, parity Y₁ x = -x →
    parity Y₂ y = -y →
    tensor (Y := Y) i₂ i₁ F₂ F₁ h' (y ⊗ₜ x) = -tensor i₁ i₂ F₁ F₂ h (x ⊗ₜ y)
  unit_parity : ∀ Y h x, unit Y h (parity Y x) = unit Y h x
  Z_tensor : ∀ {Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ : SpinClosedManifold.{u} 2}
    (V : SpinCobordism Z₀ Z₁) (W : SpinCobordism Y₀ Y₁) (W' : SpinCobordism Y₀' Y₁')
    a a' b b' G₀ G₀' G₁ G₁' (h₀ : SpinClosedManifold.IsDisjointUnion a a' G₀ G₀')
    (h₁ : SpinClosedManifold.IsDisjointUnion b b' G₁ G₁'),
    V.IsDisjointUnion W W' a a' b b' G₀ G₀' G₁ G₁' →
      (tensor b b' G₁ G₁' h₁).toLinearMap ∘ₗ
          TensorProduct.map (Z (Quot.mk _ W)) (Z (Quot.mk _ W')) =
        Z (Quot.mk _ V) ∘ₗ (tensor a a' G₀ G₀' h₀).toLinearMap
  tensor_assoc : ∀ {Y₁ Y₂ Y₃ Y₁₂ Y₂₃ Y : SpinClosedManifold.{u} 2}
    i₁ i₂ j₁₂ j₃ k₁ k₂₃ i₂' i₃' F₁ F₂ G₁₂ G₃ H₁ H₂₃ F₂' F₃'
    (h₁₂ : SpinClosedManifold.IsDisjointUnion
      (Y₁ := Y₁) (Y₂ := Y₂) (Y := Y₁₂) i₁ i₂ F₁ F₂)
    (h : SpinClosedManifold.IsDisjointUnion (Y₂ := Y₃) (Y := Y) j₁₂ j₃ G₁₂ G₃)
    (h₂₃ : SpinClosedManifold.IsDisjointUnion
      (Y₁ := Y₂) (Y₂ := Y₃) (Y := Y₂₃) i₂' i₃' F₂' F₃')
    (h' : SpinClosedManifold.IsDisjointUnion (Y₁ := Y₁) (Y := Y) k₁ k₂₃ H₁ H₂₃),
    j₁₂ ∘ i₁ = k₁ → j₁₂ ∘ i₂ = k₂₃ ∘ i₂' → j₃ = k₂₃ ∘ i₃' →
    G₁₂ ∘ F₁ = H₁ → G₁₂ ∘ F₂ = H₂₃ ∘ F₂' → G₃ = H₂₃ ∘ F₃' → ∀ x y z,
      tensor j₁₂ j₃ G₁₂ G₃ h (tensor i₁ i₂ F₁ F₂ h₁₂ (x ⊗ₜ y) ⊗ₜ z) =
        tensor k₁ k₂₃ H₁ H₂₃ h' (x ⊗ₜ tensor i₂' i₃' F₂' F₃' h₂₃ (y ⊗ₜ z))
  tensor_unit : ∀ {E Y : SpinClosedManifold.{u} 2} (hE : IsEmpty E.toClosedOrientedManifold) i F
    (h : SpinClosedManifold.IsDisjointUnion (Y₁ := E) (Y₂ := Y) (Y := Y) i id F id) e y,
    tensor i id F id h (e ⊗ₜ y) = unit E hE e • y

attribute [instance] SpinTQFT.addCommGroup SpinTQFT.module
