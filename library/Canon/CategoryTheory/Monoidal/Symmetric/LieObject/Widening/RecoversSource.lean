import Canon.CategoryTheory.Monoidal.Symmetric.LieObject.Sanity

noncomputable section
universe v u
open CategoryTheory MonoidalCategory Limits
namespace LieObjectSanity

section TensorPowSwap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Off the source's range of generators, `i + 1 ≥ n`, `tensorPowSwap V n i` is the identity
(a value the source does not define: it has no `σ_{i+1}` there).
See more: EGNO, Tensor categories, Definition 9.9.5 (Remark 8.2.5, printed p. 198).
Catalogue: qt-def-exterior-power. -/
theorem tensorPowSwap_of_le (V : C) : ∀ n i : ℕ, n ≤ i + 1 → tensorPowSwap V n i = 𝟙 _
  | 0, _, _ => rfl
  | 1, 0, _ => rfl
  | 1, i + 1, _ => by
      change V ◁ tensorPowSwap V 0 i = 𝟙 _
      rw [tensorPowSwap_of_le V 0 i (by omega), whiskerLeft_id]
  | n + 2, i + 1, h => by
      change V ◁ tensorPowSwap V (n + 1) i = 𝟙 _
      rw [tensorPowSwap_of_le V (n + 1) i (by omega), whiskerLeft_id]
  | n + 2, 0, h => absurd h (by omega)

/-- `sᵢ ≫ sᵢ = 𝟙` for all `n`, `i`: the relation `σᵢ² = 1` by which the `Bₙ`-action factors
through `Sₙ` in a symmetric category; it holds in every symmetric monoidal category, so in
particular in every symmetric tensor category (the source's regime).
See more: EGNO, Tensor categories, Definition 9.9.5 (and the sentence before it, printed p. 291).
Catalogue: qt-def-exterior-power. -/
theorem tensorPowSwap_comp_self (V : C) :
    ∀ n i : ℕ, tensorPowSwap V n i ≫ tensorPowSwap V n i = 𝟙 _
  | n + 2, 0 => by
      change ((α_ V V (tensorPow V n)).inv ≫ (β_ V V).hom ▷ tensorPow V n ≫
        (α_ V V (tensorPow V n)).hom) ≫ ((α_ V V (tensorPow V n)).inv ≫
          (β_ V V).hom ▷ tensorPow V n ≫ (α_ V V (tensorPow V n)).hom) = 𝟙 (V ⊗ V ⊗ tensorPow V n)
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight,
        Category.id_comp, Iso.inv_hom_id]
  | n + 2, i + 1 => by
      change V ◁ tensorPowSwap V (n + 1) i ≫ V ◁ tensorPowSwap V (n + 1) i =
        𝟙 (V ⊗ tensorPow V (n + 1))
      rw [← whiskerLeft_comp, tensorPowSwap_comp_self V (n + 1) i, whiskerLeft_id]
  | 1, i + 1 => by rw [tensorPowSwap_of_le V 1 (i + 1) (by omega), Category.id_comp]
  | 0, i => by rw [tensorPowSwap_of_le V 0 i (by omega), Category.id_comp]
  | 1, 0 => by rw [tensorPowSwap_of_le V 1 0 (by omega), Category.id_comp]

end TensorPowSwap

section TensorPowSwapModuleCat

variable {R : Type} [CommRing R]

/-- The pure tensor `f 0 ⊗ (f 1 ⊗ (⋯ ⊗ (f (n - 1) ⊗ 1)))` of `V^{⊗n}` in `R`-modules.

See more: EGNO, Tensor categories, Definition 9.9.5.
Catalogue: qt-def-exterior-power. -/
def pureTensorPow (V : ModuleCat.{0} R) :
    (n : ℕ) → (Fin n → V) → (tensorPow V n : ModuleCat.{0} R)
  | 0, _ => (1 : R)
  | n + 1, f => (f ⟨0, Nat.succ_pos n⟩ ⊗ₜ[R] pureTensorPow V n (fun j => f j.succ) :
      (V ⊗ tensorPow V n : ModuleCat.{0} R))

/-- On the source's range `i + 1 < n`, `tensorPowSwap V n i` acts on pure tensors as the generator
`σ_{i+1} = id^{⊗i} ⊗ c_{V,V} ⊗ id^{⊗(n-i-2)}`: it swaps the factors `i` and `i + 1` of every pure
tensor, for every `n` and `i`. Stated over any commutative ring `R`. This agrees with the source
where `R` is a field and `V` is finite-dimensional (a symmetric tensor category); elsewhere the
Lean gives the same swap and the source says nothing.
See more: EGNO, Tensor categories, Definition 9.9.5 (Remark 8.2.5, printed p. 198).
Catalogue: qt-def-exterior-power. -/
theorem tensorPowSwap_pureTensorPow (V : ModuleCat.{0} R) :
    ∀ (n i : ℕ) (h : i + 1 < n) (f : Fin n → V),
      (tensorPowSwap V n i).hom (pureTensorPow V n f) =
        pureTensorPow V n (f ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩)
  | n + 2, 0, h, f => by
      change f ⟨1, by omega⟩ ⊗ₜ[R] (f ⟨0, by omega⟩ ⊗ₜ[R]
        pureTensorPow V n (fun j => f j.succ.succ)) = _
      simp only [pureTensorPow, Function.comp_apply]
      have a : (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) ⟨0 + 1, h⟩) ⟨0, by omega⟩ = ⟨1, h⟩ :=
        Equiv.swap_apply_left _ _
      have b : (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) ⟨0 + 1, h⟩) (Fin.succ ⟨0, by omega⟩) =
          ⟨0, by omega⟩ :=
        Equiv.swap_apply_right _ _
      have c : ∀ j : Fin n,
          (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) ⟨0 + 1, h⟩) j.succ.succ = j.succ.succ :=
        fun j => Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      rw [a, b]
      simp only [c]
      rfl
  | n + 2, i + 1, h, f => by
      change f ⟨0, by omega⟩ ⊗ₜ[R] (tensorPowSwap V (n + 1) i).hom
        (pureTensorPow V (n + 1) (fun j => f j.succ)) = _
      rw [tensorPowSwap_pureTensorPow V (n + 1) i (by omega)]
      conv_rhs => rw [pureTensorPow]
      congr 2
      funext j
      exact congrArg f ((Fin.succ_injective _).swap_apply _ _ _).symm

/-- Index check at `n = 3`, `i = 1`: `tensorPowSwap V 3 1` sends `x ⊗ y ⊗ z` to `x ⊗ z ⊗ y`
(the source's `σ₂`, not `σ₁`).
See more: EGNO, Tensor categories, Definition 9.9.5 (Remark 8.2.5, printed p. 198).
Catalogue: qt-def-exterior-power. -/
theorem tensorPowSwap_three_one (V : ModuleCat.{0} R) (x y z : V) :
    (tensorPowSwap V 3 1).hom (pureTensorPow V 3 ![x, y, z]) = pureTensorPow V 3 ![x, z, y] := by
  rw [tensorPowSwap_pureTensorPow V 3 1 (by omega)]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- In range at `n = 2`, `i = 0` the value is not the identity: for `V = ℚ²` in `ModuleCat ℚ`,
`tensorPowSwap V 2 0 ≠ 𝟙`. Here `V` is finite-dimensional, so it and its tensor powers lie in the
symmetric tensor category `FGModuleCat ℚ`, the source's setting, with the same tensor product.
See more: EGNO, Tensor categories, Definition 9.9.5 (Remark 8.2.5, printed p. 198).
Catalogue: qt-def-exterior-power. -/
theorem tensorPowSwap_two_zero_ne_id :
    tensorPowSwap (ModuleCat.of ℚ (Fin 2 → ℚ)) 2 0 ≠ 𝟙 _ := by
  intro h
  have e := tensorPowSwap_pureTensorPow (ModuleCat.of ℚ (Fin 2 → ℚ)) 2 0 (by omega)
    ![Pi.single 0 1, Pi.single 1 1]
  rw [h] at e
  replace e : (Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
      (Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := e
  let ψ : TensorProduct ℚ (Fin 2 → ℚ) ℚ →ₗ[ℚ] ℚ :=
    TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 1) LinearMap.id)
  let φ : TensorProduct ℚ (Fin 2 → ℚ) (TensorProduct ℚ (Fin 2 → ℚ) ℚ) →ₗ[ℚ] ℚ :=
    TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 0) ψ)
  have := congrArg φ e
  simp [φ, ψ] at this

end TensorPowSwapModuleCat

end LieObjectSanity
end
