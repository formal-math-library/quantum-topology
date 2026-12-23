import Canon.Hadic.Antipode
import Canon.Hadic.Core
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.Hadic.RibbonLaws

/-!
# Characters of a topological Hopf algebra and the universal R-matrix

Let `A` be a topological Hopf algebra over `k⟦X⟧` with antipode `S` and universal R-matrix `R`, and
let `χ` and `χ'` be characters of `A`, algebra maps to `k⟦X⟧`.  Then `(χ ⊗̂ χ')(R)` is a unit, and
applying the antipode in one of the two factors gives its inverse.
-/

open PowerSeries TensorProduct Hadic

namespace ComplementaryLemmas.QuantumLink

section Pair

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B]

/-- The algebra map `χ ⊗̂ χ'` on the completed tensor product, for two characters. -/
noncomputable def pairCharacter (χ : A →ₐ[k⟦X⟧] k⟦X⟧) (χ' : B →ₐ[k⟦X⟧] k⟦X⟧) :
    completedTensor k A B →ₐ[k⟦X⟧] k⟦X⟧ :=
  completionLift k (Algebra.TensorProduct.lift χ χ' fun _ _ => Commute.all _ _)

theorem pairCharacter_tmul (χ : A →ₐ[k⟦X⟧] k⟦X⟧) (χ' : B →ₐ[k⟦X⟧] k⟦X⟧) (a : A) (b : B) :
    pairCharacter k χ χ' (Hadic.tmul k a b) = χ a * χ' b :=
  (completionLift_toCompletion k _ _).trans (Algebra.TensorProduct.lift_tmul _ _ _ _ _)

/-- The algebra map `χ ⊗̂ χ'` is the linear form `χ ⊗̂ χ'`. -/
theorem completedTensorForm_eq_pairCharacter (χ : A →ₐ[k⟦X⟧] k⟦X⟧) (χ' : B →ₐ[k⟦X⟧] k⟦X⟧) :
    completedTensorForm k χ.toLinearMap χ'.toLinearMap = (pairCharacter k χ χ').toLinearMap :=
  completedTensor_linearMap_ext k fun a b =>
    (completedTensorForm_tmul k _ _ a b).trans (pairCharacter_tmul k χ χ' a b).symm

/-- Algebra maps before `χ ⊗̂ χ'`. -/
theorem pairCharacter_completedTensorMap {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B']
    [Algebra k⟦X⟧ B'] (χ : A' →ₐ[k⟦X⟧] k⟦X⟧) (χ' : B' →ₐ[k⟦X⟧] k⟦X⟧) (f : A →ₐ[k⟦X⟧] A')
    (g : B →ₐ[k⟦X⟧] B') (x : completedTensor k A B) :
    pairCharacter k χ χ' (completedTensorMap k f g x) =
      pairCharacter k (χ.comp f) (χ'.comp g) x := by
  have h : (pairCharacter k χ χ').toLinearMap ∘ₗ (completedTensorMap k f g).toLinearMap =
      (pairCharacter k (χ.comp f) (χ'.comp g)).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, completedTensorMap_tmul, pairCharacter_tmul, pairCharacter_tmul]
      rfl
  exact LinearMap.congr_fun h x

/-- A product of two images of a two-tensor seen by two characters. -/
theorem pairCharacter_mul_of_mul {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B']
    [Algebra k⟦X⟧ B'] (χ : A' →ₐ[k⟦X⟧] k⟦X⟧) (χ' : B' →ₐ[k⟦X⟧] k⟦X⟧) {f f₁ f₂ : A →ₐ[k⟦X⟧] A'}
    {g g₁ g₂ : B →ₐ[k⟦X⟧] B'} {x : completedTensor k A B}
    (h : completedTensorMap k f g x = completedTensorMap k f₁ g₁ x * completedTensorMap k f₂ g₂ x) :
    pairCharacter k (χ.comp f) (χ'.comp g) x =
      pairCharacter k (χ.comp f₁) (χ'.comp g₁) x * pairCharacter k (χ.comp f₂) (χ'.comp g₂) x := by
  simp only [← pairCharacter_completedTensorMap, h, map_mul]

theorem pairCharacter_comp_inl (χ : A →ₐ[k⟦X⟧] k⟦X⟧) (χ' : B →ₐ[k⟦X⟧] k⟦X⟧) :
    (pairCharacter k χ χ').comp (inl k A B) = χ :=
  AlgHom.ext fun a => (pairCharacter_tmul k χ χ' a 1).trans (by rw [map_one, mul_one])

theorem pairCharacter_comp_inr (χ : A →ₐ[k⟦X⟧] k⟦X⟧) (χ' : B →ₐ[k⟦X⟧] k⟦X⟧) :
    (pairCharacter k χ χ').comp (inr k A B) = χ' :=
  AlgHom.ext fun b => (pairCharacter_tmul k χ χ' 1 b).trans (by rw [map_one, one_mul])

end Pair

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {R : completedTensor k A A}

/-- The counit squared is the counit. -/
private theorem pairCharacter_counit (hΔ : IsBialgebra k Δ ε) : (pairCharacter k ε ε).comp Δ = ε :=
  AlgHom.ext fun x => by
    have h₁ := congrArg (pairCharacter k (AlgHom.id k⟦X⟧ k⟦X⟧) ε) (hΔ.counit_comul x)
    rwa [pairCharacter_completedTensorMap, pairCharacter_tmul, AlgHom.id_comp, AlgHom.comp_id,
      map_one, one_mul] at h₁

/-- An idempotent unit is `1`. -/
private theorem eq_one_of_mul_self {x : k⟦X⟧} (hx : IsUnit x) (h : x = x * x) : x = 1 :=
  hx.mul_left_cancel (h.symm.trans (mul_one x).symm)

/-- If `χ₁` and `χ₂` multiply to the counit, then `(χ₁ ⊗̂ χ')(R)` and `(χ₂ ⊗̂ χ')(R)` are inverse to
one another. -/
theorem pairCharacter_mul_fst (hR : IsUniversalRMatrix k Δ R) (hΔ : IsBialgebra k Δ ε)
    {χ₁ χ₂ : A →ₐ[k⟦X⟧] k⟦X⟧} (h : (pairCharacter k χ₁ χ₂).comp Δ = ε) (χ' : A →ₐ[k⟦X⟧] k⟦X⟧) :
    pairCharacter k χ₁ χ' R * pairCharacter k χ₂ χ' R = 1 := by
  have key : ∀ χ₁ χ₂ : A →ₐ[k⟦X⟧] k⟦X⟧, pairCharacter k ((pairCharacter k χ₁ χ₂).comp Δ) χ' R =
      pairCharacter k χ₁ χ' R * pairCharacter k χ₂ χ' R := fun χ₁ χ₂ =>
    (pairCharacter_mul_of_mul k (pairCharacter k χ₁ χ₂) χ' hR.comul_fst).trans <|
      congrArg₂ (fun f g => pairCharacter k f χ' R * pairCharacter k g χ' R)
        (pairCharacter_comp_inl k χ₁ χ₂) (pairCharacter_comp_inr k χ₁ χ₂)
  have h₁ := key ε ε
  rw [pairCharacter_counit hΔ] at h₁
  rw [← key, h]
  exact eq_one_of_mul_self (hR.isUnit.map _) h₁

/-- If `χ₁` and `χ₂` multiply to the counit, then `(χ ⊗̂ χ₂)(R)` and `(χ ⊗̂ χ₁)(R)` are inverse to
one another. -/
theorem pairCharacter_mul_snd (hR : IsUniversalRMatrix k Δ R) (hΔ : IsBialgebra k Δ ε)
    {χ₁ χ₂ : A →ₐ[k⟦X⟧] k⟦X⟧} (h : (pairCharacter k χ₁ χ₂).comp Δ = ε) (χ : A →ₐ[k⟦X⟧] k⟦X⟧) :
    pairCharacter k χ χ₂ R * pairCharacter k χ χ₁ R = 1 := by
  have key : ∀ χ₁ χ₂ : A →ₐ[k⟦X⟧] k⟦X⟧, pairCharacter k χ ((pairCharacter k χ₁ χ₂).comp Δ) R =
      pairCharacter k χ χ₂ R * pairCharacter k χ χ₁ R := fun χ₁ χ₂ =>
    (pairCharacter_mul_of_mul k χ (pairCharacter k χ₁ χ₂) hR.comul_snd).trans <|
      congrArg₂ (fun f g => pairCharacter k χ f R * pairCharacter k χ g R)
        (pairCharacter_comp_inr k χ₁ χ₂) (pairCharacter_comp_inl k χ₁ χ₂)
  have h₁ := key ε ε
  rw [pairCharacter_counit hΔ] at h₁
  rw [← key, h]
  exact eq_one_of_mul_self (hR.isUnit.map _) h₁

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {S : A →ₗ[k⟦X⟧] A}

/-- The character `χ ∘ S` for `anti = true`, and `χ` for `anti = false`. -/
noncomputable def legCharacter (hS : IsAntipode k Δ ε S) (χ : A →ₐ[k⟦X⟧] k⟦X⟧) :
    Bool → (A →ₐ[k⟦X⟧] k⟦X⟧)
  | false => χ
  | true => AlgHom.ofLinearMap (χ.toLinearMap ∘ₗ S) ((congrArg χ (hS.map_one k)).trans (map_one χ))
      fun x y => (congrArg χ (hS.map_mul k x y)).trans ((map_mul χ _ _).trans (mul_comm _ _))

theorem legCharacter_false (hS : IsAntipode k Δ ε S) (χ : A →ₐ[k⟦X⟧] k⟦X⟧) :
    legCharacter hS χ false = χ := rfl

theorem legCharacter_true_apply (hS : IsAntipode k Δ ε S) (χ : A →ₐ[k⟦X⟧] k⟦X⟧) (x : A) :
    legCharacter hS χ true x = χ (S x) := rfl

/-- `χ ∘ S` and `χ` multiply to the counit. -/
theorem pairCharacter_antipode_comul (hS : IsAntipode k Δ ε S) (χ : A →ₐ[k⟦X⟧] k⟦X⟧) :
    (pairCharacter k (legCharacter hS χ true) χ).comp Δ = ε := by
  have h : (pairCharacter k (legCharacter hS χ true) χ).toLinearMap =
      χ.toLinearMap ∘ₗ mulMap k S LinearMap.id :=
    completedTensor_linearMap_ext k fun a b => by
      rw [AlgHom.toLinearMap_apply, pairCharacter_tmul, LinearMap.comp_apply, mulMap_tmul,
        AlgHom.toLinearMap_apply, map_mul, legCharacter_true_apply, LinearMap.id_apply]
  refine AlgHom.ext fun x => (LinearMap.congr_fun h (Δ x)).trans ?_
  rw [LinearMap.comp_apply, (hS.mul_comul x).1]
  exact χ.commutes (ε x)

/-- The number that two characters give to the two legs of a crossing, with the antipode on the
legs of strands that run upwards. -/
theorem pairCharacter_legs (hS : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R)
    {χ χ' : A →ₐ[k⟦X⟧] k⟦X⟧} {u : k⟦X⟧ˣ} (hu : pairCharacter k χ χ' R = u) (inv a a' : Bool) :
    pairCharacter k (legCharacter hS χ a) (legCharacter hS χ' a')
        (if inv then Ring.inverse R else R) =
      (u ^ ((if inv then -1 else 1) * (if a = a' then 1 else -1) : ℤ) : k⟦X⟧ˣ) := by
  have hΔ := hS.isBialgebra
  have inv_eq : ∀ {x : k⟦X⟧} {v : k⟦X⟧ˣ}, x * v = 1 → x = (v⁻¹ : k⟦X⟧ˣ) := fun h =>
    Units.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h)
  have h₁ : pairCharacter k (legCharacter hS χ true) χ' R = (u⁻¹ : k⟦X⟧ˣ) :=
    inv_eq (hu ▸ pairCharacter_mul_fst hR hΔ (pairCharacter_antipode_comul hS χ) χ')
  have h₂ : pairCharacter k χ (legCharacter hS χ' true) R = (u⁻¹ : k⟦X⟧ˣ) :=
    inv_eq ((mul_comm _ _).trans
      (hu ▸ pairCharacter_mul_snd hR hΔ (pairCharacter_antipode_comul hS χ') χ))
  have h₃ : pairCharacter k (legCharacter hS χ true) (legCharacter hS χ' true) R = u := by
    have h := pairCharacter_mul_fst hR hΔ (pairCharacter_antipode_comul hS χ)
      (legCharacter hS χ' true)
    rw [h₂] at h
    rw [inv_eq h, inv_inv]
  have h₄ : pairCharacter k (legCharacter hS χ a) (legCharacter hS χ' a') R =
      (u ^ (if a = a' then 1 else -1 : ℤ) : k⟦X⟧ˣ) := by
    cases a <;> cases a' <;> simp [legCharacter_false, *]
  cases inv
  · simpa using h₄
  · have h := map_mul (pairCharacter k (legCharacter hS χ a) (legCharacter hS χ' a'))
      (Ring.inverse R) R
    rw [Ring.inverse_mul_cancel R hR.isUnit, map_one, h₄] at h
    rw [if_pos rfl, if_pos rfl, neg_one_mul, zpow_neg]
    exact inv_eq h.symm

end ComplementaryLemmas.QuantumLink
