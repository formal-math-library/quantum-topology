/-
The operations of an unbiased semistrict symmetric monoidal 2-category at words of units.
-/
import Canon.Lemmas.ComplementaryLemmas.UnbiasedPoint.GrayIdentities
import Canon.Lemmas.ComplementaryLemmas.UnbiasedSemistrict.Blocks

/-!
# Words of units

The unit is the tensor product of an empty block, so at a word of units the operations `β^σ`,
`X^{σ,σ'}` and `⊗ⁿ β^{τᵢ} ≅ β^{⊔τᵢ}` of an unbiased semistrict symmetric monoidal 2-category are
identities, the cells if `X^e` is an identity on the empty word.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.UnbiasedPoint

variable (N : SymMonBicat.{w, v, u})

/-- The word of `n` units. -/
abbrev unitWord (n : ℕ) : Fin n → N.carrier := fun _ => N.monoidal.tensorUnit.unit

theorem perm_eq_one {n : ℕ} (σ : Equiv.Perm (Fin (∑ _ : Fin n, 0))) : σ = 1 :=
  Equiv.ext fun i => (Fin.cast (by simp) i : Fin 0).elim0

variable [Bicategory.Strict N.carrier]

/-- The tensor product of units is the unit. -/
theorem tensorPow_unitWord [hN : IsGray N] : ∀ n : ℕ, tensorPow N.monoidal.toTensorAssociator
    N.monoidal.tensorUnit (unitWord N n) = N.monoidal.tensorUnit.unit
  | 0 => rfl
  | n + 1 => (hN.out.tensorObj_unit_left _).trans (tensorPow_unitWord n)

/-- The tensor product of tensor products of units is the unit. -/
theorem tensorPow_unitWords [IsGray N] {n : ℕ} (m : Fin n → ℕ) :
    tensorPow N.monoidal.toTensorAssociator N.monoidal.tensorUnit
      (fun i => tensorPow N.monoidal.toTensorAssociator N.monoidal.tensorUnit (unitWord N (m i))) =
      N.monoidal.tensorUnit.unit := by
  rw [← tensorPow_unitWord N n]
  exact congrArg _ (funext fun i => tensorPow_unitWord N (m i))

variable {N} (E : UnbiasedSemistrictSymmetricMonoidal N.monoidal.toTensorAssociator
  N.monoidal.pentagonator N.monoidal.twoUnitors)

include E in
/-- The monoidal part of an unbiased semistrict symmetric monoidal 2-category is a Gray monoid. -/
theorem isGray : IsGray N := ⟨E.isGrayMonoid⟩

variable [IsGray N]

/-- `β^σ` at a word of units. -/
instance isId_braid {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsId₁ (E.braid σ (unitWord N n)) := by
  have h := UnbiasedStrings.braid_blocks E (fun _ => 0) σ (unitWord N _)
  rw [perm_eq_one (Equiv.Perm.blockSlotMap _ σ _), UnbiasedStrings.braid_one] at h
  exact IsId₁.of_heq ((tensorPow_unitWord N n).trans (tensorPow_unitWord N _).symm)
    ((tensorPow_unitWord N n).trans (tensorPow_unitWord N _).symm) h

instance {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) : IsId₁ (E.braid σ' (unitWord N n ∘ σ)) :=
  isId_braid E σ'

/-- `X^{σ,σ'}` at a word of units. -/
instance isId_X [UnbiasedStrings.IsNormal E] {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) :
    IsId₂ (E.X σ σ' (unitWord N n)).hom := by
  refine ⟨UnbiasedStrings.isId_X_blocks E (fun _ => 0) σ σ' (unitWord N _) ?_⟩
  rw [perm_eq_one (Equiv.Perm.blockSlotMap _ σ _)]
  exact UnbiasedStrings.isId_X_left E _ _

/-- `X^e` at any word. -/
instance [UnbiasedStrings.IsNormal E] {n : ℕ} (x : Fin n → N.carrier) : IsId₂ (E.Xe x).hom :=
  ⟨UnbiasedStrings.isId_Xe E x⟩

/-- The naturality cells of `β^σ` at identities. -/
instance {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → N.carrier) :
    IsId₂ (E.braidNat σ fun i => 𝟙 (x i)).hom := by
  obtain ⟨e, he⟩ := E.braidNat_id σ x
  exact ⟨e, congrArg Iso.hom he⟩

/-- A copy of `β^{⊔τᵢ}` at words of units. -/
theorem isId_blockBraid {n : ℕ} (m : Fin n → ℕ) (τ : ∀ i, Equiv.Perm (Fin (m i)))
    {c : tensorPow N.monoidal.toTensorAssociator N.monoidal.tensorUnit
        (fun i => tensorPow _ N.monoidal.tensorUnit (unitWord N (m i))) ⟶
      tensorPow N.monoidal.toTensorAssociator N.monoidal.tensorUnit
        (fun i => tensorPow _ N.monoidal.tensorUnit (unitWord N (m i) ∘ τ i))}
    (hc : c ≍ E.braid (Equiv.Perm.blockSlotMap m 1 τ) (concatWord fun i => unitWord N (m i))) :
    IsId₁ c :=
  IsId₁.of_heq ((tensorPow_unitWords N m).trans (tensorPow_unitWord N _).symm)
    ((tensorPow_unitWords N m).trans (tensorPow_unitWord N _).symm)
    (g := E.braid (Equiv.Perm.blockSlotMap m 1 τ) (unitWord N _)) hc

set_option backward.isDefEq.respectTransparency false in
/-- `⊗ⁿ β^{τᵢ} ≅ β^{⊔τᵢ}` at words of units. -/
theorem isId_blockIso [UnbiasedStrings.IsNormal E] : ∀ {n : ℕ} (m : Fin n → ℕ)
    (τ : ∀ i, Equiv.Perm (Fin (m i))) {c : tensorPow N.monoidal.toTensorAssociator N.monoidal.tensorUnit
        (fun i => tensorPow _ N.monoidal.tensorUnit (unitWord N (m i))) ⟶
      tensorPow N.monoidal.toTensorAssociator N.monoidal.tensorUnit
        (fun i => tensorPow _ N.monoidal.tensorUnit (unitWord N (m i) ∘ τ i))}
    (hc : c ≍ E.braid (Equiv.Perm.blockSlotMap m 1 τ) (concatWord fun i => unitWord N (m i))),
    IsId₂ (E.blockIso m τ (fun i => unitWord N (m i)) hc).hom
  | 0, m, τ, c, hc => by
    have : IsId₁ c := isId_blockBraid E m τ hc
    exact ⟨UnbiasedStrings.isId_of_heq rfl rfl HEq.rfl (heq_of_eq (IsId₁.eq c (𝟙 _)))
      (E.blockIso_zero m τ (fun i => unitWord N (m i)) hc) ⟨rfl, rfl⟩⟩
  | n + 1, m, τ, c, hc => by
    have : IsId₁ c := isId_blockBraid E m τ hc
    have hx : Fin.append (unitWord N (m 0)) (concatWord fun i : Fin n => unitWord N (m i.succ)) =
        unitWord N _ := funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact Fin.append_left _ _ i
      · exact Fin.append_right _ _ i
    have hc' : 𝟙 (tensorPow N.monoidal.toTensorAssociator N.monoidal.tensorUnit fun i : Fin n =>
          tensorPow _ N.monoidal.tensorUnit (unitWord N (m i.succ))) ≍
        E.braid (Equiv.Perm.blockSlotMap (fun i => m i.succ) 1 fun i => τ i.succ) (unitWord N _) :=
      IsId₁.heq ((tensorPow_unitWords N _).trans (tensorPow_unitWord N _).symm) _ _
    have ih := isId_blockIso (fun i => m i.succ) (fun i => τ i.succ) hc'
    have e : N.monoidal.tensorHom (E.braid (τ 0) (unitWord N (m 0))) (𝟙 _) = c := IsId₁.eq _ _
    rw [E.blockIso_succ m τ (fun i => unitWord N (m i)) hc hc' (eqToHom e) ?_]
    · infer_instance
    · rw [hx]
      exact IsId₂.heq ((tensorPow_unitWords N m).trans (tensorPow_unitWord N _).symm) _ _

end ComplementaryLemmas.UnbiasedPoint
