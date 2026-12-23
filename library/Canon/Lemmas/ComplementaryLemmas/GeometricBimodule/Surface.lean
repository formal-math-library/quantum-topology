import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.ArcRing

/-!
# The multiplication of a surface, in the basis of labellings

`Khovanov.surfaceMul` merges the incoming circles of each component of a surface onto one outgoing
circle and comultiplies from there.  Its structure constants in the basis of labellings are the
values of the surface.
-/

open Finset EdgeProduct KhovanovArc LabelTensor
open scoped TensorProduct Classical

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {A₁ A₂ B Γ ι₁ ι₂ κ Γ' : Type*} [Fintype A₁] [Fintype A₂] [Fintype B] [Fintype Γ]
  [Fintype ι₁] [Fintype ι₂] [Fintype κ] [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B]
  [DecidableEq Γ]

/-- The structure constants of `Khovanov.surfaceMul` are the values of the surface. -/
theorem sum_surfaceCoeff_smul_pure {ι : A₁ ⊕ A₂ → Γ} {ο : B → Γ} {s : Γ → ℕ}
    (S : Presentation ι ο s) (e₁ : A₁ ≃ ι₁) (e₂ : A₂ ≃ ι₂) (e : B ≃ κ) (ε : Γ ≃ Γ')
    {in₁ : ι₁ → Γ'} {in₂ : ι₂ → Γ'} {out : κ → Γ'} {base : Γ' → κ} {s' : Γ' → ℕ}
    (h₁ : ∀ x, ε (ι (.inl x)) = in₁ (e₁ x)) (h₂ : ∀ x, ε (ι (.inr x)) = in₂ (e₂ x))
    (ho : ∀ y, ε (ο y) = out (e y)) (hb : ∀ k, out (base k) = k) (hs : ∀ k, s' (ε k) = s k)
    (ℓ₁ : A₁ → Bool) (ℓ₂ : A₂ → Bool) :
    ∑ ℓ' : B → Bool, surfaceCoeff ι ο (genusOfSaddles ι ο s) (Sum.elim ℓ₁ ℓ₂) ℓ' •
        LabelTensor.pure (ℓ' ∘ e.symm) =
      Khovanov.surfaceMul in₁ in₂ out base s' (LabelTensor.pure (ℓ₁ ∘ e₁.symm))
        (LabelTensor.pure (ℓ₂ ∘ e₂.symm)) := by
  have h1 : ∑ ℓ' : B → Bool, surfaceCoeff ι ο (genusOfSaddles ι ο s) (Sum.elim ℓ₁ ℓ₂) ℓ' •
        LabelTensor.pure (ℓ' ∘ e.symm) = push ℤ (DualNumber ℤ) e
          (S.map comulOne (LabelTensor.pure (Sum.elim ℓ₁ ℓ₂))) := by
    conv_rhs => rw [← sum_evalAt_smul_pure (S.map _ _), map_sum]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    rw [map_smul, Published.Links.ArcAlgebra.push_pure, S.evalAt_map_eq_surfaceCoeff]
  let root : Γ → B := fun k => e.symm (base (ε k))
  have hroot : ∀ k, ο (root k) = k := fun k => by
    apply ε.injective
    rw [ho, Equiv.apply_symm_apply, hb]
  have hin₁ : Khovanov.mulAlong ℤ (base ∘ in₁) (LabelTensor.pure (ℓ₁ ∘ e₁.symm)) =
      push ℤ (DualNumber ℤ) (e ∘ (root ∘ ι) ∘ Sum.inl) (LabelTensor.pure ℓ₁) := by
    rw [← Published.Links.ArcAlgebra.push_pure]
    refine (push_push _ _ _).trans ?_
    congr 2
    exact funext fun q => by simp [root, h₁]
  have hin₂ : Khovanov.mulAlong ℤ (base ∘ in₂) (LabelTensor.pure (ℓ₂ ∘ e₂.symm)) =
      push ℤ (DualNumber ℤ) (e ∘ (root ∘ ι) ∘ Sum.inr) (LabelTensor.pure ℓ₂) := by
    rw [← Published.Links.ArcAlgebra.push_pure]
    refine (push_push _ _ _).trans ?_
    congr 2
    exact funext fun q => by simp [root, h₂]
  have hgenus : ∀ o, (2 + s' (out (e o)) - (Nat.card {i // in₁ i = out (e o)} +
      Nat.card {i // in₂ i = out (e o)} + Nat.card {k // out k = out (e o)})) / 2 =
        genusOfSaddles ι ο s (ο o) := fun o => by
    have h : (univ.filter fun x => ι x = ο o).card =
        (univ.filter fun x => ι (.inl x) = ο o).card +
          (univ.filter fun x => ι (.inr x) = ο o).card := by
      simp only [Finset.card_filter, Fintype.sum_sum_type]
    unfold genusOfSaddles
    rw [← ho, hs, Published.Links.ArcAlgebra.card_fibre e₁ ε h₁,
      Published.Links.ArcAlgebra.card_fibre e₂ ε h₂,
      Published.Links.ArcAlgebra.card_fibre e ε ho, h]
    congr!
  rw [h1, Published.Links.ArcAlgebra.map_eq_star S isBalanced_comulOne hroot, Presentation.pure_sum,
    map_mul, map_mul, map_mul, push_push, push_push, push_push, push_push, map_prod]
  simp only [Khovanov.surfaceMul, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.mulRight_apply, LinearMap.mul_apply', hin₁, hin₂]
  congr 1
  refine Fintype.prod_equiv e _ _ fun o => ?_
  have hr : e (root (ο o)) = base (out (e o)) := by simp [root, ho]
  rw [Published.Links.ArcAlgebra.comul_one, hgenus, ← hr]
  by_cases hoo : root (ο o) = o
  · rw [if_pos hoo, if_pos (congrArg _ hoo), push_single]
  · rw [if_neg hoo, if_neg fun h => hoo (e.injective h), push_edge]
    rfl

end ComplementaryLemmas.GeometricBimodule
