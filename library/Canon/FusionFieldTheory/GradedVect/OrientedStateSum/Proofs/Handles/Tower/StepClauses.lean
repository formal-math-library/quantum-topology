/-
The steps of a tower at the vectors of the tuples, from slabs and the equations at a circle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutPasting
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The steps at the vectors of the tuples

Let a step of a tower act at a slab and let the vectors of the tuples on its two levels be the
vectors of cut surfaces whose middle parts come, additively, semilinearly and naturally in the
surface, from cells at a circle.  Then the equation of a 1-handle at the circle says that the step
takes the vector of a tuple to one multiple of the sum over its extensions, and that of a 2-handle
that it takes the vector of a tuple to one multiple of that of its restriction.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_step_snoc`: **the step of a 1-handle.**
* `FusionFieldTheory.Handles.Tower.exists_step_init`: **the step of a 2-handle.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

universe w v u

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {o Q Q₂ : FinBimodCat k C D}
  {p : o ⟶ Q₂} {q : Q₂ ⟶ o} {b₁ b₂ : Q₂ ⟶ o} {N : (Q ⟶ Q) ⥤ (Q₂ ⟶ Q₂)} {b b' : Q ⟶ o}
  (Λ : ∀ d : Q ⟶ Q, (b ⟶ d ≫ b') →+ (b₁ ⟶ N.obj d ≫ b₂)) (σ : k → k)
  (hσ : ∀ (d : Q ⟶ Q) (c : k) (γ : b ⟶ d ≫ b'), Λ d (c • γ) = σ c • Λ d γ)
  (hΛ : ∀ {d d' : Q ⟶ Q} (γ : b ⟶ d ≫ b') (h : d ⟶ d'),
    Λ d' (γ ≫ h ▷ b') = Λ d γ ≫ N.map h ▷ b₂)
  {G : Type*} {j : ℕ} {d : Q ⟶ Q} {S S' : o ⟶ o}
  (gp : (Fin j → G) → (𝟙 o ⟶ p ≫ b₁)) (gq : (Fin j → G) → (b₂ ⟶ q)) (γ : b ⟶ d ≫ b')
  (A : G → (b ⟶ b')) {c : k}

include hσ hΛ

/-- **The step of a 1-handle.** If the equation at the circle gives a multiple of the sum of the
loops, the step takes the vector of a tuple to one multiple of the sum over its extensions. -/
theorem exists_step_snoc [Fintype G] (η : d ⟶ 𝟙 Q)
    (heq : γ ≫ η ▷ b' ≫ (λ_ b').hom = c • ∑ y, A y)
    (e : S ≅ p ≫ N.obj d ≫ q) (e' : S' ≅ p ≫ N.obj (𝟙 Q) ≫ q) (u : S ⟶ S')
    (hu : u ≫ e'.hom = e.hom ≫ p ◁ N.map η ▷ q)
    (v : (Fin j → G) → (𝟙 o ⟶ S)) (v' : (Fin (j + 1) → G) → (𝟙 o ⟶ S'))
    (hv : ∀ z, v z ≫ e.hom = slabVector (gp z) (gq z) (Λ d γ))
    (hv' : ∀ z y, v' (Fin.snoc z y) ≫ e'.hom =
      slabVector (gp z) (gq z) (Λ (𝟙 Q) (A y ≫ (λ_ b').inv))) :
    ∃ a : k, ∀ z, v z ≫ u = a • ∑ y, v' (Fin.snoc z y) := by
  have e₁ : γ ≫ η ▷ b' = c • ∑ y, A y ≫ (λ_ b').inv := by
    rw [← Preadditive.sum_comp, ← Linear.smul_comp, ← heq, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  exact exists_forall_comp_eq_smul_sum (N.map η) e e' u hu gp gq (Λ d γ)
    (fun y => Λ (𝟙 Q) (A y ≫ (λ_ b').inv)) (c := σ c) (by rw [← hΛ, e₁, hσ, map_sum]) v
    (fun z y => v' (Fin.snoc z y)) hv hv'

/-- **The step of a 2-handle.** If the equation at the circle takes every loop to one multiple of
a cell of the cut, the step takes the vector of a tuple to one multiple of that of its
restriction. -/
theorem exists_step_init (η : 𝟙 Q ⟶ d) (heq : ∀ y, A y ≫ (λ_ b').inv ≫ η ▷ b' = c • γ)
    (e : S ≅ p ≫ N.obj (𝟙 Q) ≫ q) (e' : S' ≅ p ≫ N.obj d ≫ q) (u : S ⟶ S')
    (hu : u ≫ e'.hom = e.hom ≫ p ◁ N.map η ▷ q)
    (v : (Fin (j + 1) → G) → (𝟙 o ⟶ S)) (v' : (Fin j → G) → (𝟙 o ⟶ S'))
    (hv : ∀ z y, v (Fin.snoc z y) ≫ e.hom =
      slabVector (gp z) (gq z) (Λ (𝟙 Q) (A y ≫ (λ_ b').inv)))
    (hv' : ∀ z, v' z ≫ e'.hom = slabVector (gp z) (gq z) (Λ d γ)) :
    ∃ a : k, ∀ z, v z ≫ u = a • v' (Fin.init z) := by
  obtain ⟨a, ha⟩ := exists_forall_comp_eq_smul (N.map η) e e' u hu gp gq
    (fun y => Λ (𝟙 Q) (A y ≫ (λ_ b').inv)) (Λ d γ) (c := σ c)
    (fun y => by rw [← hΛ, Category.assoc, heq y, hσ]) (fun z y => v (Fin.snoc z y)) v' hv hv'
  refine ⟨a, fun z => ?_⟩
  have := ha (Fin.init z) (z (Fin.last j))
  rwa [Fin.snoc_init_self] at this

end FusionFieldTheory.Handles.Tower
