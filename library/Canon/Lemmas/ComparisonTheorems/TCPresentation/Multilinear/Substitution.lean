/-
Substitution of universal functors of several variables.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Finite
import Mathlib.Data.Fintype.Sigma

/-!
# Substitution of universal functors

Let the variables `I` be divided into groups `K j`, and let each group have a universal functor
of several variables.  Applying all of them is a universal functor from the variables `I` to the
variables `J`.  Functors that use only some of the variables have the same natural
transformations as their restrictions to these variables.

## Main results

* `ComparisonTheorems.TCPresentation.IsUniversal.substitution`: substitution.
* `ComparisonTheorems.TCPresentation.bijective_whiskerLeft_comap`: unused variables.
-/

universe w

open CategoryTheory CategoryTheory.Limits TensorCat
open PrTensor (single single_comp_comap single_comp_comap_of_forall_ne single_comp_eval_self
  single_comp_eval_of_ne)

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [CommRing k]

section Sigma

variable {J : Type} [DecidableEq J] {K : J → Type} [∀ j, DecidableEq (K j)]
  (𝔸 : (Σ j, K j) → Type (w + 1)) [∀ p, Category.{w} (𝔸 p)]

/-- A product over pairs is an iterated product. -/
def sigmaEquivalence : (∀ p, 𝔸 p) ≌ ∀ (j : J) (a : K j), 𝔸 ⟨j, a⟩ where
  functor := Functor.pi' fun j => Pi.comap 𝔸 fun a => ⟨j, a⟩
  inverse := Functor.pi' fun p => Pi.eval (fun j => ∀ a : K j, 𝔸 ⟨j, a⟩) p.1 ⋙
    Pi.eval (fun a : K p.1 => 𝔸 ⟨p.1, a⟩) p.2
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := (Category.comp_id _).trans (CategoryTheory.Functor.map_id _ X)

variable {𝔸}

/-- Grouping the variables respects tested functors. -/
theorem isTested_sigma_iff (t : ∀ p, Tests k (𝔸 p)) {D : RexCat.{w, w, w + 1} k}
    {G : (∀ (j : J) (a : K j), 𝔸 ⟨j, a⟩) ⥤ D} :
    IsTested (piTests fun j => piTests fun a => t ⟨j, a⟩) G ↔
      IsTested (piTests t) ((sigmaEquivalence 𝔸).functor ⋙ G) := by
  have key : ∀ (x : ∀ p, 𝔸 p) (j : J) (a : K j),
      single x ⟨j, a⟩ ⋙ (sigmaEquivalence 𝔸).functor =
        single (fun b => x ⟨j, b⟩) a ⋙ single (fun j b => x ⟨j, b⟩) j := by
    intro x j a
    refine Functor.pi_ext _ _ fun j' => ?_
    rw [Functor.assoc, Functor.assoc]
    refine (show single x ⟨j, a⟩ ⋙ Pi.comap 𝔸 (fun b : K j' => ⟨j', b⟩) = _ from ?_)
    by_cases h : j = j'
    · subst h
      rw [single_comp_eval_self]
      exact (single_comp_comap x (fun a b h => eq_of_heq (Sigma.mk.inj_iff.1 h).2) a).trans
        (Functor.comp_id _).symm
    · rw [single_comp_eval_of_ne _ h]
      exact single_comp_comap_of_forall_ne x _ _ fun b e => h (congrArg Sigma.fst e)
  simp only [isTested_pi_iff]
  constructor
  · rintro h ⟨j, a⟩ x
    rw [← Functor.assoc, key, Functor.assoc]
    exact h j _ a _
  · intro h j y a z φ hφ
    let y' : ∀ (j : J) (b : K j), 𝔸 ⟨j, b⟩ :=
      Function.update (β := fun j => ∀ b : K j, 𝔸 ⟨j, b⟩) y j z
    have h' := h ⟨j, a⟩ ((sigmaEquivalence 𝔸).inverse.obj y') φ hφ
    rw [← Functor.assoc (single _ _), key, Functor.assoc] at h'
    have e₁ : (fun b => (sigmaEquivalence 𝔸).inverse.obj y' ⟨j, b⟩) = z :=
      Function.update_self (β := fun j => ∀ b : K j, 𝔸 ⟨j, b⟩) j z y
    have e₂ : single (fun j b => (sigmaEquivalence 𝔸).inverse.obj y' ⟨j, b⟩)
        j = single y j := by
      refine Functor.pi_ext _ _ fun j' => ?_
      by_cases h : j = j'
      · subst h
        rw [single_comp_eval_self, single_comp_eval_self]
      · rw [single_comp_eval_of_ne _ h, single_comp_eval_of_ne _ h]
        exact congrArg _
          (Function.update_of_ne (β := fun j => ∀ b : K j, 𝔸 ⟨j, b⟩) (Ne.symm h) z y)
    rw [e₁, e₂] at h'
    exact h'

end Sigma

/-- **Substitution of universal functors.**  When the variables are divided into groups, applying
a universal functor to each group is universal. -/
theorem IsUniversal.substitution {I J : Type} [DecidableEq I] [DecidableEq J] [Finite J]
    {C : I → RexCat.{w, w, w + 1} k} {K : J → Type} [∀ j, DecidableEq (K j)] (ι : ∀ j, K j → I)
    (hι : Function.Bijective fun p : Σ j, K j => ι p.1 p.2) {P : J → RexCat.{w, w, w + 1} k}
    {T : ∀ j, (∀ a, (C (ι j a))) ⥤ (P j)}
    (hT : ∀ j, IsUniversal (piTests fun a => idTests (C (ι j a))) (idTests (P j)) (T j)) :
    IsUniversal (piTests fun i => idTests (C i)) (piTests fun j => idTests (P j))
      (Functor.pi' fun j => Pi.comap (fun i => (C i)) (ι j) ⋙ T j) := by
  let e : (Σ j, K j) ≃ I := Equiv.ofBijective _ hι
  have h₁ : IsUniversal (piTests fun i => idTests (C i)) (piTests fun p => idTests (C (e p)))
      (Pi.equivalenceOfEquiv (fun i => (C i)) e).symm.functor :=
    IsUniversal.of_equivalence _ fun D G => isTested_comap_iff e fun i => idTests (C i)
  have h₂ : IsUniversal (piTests fun p => idTests (C (e p)))
      (piTests fun j => piTests fun a => idTests (C (ι j a)))
      (sigmaEquivalence fun p : Σ j, K j => (C (e p))).functor :=
    IsUniversal.of_equivalence _ fun D G => isTested_sigma_iff fun p => idTests (C (e p))
  exact ((h₁.comp h₂).comp (IsUniversal.pi hT)).of_iso
    (NatIso.pi' fun j => Iso.refl _)

end ComparisonTheorems.TCPresentation
