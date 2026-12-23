/-
Substitution of universal functors of several variables.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.Finite
import Mathlib.Data.Fintype.Sigma

/-!
# Substitution of universal functors

Let the variables `I` be divided into groups `K j`, and let each group have a universal functor
of several variables.  Applying all of them is a universal functor from the variables `I` to the
variables `J`.  Functors that use only some of the variables have the same natural
transformations as their restrictions to these variables.

## Main results

* `FactorizationHomology.Bridge.IsUniversal.substitution`: substitution.
* `FactorizationHomology.Bridge.bijective_whiskerLeft_comap`: unused variables.
-/

universe w

open CategoryTheory CategoryTheory.Limits PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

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
theorem isTested_sigma_iff (t : ∀ p, Tests k (𝔸 p)) {D : Pr.{w, w, w+1} k}
    {G : (∀ (j : J) (a : K j), 𝔸 ⟨j, a⟩) ⥤ D.carrier} :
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
    {C : I → Pr.{w, w, w+1} k} {K : J → Type} [∀ j, DecidableEq (K j)] (ι : ∀ j, K j → I)
    (hι : Function.Bijective fun p : Σ j, K j => ι p.1 p.2) {P : J → Pr.{w, w, w+1} k}
    {T : ∀ j, (∀ a, (C (ι j a)).carrier) ⥤ (P j).carrier}
    (hT : ∀ j, IsUniversal (piTests fun a => idTests (C (ι j a))) (idTests (P j)) (T j)) :
    IsUniversal (piTests fun i => idTests (C i)) (piTests fun j => idTests (P j))
      (Functor.pi' fun j => Pi.comap (fun i => (C i).carrier) (ι j) ⋙ T j) := by
  let e : (Σ j, K j) ≃ I := Equiv.ofBijective _ hι
  have h₁ : IsUniversal (piTests fun i => idTests (C i)) (piTests fun p => idTests (C (e p)))
      (Pi.equivalenceOfEquiv (fun i => (C i).carrier) e).symm.functor :=
    IsUniversal.of_equivalence _ fun D G => isTested_comap_iff e fun i => idTests (C i)
  have h₂ : IsUniversal (piTests fun p => idTests (C (e p)))
      (piTests fun j => piTests fun a => idTests (C (ι j a)))
      (sigmaEquivalence fun p : Σ j, K j => (C (e p)).carrier).functor :=
    IsUniversal.of_equivalence _ fun D G => isTested_sigma_iff fun p => idTests (C (e p))
  exact ((h₁.comp h₂).comp (IsUniversal.pi hT)).of_iso
    (NatIso.pi' fun j => Iso.refl _)

/-- Forgetting variables is fully faithful on natural transformations. -/
theorem bijective_whiskerLeft_comap {I J : Type} (C : I → Pr.{w, w, w+1} k) {ι : J → I}
    (hι : Function.Injective ι) {D : Type*} [Category D]
    (G G' : (∀ j, (C (ι j)).carrier) ⥤ D) :
    Function.Bijective fun η : G ⟶ G' =>
      Functor.whiskerLeft (Pi.comap (fun i => (C i).carrier) ι) η := by
  classical
  have hne := fun i => nonempty_carrier (C i)
  let x₀ : ∀ i, (C i).carrier := fun i => (hne i).some
  have hext : ∀ y : ∀ j, (C (ι j)).carrier, ∃ x : ∀ i, (C i).carrier, (fun j => x (ι j)) = y := by
    intro y
    refine ⟨fun i => if h : ∃ j, ι j = i then h.choose_spec ▸ y h.choose else x₀ i, ?_⟩
    funext j
    have h : ∃ j', ι j' = ι j := ⟨j, rfl⟩
    beta_reduce
    rw [dif_pos h]
    have key : ∀ (j' : J) (hj : ι j' = ι j), (hj ▸ y j' : (C (ι j)).carrier) = y j := by
      intro j' hj
      obtain rfl := hι hj
      rfl
    exact key _ h.choose_spec
  refine ⟨fun η η' h => NatTrans.ext (funext fun y => ?_), fun θ => ?_⟩
  · obtain ⟨x, rfl⟩ := hext y
    exact congr_app h x
  · choose s hs using hext
    -- between two extensions there is a morphism which is the identity on the variables used
    have hlink : ∀ x x' : ∀ i, (C i).carrier, ∀ u : (fun j => x (ι j)) ⟶ fun j => x' (ι j),
        ∃ v : x ⟶ x', (fun j => v (ι j)) = u := by
      intro x x' u
      refine ⟨fun i => if h : ∃ j, ι j = i then (h.choose_spec ▸ u h.choose : x i ⟶ x' i) else 0,
        funext fun j => ?_⟩
      have h : ∃ j', ι j' = ι j := ⟨j, rfl⟩
      beta_reduce
      rw [dif_pos h]
      have key : ∀ (j' : J) (hj : ι j' = ι j), (hj ▸ u j' : x (ι j) ⟶ x' (ι j)) = u j := by
        intro j' hj
        obtain rfl := hι hj
        rfl
      exact key _ h.choose_spec
    have hθ : ∀ x x', ∀ u : (fun j => x (ι j)) ⟶ fun j => x' (ι j),
        G.map u ≫ θ.app x' = θ.app x ≫ G'.map u := by
      intro x x' u
      obtain ⟨v, rfl⟩ := hlink x x' u
      exact θ.naturality v
    refine ⟨{ app := fun y => eqToHom (congrArg G.obj (hs y)).symm ≫ θ.app (s y) ≫
          eqToHom (congrArg G'.obj (hs y)), naturality := fun y y' u => ?_ },
      NatTrans.ext (funext fun x => ?_)⟩
    · have := hθ (s y) (s y') (eqToHom (hs y) ≫ u ≫ eqToHom (hs y').symm)
      simp only [Functor.map_comp, eqToHom_map, Category.assoc] at this
      simp only [Category.assoc]
      rw [← cancel_epi (eqToHom (congrArg G.obj (hs y))), ← cancel_mono
        (eqToHom (congrArg G'.obj (hs y')).symm)]
      simpa using this
    · have := hθ (s fun j => x (ι j)) x (eqToHom (hs fun j => x (ι j)))
      simp only [eqToHom_map] at this
      change eqToHom _ ≫ θ.app (s fun j => x (ι j)) ≫ eqToHom _ = θ.app x
      rw [← this, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end FactorizationHomology.Bridge
