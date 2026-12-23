import Canon.Burnside.ChainLength
import Canon.Burnside.Cube
import Canon.Lemmas.Burnside.ChainLength
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Tests for bounded chains of non-identity morphisms

A category with one morphism, the cube category and finite chains; monotonicity of the bound;
categories with a non-identity endomorphism or isomorphism, which have no bound.
-/

namespace Burnside

namespace ChainLengthSanity

open CategoryTheory

/-- Example. In a category with one object and one morphism every sequence of composable
non-identity morphisms is empty. -/
theorem chainLengthLE_discrete (n : ℕ) : ChainLengthLE (Discrete PUnit.{1}) n := by
  intro x y p hp
  cases p with
  | nil => exact Nat.zero_le _
  | cons p f =>
    rw [NoIdentity] at hp
    exact absurd (Subsingleton.elim f (eqToHom (Subsingleton.elim _ _))) (hp.2 _)

/-- Example. In the cube category `2^n` the sequences of composable non-identity morphisms
have length at most `n`. -/
theorem chainLengthLE_cube_self (n : ℕ) : ChainLengthLE (Cube n) n :=
  chainLengthLE_cube n

/-- Example. In the chain `0 < 1 < ⋯ < n` the sequences of composable non-identity morphisms
have length at most `n`. -/
theorem chainLengthLE_fin_succ (n : ℕ) : ChainLengthLE (Fin (n + 1)) n :=
  chainLengthLE_fin n

/-- Non-example. The chain `0 < 1` has a non-identity morphism, so the bound `0` fails. -/
theorem not_chainLengthLE_fin_two_zero : ¬ ChainLengthLE (Fin 2) 0 := by
  intro h
  have hf : ∀ e : (0 : Fin 2) = 1, (homOfLE (by decide) : (0 : Fin 2) ⟶ 1) ≠ eqToHom e :=
    fun e => absurd e (by decide)
  exact absurd (h _ ((noIdentity_toPath _).2 hf)) (by decide)

/-- Property. The bound may be increased. -/
theorem chainLengthLE_mono {C : Type*} [Category C] {m n : ℕ} (h : ChainLengthLE C m)
    (hmn : m ≤ n) : ChainLengthLE C n :=
  fun p hp => (h p hp).trans hmn

/-- Non-example. A category with a non-identity endomorphism has no bound: the endomorphism
may be repeated. -/
theorem not_chainLengthLE_of_ne_id {C : Type*} [Category C] {x : C} (f : x ⟶ x) (hf : f ≠ 𝟙 x)
    (m : ℕ) : ¬ ChainLengthLE C m :=
  not_chainLengthLE_of_endo f hf m

/-- Property. In a category with a bound, the only isomorphisms are the identities. -/
theorem iso_hom_eq_eqToHom {C : Type*} [Category C] {m : ℕ} (hC : ChainLengthLE C m) {x y : C}
    (e : x ≅ y) : ∃ h : x = y, e.hom = eqToHom h := by
  by_contra hcon
  have hhom : ∀ h : x = y, e.hom ≠ eqToHom h := fun h hh => hcon ⟨h, hh⟩
  have hinv : ∀ h : y = x, e.inv ≠ eqToHom h := by
    intro h hh
    subst h
    refine hhom rfl ?_
    have h1 := e.hom_inv_id
    rw [hh, eqToHom_refl, Category.comp_id] at h1
    exact h1
  exact hC.comp_ne_eqToHom e.hom e.inv hhom hinv rfl e.hom_inv_id

/-- Value. The bound `0` holds exactly when every morphism is an identity. -/
theorem chainLengthLE_zero_iff {C : Type*} [Category C] :
    ChainLengthLE C 0 ↔ ∀ {x y : C} (f : x ⟶ y), ∃ h : x = y, f = eqToHom h := by
  constructor
  · intro hC x y f
    by_contra hcon
    have hf : ∀ h : x = y, f ≠ eqToHom h := fun h hh => hcon ⟨h, hh⟩
    exact absurd (hC _ ((noIdentity_toPath f).2 hf)) (Nat.not_succ_le_zero 0)
  · intro h x y p hp
    cases p with
    | nil => exact le_rfl
    | cons p f =>
      obtain ⟨e, he⟩ := h f
      exact absurd he (((noIdentity_cons p f).1 hp).2 e)

/-- Non-example. The bound `n` of the chain `0 < 1 < ⋯ < n` is sharp: the chain with `n + 2`
elements has a sequence of `n + 1` composable non-identity morphisms, so the bound `n` fails. -/
theorem not_chainLengthLE_fin_add_two (n : ℕ) : ¬ ChainLengthLE (Fin (n + 2)) n := by
  intro hC
  have key : ∀ i : ℕ, ∀ hi : i < n + 2,
      ∃ p : Quiver.Path (0 : Fin (n + 2)) ⟨i, hi⟩, NoIdentity p ∧ p.length = i := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨Quiver.Path.nil, noIdentity_nil _, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨p, hp, hl⟩ := ih (Nat.lt_of_succ_lt hi)
      have hle : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (n + 2)) ≤ ⟨i + 1, hi⟩ :=
        Fin.mk_le_mk.2 (Nat.le_succ i)
      refine ⟨p.cons (homOfLE hle), (noIdentity_cons _ _).2 ⟨hp, fun h => ?_⟩, ?_⟩
      · exact absurd (Fin.mk.inj h) (Nat.succ_ne_self i).symm
      · rw [Quiver.Path.length_cons, hl]
  obtain ⟨p, hp, hl⟩ := key (n + 1) (Nat.lt_succ_self _)
  have h := hC p hp
  rw [hl] at h
  exact Nat.not_succ_le_self n h

end ChainLengthSanity

end Burnside
