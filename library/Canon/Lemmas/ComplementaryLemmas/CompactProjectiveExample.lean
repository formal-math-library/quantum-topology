import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.Order.CompleteLattice.Basic

/-!
# A hom-functor that preserves colimits and not copowers

The sets of natural numbers form a closed symmetric monoidal category, with inclusions as morphisms
and the set of sums as tensor product. The hom-functor out of the set `{1}` sends a set `B` to the
set of the `n` with `1 + n` in `B`. It preserves unions, so it preserves all colimits, but it does
not preserve the copower of `{1}` and `{0}`.
-/

open CategoryTheory MonoidalCategory Limits

namespace ComplementaryLemmas.Copower

/-- The sets of natural numbers, as a monoidal category: morphisms are inclusions, and the tensor
product of two sets is the set of the sums. -/
def NatSet : Type := Set ℕ

namespace NatSet

instance : CompleteLattice NatSet := inferInstanceAs (CompleteLattice (Set ℕ))

instance : Membership ℕ NatSet := inferInstanceAs (Membership ℕ (Set ℕ))

/-- The set of the numbers with a property. -/
def mk (P : ℕ → Prop) : NatSet := {n | P n}

@[simp]
theorem mem_mk {P : ℕ → Prop} {n : ℕ} : n ∈ mk P ↔ P n := Iff.rfl

theorem le_iff {A B : NatSet} : A ≤ B ↔ ∀ n : ℕ, n ∈ A → n ∈ B := Iff.rfl

theorem hom_eq {A B : NatSet} (f g : A ⟶ B) : f = g := Subsingleton.elim _ _

/-- The sums of an element of `A` and an element of `B`. -/
def add (A B : NatSet) : NatSet := mk fun n => ∃ a b : ℕ, a ∈ A ∧ b ∈ B ∧ a + b = n

/-- The `n` whose sum with each element of `A` is in `B`. -/
def hom (A B : NatSet) : NatSet := mk fun n => ∀ a : ℕ, a ∈ A → a + n ∈ B

theorem add_le_iff {A B D : NatSet} : add A B ≤ D ↔ B ≤ hom A D := by
  constructor
  · intro h n hn a ha
    exact h ⟨a, n, ha, hn, rfl⟩
  · rintro h _ ⟨a, b, ha, hb, rfl⟩
    exact h hb a ha

theorem add_mono {A A' B B' : NatSet} (h : A ≤ A') (h' : B ≤ B') : add A B ≤ add A' B' := by
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, h ha, h' hb, rfl⟩

theorem add_comm' (A B : NatSet) : add A B = add B A := by
  refine le_antisymm ?_ ?_ <;> rintro _ ⟨a, b, ha, hb, rfl⟩ <;> exact ⟨b, a, hb, ha, add_comm _ _⟩

theorem add_assoc' (A B D : NatSet) : add (add A B) D = add A (add B D) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, d, ⟨a, b, ha, hb, rfl⟩, hd, rfl⟩
    exact ⟨a, b + d, ha, ⟨b, d, hb, hd, rfl⟩, (add_assoc _ _ _).symm⟩
  · rintro _ ⟨a, _, ha, ⟨b, d, hb, hd, rfl⟩, rfl⟩
    exact ⟨a + b, d, ⟨a, b, ha, hb, rfl⟩, hd, add_assoc _ _ _⟩

theorem zero_add' (A : NatSet) : add (mk fun n => n = 0) A = A := by
  refine le_antisymm ?_ fun n hn => ⟨0, n, rfl, hn, zero_add n⟩
  rintro _ ⟨_, b, rfl, hb, rfl⟩
  exact (congrArg (· ∈ A) (zero_add b)).mpr hb

instance : MonoidalCategory NatSet where
  tensorObj := add
  tensorUnit := mk fun n => n = 0
  whiskerLeft A _ _ f := homOfLE (add_mono le_rfl (leOfHom f))
  whiskerRight f B := homOfLE (add_mono (leOfHom f) le_rfl)
  associator A B D := eqToIso (add_assoc' A B D)
  leftUnitor A := eqToIso (zero_add' A)
  rightUnitor A := eqToIso ((add_comm' A _).trans (zero_add' A))

instance : SymmetricCategory NatSet where
  braiding A B := eqToIso (add_comm' A B)

instance : MonoidalClosed NatSet where
  closed A :=
    { rightAdj :=
        { obj := hom A
          map f := homOfLE fun _ h a ha => leOfHom f (h a ha) }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv B D :=
            { toFun f := homOfLE (add_le_iff.1 (leOfHom f))
              invFun f := homOfLE (add_le_iff.2 (leOfHom f))
              left_inv _ := hom_eq _ _
              right_inv _ := hom_eq _ _ } } }

open scoped MonoidalClosed

/-- The enriched hom-functor out of the set `{1}` does not preserve the copower `{1}` of `{1}` and
`{0}`: the set of the `n` with `1 + n` in `{0}` is empty, so its sums with `1` are not all the `n`
with `1 + n = 1`. -/
theorem not_isIso_one : ∃ (v y t : NatSet) (e : v ⟶ EnrichedCategory.Hom (V := NatSet) y t),
    (∀ (A n : NatSet) (μ : v ⊗ A ⟶ EnrichedCategory.Hom (V := NatSet) y n),
      ∃! g : A ⟶ EnrichedCategory.Hom (V := NatSet) t n, (e ⊗ₘ g) ≫ eComp NatSet y t n = μ) ∧
    ¬ IsIso (EnrichedCategory.Hom (V := NatSet) (mk fun n => n = 1) y ◁ e ≫
      eComp NatSet (mk fun n => n = 1) y t) := by
  refine ⟨mk fun n => n = 1, mk fun n => n = 0, mk fun n => n = 1, homOfLE ?_, ?_, ?_⟩
  · rintro _ rfl _ rfl
    rfl
  · intro A n μ
    refine ⟨homOfLE ?_, hom_eq _ _, fun _ _ => hom_eq _ _⟩
    rintro a ha _ rfl
    have h := leOfHom μ ⟨1, a, rfl, ha, rfl⟩ 0 rfl
    rwa [zero_add] at h
  · rintro ⟨f, -, -⟩
    obtain ⟨a, b, ha, -, -⟩ := leOfHom f (show 0 ∈ hom (mk fun n => n = 1) (mk fun n => n = 1) from
      fun a ha => ha)
    exact absurd (ha 1 rfl) (by simp)

end NatSet

end ComplementaryLemmas.Copower
