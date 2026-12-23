import Canon.CategoryTheory.Omega.NCategory

universe u

noncomputable section

namespace SSet.InfinityCatModel

open CategoryTheory Simplicial

variable (M : SSet.InfinityCatModel.{u})

/-- Every `n`-category is an `(n + 1)`-category.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.4.1. -/
def isNCategory_succ_statement : Prop :=
  ∀ (n : ℕ) (C : M.cat _⦋0⦌), M.IsNCategory n C → M.IsNCategory (n + 1) C

/-- The morphism ∞-categories of a space are spaces.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.4.1. -/
def isSpace_mor_statement : Prop :=
  ∀ (C : M.cat _⦋0⦌), M.IsSpace C → ∀ x y, M.IsSpace (M.mor C x y)

/-- Being an `n`-category is invariant under equivalences.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.4.1. -/
def isNCategory_of_isIso_statement : Prop :=
  ∀ (n : ℕ) {C D : M.cat _⦋0⦌} (F : SSet.Edge C D), F.IsEquivalence →
    M.IsNCategory n C → M.IsNCategory n D

/-- The point is a space.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.4.1. -/
def isSpace_point_statement : Prop := M.IsSpace M.point

/-- The walking arrow `D¹` is not a space.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.4.1. -/
def not_isSpace_arrow_statement : Prop := ¬ M.IsSpace M.arrow

/-- The `n`-disk is an `n`-category.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.5.1. -/
def disk_isNCategory_statement : Prop := ∀ n : ℕ, M.IsNCategory n (M.disk n)

/-- A space whose space of objects is a set is gaunt.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Remark 2.5.12. -/
def isGaunt_of_isSpace_statement : Prop :=
  ∀ C : M.cat _⦋0⦌, M.IsSpace C → HigherCat.IsHomotopicallyDiscrete (M.obj C) → M.IsGaunt C

/-- The statement that an `n`-category is `n`-gaunt′ if and only if it is gaunt.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Remark 2.5.12. -/
def isNGauntPrime_iff_isGaunt_statement : Prop :=
  ∀ (n : ℕ) (C : M.cat _⦋0⦌), M.IsNCategory n C → (M.IsNGauntPrime n C ↔ M.IsGaunt C)

/-- A space passes the source-evaluation test. -/
theorem IsSpace.isSourceEvalEquiv {C : M.cat _⦋0⦌} (h : M.IsSpace C) :
    M.IsSourceEvalEquiv C :=
  h 0

/-- A space is one that passes the test and whose morphism ∞-categories are spaces. -/
theorem isSpace_iff (C : M.cat _⦋0⦌) :
    M.IsSpace C ↔ M.IsSourceEvalEquiv C ∧ ∀ x y, M.IsSpace (M.mor C x y) :=
  ⟨fun h => ⟨h 0, fun x y k => h (k + 1) x y⟩,
    fun h k => by
      cases k with
      | zero => exact h.1
      | succ k => exact fun x y => h.2 x y k⟩

/-- The morphism ∞-categories of a space are spaces: shift the dimension. -/
theorem isSpace_mor : M.isSpace_mor_statement :=
  fun _ h x y k => h (k + 1) x y

/-- Every `n`-category is an `(n + 1)`-category. -/
theorem isNCategory_succ : M.isNCategory_succ_statement := by
  intro n
  induction n with
  | zero => exact fun C h => M.isSpace_mor C h
  | succ n ih => exact fun C h x y => ih _ (h x y)

end SSet.InfinityCatModel
