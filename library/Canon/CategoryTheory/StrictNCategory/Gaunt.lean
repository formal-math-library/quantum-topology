import Canon.CategoryTheory.StrictNCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Retract

universe u

namespace CategoryTheory

variable {n : ℕ}

/-- A strict `n`-category is *gaunt* if for every `k ≥ 1` the only invertible `k`-morphisms are
identities: a `(j+1)`-cell `a` with a `∗_j`-inverse `b` is a `j`-cell.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 27.2.
Catalogue: qt-def-gaunt-category. -/
def StrictNCategory.IsGaunt {C : Type u} (S : StrictNCategory n C) : Prop :=
  ∀ (j : ℕ) (a b : C), S.src (j + 1) a = a → S.tgt j a = S.src j b → S.tgt j b = S.src j a →
    S.comp j a b = S.src j a → S.comp j b a = S.tgt j a → S.src j a = a

/-- The category of gaunt strict `n`-categories, a full subcategory of `StrictNCat n`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 27.2.
Catalogue: qt-def-gaunt-category. -/
abbrev GauntNCat (n : ℕ) :=
  ObjectProperty.FullSubcategory fun C : StrictNCat.{u} n => C.str.IsGaunt

local macro "globe_tac" : tactic => `(tactic|
  (simp only [ULift.ext_iff, Fin.ext_iff, apply_ite ULift.down, apply_ite Fin.val] at * <;>
    (try split_ifs at *) <;> omega))

/-- The strict `n`-category structure of the `k`-cell `C_k` (`k ≤ n`), the free-walking
`k`-morphism: cells `0, …, 2k`, cell `m` of dimension `m / 2`, `s_i m = 2i` and `t_i m = 2i+1`
below its dimension, and all composites trivial.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27.4, p. 62.
Catalogue: qt-def-the-category-n-of-cells. -/
def globeStr (n : ℕ) (k : Fin (n + 1)) :
    StrictNCategory n (ULift.{u} (Fin (2 * k.val + 1))) where
  src i m := ⟨⟨if m.down.1 / 2 ≤ i then m.down.1 else 2 * i,
    by have := m.down.2; split_ifs <;> omega⟩⟩
  tgt i m := ⟨⟨if m.down.1 / 2 ≤ i then m.down.1 else 2 * i + 1,
    by have := m.down.2; split_ifs <;> omega⟩⟩
  comp i a b := if a.down.1 / 2 ≤ i then b else a
  src_of_le := by rintro j ⟨⟨a, ha⟩⟩ h; have := k.2; globe_tac
  tgt_of_le := by rintro j ⟨⟨a, ha⟩⟩ h; have := k.2; globe_tac
  bdry_low := by rintro i j ⟨⟨a, ha⟩⟩ h; globe_tac
  bdry_high := by rintro i j ⟨⟨a, ha⟩⟩ h; globe_tac
  bdry_comp := by rintro j ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ h; globe_tac
  bdry_comp_high := by rintro i j ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ h h'; globe_tac
  id_comp := by rintro j ⟨⟨a, ha⟩⟩; globe_tac
  comp_id := by rintro j ⟨⟨a, ha⟩⟩; globe_tac
  assoc := by rintro j ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ ⟨⟨c, hc⟩⟩ h h'; globe_tac
  interchange := by
    rintro i j ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ ⟨⟨c, hc⟩⟩ ⟨⟨d, hd⟩⟩ h h₁ h₂ h₃; globe_tac

/-- The `k`-cell `C_k`, `0 ≤ k ≤ n`, as a gaunt strict `n`-category.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27.4, p. 62.
Catalogue: qt-def-the-category-n-of-cells. -/
def globe (n : ℕ) (k : Fin (n + 1)) : GauntNCat.{u} n :=
  ⟨⟨_, globeStr n k⟩, by
    rintro j ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ h₁ h₂ h₃ h₄ h₅; dsimp only [globeStr] at *; globe_tac⟩

/-- The objects of `Υ_n`: the smallest class of gaunt `n`-categories containing the cells
`C_0, …, C_n` and closed under retracts and under pullbacks over cells `(−) ×_{C_k} (−)`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27.4, p. 62.
Catalogue: qt-def-the-category-n-of-cells. -/
inductive IsCellular (n : ℕ) : GauntNCat.{u} n → Prop
  /-- Each cell `C_k` is cellular. -/
  | cell (k : Fin (n + 1)) : IsCellular n (globe n k)
  /-- A retract of a cellular object is cellular. -/
  | of_retract {X Y : GauntNCat.{u} n} : Retract X Y → IsCellular n Y → IsCellular n X
  /-- A pullback over a cell of cellular objects is cellular. -/
  | of_isPullback {X Y P : GauntNCat.{u} n} (k : Fin (n + 1)) {f : X ⟶ globe n k}
      {g : Y ⟶ globe n k} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} :
      IsPullback p₁ p₂ f g → IsCellular n X → IsCellular n Y → IsCellular n P

/-- The category `Υ_n` of cells: the full subcategory of gaunt `n`-categories on `IsCellular n`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27.4, p. 62.
Catalogue: qt-def-the-category-n-of-cells. -/
abbrev CellCategory (n : ℕ) := ObjectProperty.FullSubcategory (IsCellular.{u} n)

end CategoryTheory
