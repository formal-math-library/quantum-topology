import Mathlib.CategoryTheory.Category.Basic

universe u v

namespace CategoryTheory

/-- A *strict `n`-category* on a set `C` of cells, one-sorted: `src j`, `tgt j` and `comp j`
(`s_j`, `t_j`, `∗_j`) make `C` a category for each `j`, with lower boundaries absorbing higher
ones (`bdry_low` for `i < j`, `bdry_high` for `i ≤ j`), composites having the right boundaries,
units, associativity, `s_i, t_i` functorial for `∗_j` with `j < i`, the interchange law, and
`s_j = t_j = id` for `j ≥ n` (every cell is an `n`-cell). Strict 0-categories are sets.
The source defines the notion by iterated enrichment; this is its one-sorted form, with the
axioms of Street and of Steiner. For `n = 0` and `n = 1` these are sets and small categories.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 1.1.
Catalogue: qt-def-strict-n-category. -/
structure StrictNCategory (n : ℕ) (C : Type u) where
  src : ℕ → C → C
  tgt : ℕ → C → C
  comp : ℕ → C → C → C
  src_of_le (j : ℕ) (a : C) : n ≤ j → src j a = a
  tgt_of_le (j : ℕ) (a : C) : n ≤ j → tgt j a = a
  bdry_low (i j : ℕ) (a : C) : i < j → src i (src j a) = src i a ∧ src i (tgt j a) = src i a ∧
    tgt i (src j a) = tgt i a ∧ tgt i (tgt j a) = tgt i a
  bdry_high (i j : ℕ) (a : C) : i ≤ j → src j (src i a) = src i a ∧ tgt j (src i a) = src i a ∧
    src j (tgt i a) = tgt i a ∧ tgt j (tgt i a) = tgt i a
  bdry_comp (j : ℕ) (a b : C) : tgt j a = src j b →
    src j (comp j a b) = src j a ∧ tgt j (comp j a b) = tgt j b
  bdry_comp_high (i j : ℕ) (a b : C) : j < i → tgt j a = src j b →
    src i (comp j a b) = comp j (src i a) (src i b) ∧
      tgt i (comp j a b) = comp j (tgt i a) (tgt i b)
  id_comp (j : ℕ) (a : C) : comp j (src j a) a = a
  comp_id (j : ℕ) (a : C) : comp j a (tgt j a) = a
  assoc (j : ℕ) (a b c : C) : tgt j a = src j b → tgt j b = src j c →
    comp j (comp j a b) c = comp j a (comp j b c)
  interchange (i j : ℕ) (a b c d : C) : i < j → tgt j a = src j b → tgt j c = src j d →
    tgt i a = src i c → comp i (comp j a b) (comp j c d) = comp j (comp i a c) (comp i b d)

variable {n : ℕ}

/-- A *strict `n`-functor*: a map of cells preserving all sources, targets and composites.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 1.1.
Catalogue: qt-def-strict-n-category. -/
structure StrictNFunctor {C : Type u} {D : Type v} (S : StrictNCategory n C)
    (T : StrictNCategory n D) where
  toFun : C → D
  map_src (j : ℕ) (a : C) : toFun (S.src j a) = T.src j (toFun a)
  map_tgt (j : ℕ) (a : C) : toFun (S.tgt j a) = T.tgt j (toFun a)
  map_comp (j : ℕ) (a b : C) : S.tgt j a = S.src j b →
    toFun (S.comp j a b) = T.comp j (toFun a) (toFun b)

/-- The type of strict `n`-categories: a type of cells with a strict `n`-category structure on
it. These are the objects of the category `Cat_n`, whose morphisms are the strict `n`-functors
(the instance that follows).

Convention: the objects of `Cat_n`, in the one-sorted form: a type of cells with a `StrictNCategory` structure, standing for a category enriched `n` times; the morphisms of `Cat_n`, the enriched functors, are the `StrictNFunctor`s, composed by the `Category` instance on this type.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 1.1.
Catalogue: qt-def-strict-n-category. -/
structure StrictNCat (n : ℕ) where
  carrier : Type u
  str : StrictNCategory n carrier

/-- Strict `n`-categories with strict `n`-functors, composed as functions on cells, form a
category.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 1.1.
Catalogue: qt-def-strict-n-category. -/
instance : Category (StrictNCat.{u} n) where
  Hom C D := StrictNFunctor C.str D.str
  id _ := ⟨id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  comp F G := ⟨G.toFun ∘ F.toFun,
    fun j a => by simp only [Function.comp_apply, F.map_src, G.map_src],
    fun j a => by simp only [Function.comp_apply, F.map_tgt, G.map_tgt], fun j a b h => by
      simp only [Function.comp_apply, F.map_comp j a b h,
        G.map_comp j _ _ (by rw [← F.map_tgt, ← F.map_src, h])]⟩

end CategoryTheory
