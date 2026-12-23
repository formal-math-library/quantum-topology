import Canon.CategoryTheory.StrictNCategory.Basic
import Mathlib.CategoryTheory.Iso

/-!
# Strict ω-categories

A strict ω-category in one-sorted form: a type of cells with, for every `j`, the `j`-source, the
`j`-target and the composition along `j`-cells. The laws are those of
`CategoryTheory.StrictNCategory`; the bound on the dimension is replaced by the condition that
every cell has some dimension.

## Main definitions

* `ComplementaryLemmas.OmegaStructure`: the structure of a strict ω-category on a type of cells.
* `ComplementaryLemmas.OmegaCat`: the category of strict ω-categories and strict ω-functors.
* `ComplementaryLemmas.OmegaStructure.toStrictNCategory`, `ComplementaryLemmas.OmegaStructure.ofStrictNCategory`:
  strict ω-categories without cells above dimension `n` are the strict `n`-categories of the
  library.
-/

universe u

open CategoryTheory

namespace ComplementaryLemmas

/-- The laws of a strict ω-category on a type `C` of cells, in one-sorted form, for the `j`-source
`s j` and the `j`-target `t j` of a cell and the composition `c j` of cells along a `j`-cell. They
are those of `CategoryTheory.StrictNCategory`, but that every cell is a `j`-cell for some `j`. It is
then its own `k`-source and `k`-target for `k ≥ j`. -/
def OmegaLaws {C : Type u} (s t : ℕ → C → C) (c : ℕ → C → C → C) : Prop :=
  (∀ a, ∃ j, s j a = a) ∧
  (∀ i j a, i < j → s i (s j a) = s i a ∧ s i (t j a) = s i a ∧
    t i (s j a) = t i a ∧ t i (t j a) = t i a) ∧
  (∀ i j a, i ≤ j → s j (s i a) = s i a ∧ t j (s i a) = s i a ∧
    s j (t i a) = t i a ∧ t j (t i a) = t i a) ∧
  (∀ j a b, t j a = s j b → s j (c j a b) = s j a ∧ t j (c j a b) = t j b) ∧
  (∀ i j a b, j < i → t j a = s j b →
    s i (c j a b) = c j (s i a) (s i b) ∧ t i (c j a b) = c j (t i a) (t i b)) ∧
  (∀ j a, c j (s j a) a = a) ∧
  (∀ j a, c j a (t j a) = a) ∧
  (∀ j a b d, t j a = s j b → t j b = s j d → c j (c j a b) d = c j a (c j b d)) ∧
  ∀ i j a b a' b', i < j → t j a = s j b → t j a' = s j b' → t i a = s i a' →
    c i (c j a b) (c j a' b') = c j (c i a a') (c i b b')

/-- The structure of a strict ω-category on a type `C` of cells: sources, targets and composites.
The composite of two cells that do not meet carries no information. -/
def OmegaStructure (C : Type u) : Type u :=
  {S : (ℕ → C → C) × (ℕ → C → C) × (ℕ → C → C → C) // OmegaLaws S.1 S.2.1 S.2.2}

namespace OmegaStructure

section

variable {C : Type u}

/-- A strict ω-category from its operations, with the laws one by one. -/
def of (src tgt : ℕ → C → C) (comp : ℕ → C → C → C) (exists_dim : ∀ a, ∃ j, src j a = a)
    (bdry_low : ∀ i j a, i < j → src i (src j a) = src i a ∧ src i (tgt j a) = src i a ∧
      tgt i (src j a) = tgt i a ∧ tgt i (tgt j a) = tgt i a)
    (bdry_high : ∀ i j a, i ≤ j → src j (src i a) = src i a ∧ tgt j (src i a) = src i a ∧
      src j (tgt i a) = tgt i a ∧ tgt j (tgt i a) = tgt i a)
    (bdry_comp : ∀ j a b, tgt j a = src j b →
      src j (comp j a b) = src j a ∧ tgt j (comp j a b) = tgt j b)
    (bdry_comp_high : ∀ i j a b, j < i → tgt j a = src j b →
      src i (comp j a b) = comp j (src i a) (src i b) ∧
        tgt i (comp j a b) = comp j (tgt i a) (tgt i b))
    (id_comp : ∀ j a, comp j (src j a) a = a) (comp_id : ∀ j a, comp j a (tgt j a) = a)
    (assoc : ∀ j a b c, tgt j a = src j b → tgt j b = src j c →
      comp j (comp j a b) c = comp j a (comp j b c))
    (interchange : ∀ i j a b c d, i < j → tgt j a = src j b → tgt j c = src j d →
      tgt i a = src i c → comp i (comp j a b) (comp j c d) = comp j (comp i a c) (comp i b d)) :
    OmegaStructure C :=
  ⟨(src, tgt, comp), exists_dim, bdry_low, bdry_high, bdry_comp, bdry_comp_high, id_comp, comp_id,
    assoc, interchange⟩

variable (S : OmegaStructure C)

/-- The `j`-source of a cell. -/
def src : ℕ → C → C := S.1.1

/-- The `j`-target of a cell. -/
def tgt : ℕ → C → C := S.1.2.1

/-- The composite of two cells along a `j`-cell. -/
def comp : ℕ → C → C → C := S.1.2.2

/-- Every cell has a dimension. -/
theorem exists_dim (a : C) : ∃ j, S.src j a = a := S.2.1 a

/-- The sources and targets of a cell of higher dimension. -/
theorem bdry_low (i j : ℕ) (a : C) : i < j →
    S.src i (S.src j a) = S.src i a ∧ S.src i (S.tgt j a) = S.src i a ∧
      S.tgt i (S.src j a) = S.tgt i a ∧ S.tgt i (S.tgt j a) = S.tgt i a :=
  S.2.2.1 i j a

/-- An `i`-source or `i`-target is an `i`-cell. -/
theorem bdry_high (i j : ℕ) (a : C) : i ≤ j →
    S.src j (S.src i a) = S.src i a ∧ S.tgt j (S.src i a) = S.src i a ∧
      S.src j (S.tgt i a) = S.tgt i a ∧ S.tgt j (S.tgt i a) = S.tgt i a :=
  S.2.2.2.1 i j a

/-- The source and the target of a composite along them. -/
theorem bdry_comp (j : ℕ) (a b : C) : S.tgt j a = S.src j b →
    S.src j (S.comp j a b) = S.src j a ∧ S.tgt j (S.comp j a b) = S.tgt j b :=
  S.2.2.2.2.1 j a b

/-- The higher sources and targets of a composite are composites. -/
theorem bdry_comp_high (i j : ℕ) (a b : C) : j < i → S.tgt j a = S.src j b →
    S.src i (S.comp j a b) = S.comp j (S.src i a) (S.src i b) ∧
      S.tgt i (S.comp j a b) = S.comp j (S.tgt i a) (S.tgt i b) :=
  S.2.2.2.2.2.1 i j a b

/-- The source is a unit. -/
theorem id_comp (j : ℕ) (a : C) : S.comp j (S.src j a) a = a := S.2.2.2.2.2.2.1 j a

/-- The target is a unit. -/
theorem comp_id (j : ℕ) (a : C) : S.comp j a (S.tgt j a) = a := S.2.2.2.2.2.2.2.1 j a

/-- Composition is associative. -/
theorem assoc (j : ℕ) (a b c : C) : S.tgt j a = S.src j b → S.tgt j b = S.src j c →
    S.comp j (S.comp j a b) c = S.comp j a (S.comp j b c) :=
  S.2.2.2.2.2.2.2.2.1 j a b c

/-- The interchange law. -/
theorem interchange (i j : ℕ) (a b c d : C) : i < j → S.tgt j a = S.src j b →
    S.tgt j c = S.src j d → S.tgt i a = S.src i c →
      S.comp i (S.comp j a b) (S.comp j c d) = S.comp j (S.comp i a c) (S.comp i b d) :=
  S.2.2.2.2.2.2.2.2.2 i j a b c d

end

variable {C : Type u} (S : OmegaStructure C)

/-- The structure of a strict `n`-category is one of a strict ω-category. -/
def ofStrictNCategory {n : ℕ} (T : StrictNCategory n C) : OmegaStructure C :=
  of T.src T.tgt T.comp (fun a => ⟨n, T.src_of_le n a (Nat.le_refl n)⟩) T.bdry_low T.bdry_high
    T.bdry_comp T.bdry_comp_high T.id_comp T.comp_id T.assoc T.interchange

/-- A cell that is its own `j`-source is its own `k`-source for `k ≥ j`. -/
theorem src_eq_of_le {j k : ℕ} (h : j ≤ k) {a : C} (ha : S.src j a = a) : S.src k a = a := by
  rw [← ha]
  exact (S.bdry_high j k a h).1

/-- A cell that is its own `j`-source is its own `k`-target for `k ≥ j`. -/
theorem tgt_eq_of_le {j k : ℕ} (h : j ≤ k) {a : C} (ha : S.src j a = a) : S.tgt k a = a := by
  rw [← ha]
  exact (S.bdry_high j k a h).2.1

/-- A strict ω-category all of whose cells have dimension at most `n` is a strict
`n`-category. -/
def toStrictNCategory {n : ℕ} (h : ∀ a, S.src n a = a) : StrictNCategory n C where
  src := S.src
  tgt := S.tgt
  comp := S.comp
  src_of_le _ a hj := S.src_eq_of_le hj (h a)
  tgt_of_le _ a hj := S.tgt_eq_of_le hj (h a)
  bdry_low := S.bdry_low
  bdry_high := S.bdry_high
  bdry_comp := S.bdry_comp
  bdry_comp_high := S.bdry_comp_high
  id_comp := S.id_comp
  comp_id := S.comp_id
  assoc := S.assoc
  interchange := S.interchange

/-- A strict `n`-category, seen as a strict ω-category and back. -/
theorem toStrictNCategory_ofStrictNCategory {n : ℕ} (T : StrictNCategory n C) :
    (ofStrictNCategory T).toStrictNCategory (fun a => T.src_of_le n a (Nat.le_refl n)) = T :=
  rfl

/-- A strict ω-category without cells above dimension `n`, seen as a strict `n`-category and
back. -/
theorem ofStrictNCategory_toStrictNCategory {n : ℕ} (h : ∀ a, S.src n a = a) :
    ofStrictNCategory (S.toStrictNCategory h) = S :=
  rfl

/-- The `i`-source of a `j`-source is the `i`-source, for `i < j`. -/
theorem src_src_of_lt {i j : ℕ} (h : i < j) (a : C) : S.src i (S.src j a) = S.src i a :=
  (S.bdry_low i j a h).1

/-- The `i`-source of a `j`-target is the `i`-source, for `i < j`. -/
theorem src_tgt_of_lt {i j : ℕ} (h : i < j) (a : C) : S.src i (S.tgt j a) = S.src i a :=
  (S.bdry_low i j a h).2.1

/-- The `i`-target of a `j`-source is the `i`-target, for `i < j`. -/
theorem tgt_src_of_lt {i j : ℕ} (h : i < j) (a : C) : S.tgt i (S.src j a) = S.tgt i a :=
  (S.bdry_low i j a h).2.2.1

/-- The `i`-target of a `j`-target is the `i`-target, for `i < j`. -/
theorem tgt_tgt_of_lt {i j : ℕ} (h : i < j) (a : C) : S.tgt i (S.tgt j a) = S.tgt i a :=
  (S.bdry_low i j a h).2.2.2

/-- An `i`-source is its own `j`-source for `i ≤ j`. -/
theorem src_src_of_le {i j : ℕ} (h : i ≤ j) (a : C) : S.src j (S.src i a) = S.src i a :=
  (S.bdry_high i j a h).1

/-- An `i`-source is its own `j`-target for `i ≤ j`. -/
theorem tgt_src_of_le {i j : ℕ} (h : i ≤ j) (a : C) : S.tgt j (S.src i a) = S.src i a :=
  (S.bdry_high i j a h).2.1

/-- An `i`-target is its own `j`-source for `i ≤ j`. -/
theorem src_tgt_of_le {i j : ℕ} (h : i ≤ j) (a : C) : S.src j (S.tgt i a) = S.tgt i a :=
  (S.bdry_high i j a h).2.2.1

/-- An `i`-target is its own `j`-target for `i ≤ j`. -/
theorem tgt_tgt_of_le {i j : ℕ} (h : i ≤ j) (a : C) : S.tgt j (S.tgt i a) = S.tgt i a :=
  (S.bdry_high i j a h).2.2.2

/-- A cell composed with itself along itself is itself. -/
theorem comp_self {j : ℕ} {a : C} (ha : S.src j a = a) : S.comp j a a = a := by
  have := S.id_comp j a
  rwa [ha] at this

/-- Composing with the source on the left changes nothing. -/
theorem comp_eq_right {j : ℕ} {a b : C} (h : a = S.src j b) : S.comp j a b = b := by
  rw [h, S.id_comp]

/-- Composing with the target on the right changes nothing. -/
theorem comp_eq_left {j : ℕ} {a b : C} (h : S.tgt j a = b) : S.comp j a b = a := by
  rw [← h, S.comp_id]

end OmegaStructure

/-- A strict ω-category: a type of cells with the structure of one. -/
def OmegaCat : Type (u + 1) := Σ C : Type u, OmegaStructure C

namespace OmegaCat

/-- The type of cells. -/
def carrier (X : OmegaCat.{u}) : Type u := X.1

/-- The sources, targets and composites. -/
def str (X : OmegaCat.{u}) : OmegaStructure X.carrier := X.2

/-- A strict ω-functor: a map of cells that preserves all sources, targets and composites. -/
def Hom (X Y : OmegaCat.{u}) : Type u :=
  {f : X.carrier → Y.carrier // (∀ j a, f (X.str.src j a) = Y.str.src j (f a)) ∧
    (∀ j a, f (X.str.tgt j a) = Y.str.tgt j (f a)) ∧
    ∀ j a b, X.str.tgt j a = X.str.src j b →
      f (X.str.comp j a b) = Y.str.comp j (f a) (f b)}

namespace Hom

variable {X Y : OmegaCat.{u}} (F : Hom X Y)

/-- The map of cells. -/
def toFun : X.carrier → Y.carrier := F.1

/-- Sources are preserved. -/
theorem map_src (j : ℕ) (a : X.carrier) : F.toFun (X.str.src j a) = Y.str.src j (F.toFun a) :=
  F.2.1 j a

/-- Targets are preserved. -/
theorem map_tgt (j : ℕ) (a : X.carrier) : F.toFun (X.str.tgt j a) = Y.str.tgt j (F.toFun a) :=
  F.2.2.1 j a

/-- Composites are preserved. -/
theorem map_comp (j : ℕ) (a b : X.carrier) (h : X.str.tgt j a = X.str.src j b) :
    F.toFun (X.str.comp j a b) = Y.str.comp j (F.toFun a) (F.toFun b) :=
  F.2.2.2 j a b h

/-- A strict ω-functor from its map of cells, with the conditions one by one. -/
def of (toFun : X.carrier → Y.carrier)
    (map_src : ∀ j a, toFun (X.str.src j a) = Y.str.src j (toFun a))
    (map_tgt : ∀ j a, toFun (X.str.tgt j a) = Y.str.tgt j (toFun a))
    (map_comp : ∀ j a b, X.str.tgt j a = X.str.src j b →
      toFun (X.str.comp j a b) = Y.str.comp j (toFun a) (toFun b)) : Hom X Y :=
  ⟨toFun, map_src, map_tgt, map_comp⟩

variable {F}

@[ext]
theorem ext {G : Hom X Y} (h : F.toFun = G.toFun) : F = G := Subtype.ext h

end Hom

/-- Strict ω-categories and strict ω-functors form a category. -/
instance : Category OmegaCat.{u} where
  Hom := Hom
  id X := ⟨fun a => a, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  comp F G := ⟨fun a => G.toFun (F.toFun a),
    fun j a => (congrArg G.toFun (F.map_src j a)).trans (G.map_src j _),
    fun j a => (congrArg G.toFun (F.map_tgt j a)).trans (G.map_tgt j _),
    fun j a b h => (congrArg G.toFun (F.map_comp j a b h)).trans
      (G.map_comp j _ _ (by rw [← F.map_tgt, ← F.map_src, h]))⟩

variable {X Y Z : OmegaCat.{u}}

/-- Strict ω-functors with the same map of cells are equal. -/
theorem hom_ext {F G : X ⟶ Y} (h : ∀ a, F.toFun a = G.toFun a) : F = G :=
  Hom.ext (funext h)

/-- The identity functor on cells. -/
@[simp]
theorem id_toFun (a : X.carrier) : (𝟙 X : X ⟶ X).toFun a = a := rfl

/-- A composite functor on cells. -/
@[simp]
theorem comp_toFun (F : X ⟶ Y) (G : Y ⟶ Z) (a : X.carrier) :
    (F ≫ G).toFun a = G.toFun (F.toFun a) := rfl

/-- A strict ω-functor that is bijective on cells is an isomorphism. -/
theorem isIso_of_bijective (F : X ⟶ Y) (hF : Function.Bijective F.toFun) : IsIso F := by
  let e := Equiv.ofBijective _ hF
  have he (b : Y.carrier) : F.toFun (e.symm b) = b := e.apply_symm_apply b
  let G : Y ⟶ X := ⟨e.symm, fun j b => hF.1 (by rw [he, F.map_src, he]),
    fun j b => hF.1 (by rw [he, F.map_tgt, he]), fun j b c h => hF.1 (by
      rw [he, F.map_comp j _ _ (hF.1 (by rw [F.map_tgt, F.map_src, he, he, h])), he, he])⟩
  exact ⟨G, hom_ext fun a => e.symm_apply_apply a, hom_ext he⟩

/-- An isomorphism of strict ω-categories is bijective on cells. -/
theorem bijective_of_isIso (F : X ⟶ Y) [IsIso F] : Function.Bijective F.toFun := by
  refine Function.bijective_iff_has_inverse.2 ⟨(inv F).toFun, fun a => ?_, fun b => ?_⟩
  · exact congrArg (fun G : X ⟶ X => G.toFun a) (IsIso.hom_inv_id F)
  · exact congrArg (fun G : Y ⟶ Y => G.toFun b) (IsIso.inv_hom_id F)

end OmegaCat

end ComplementaryLemmas
