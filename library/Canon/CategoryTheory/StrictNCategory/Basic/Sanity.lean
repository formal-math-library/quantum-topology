import Canon.CategoryTheory.StrictNCategory.Basic
import Canon.CategoryTheory.StrictNCategory.Basic.Widening.Agreement
import Mathlib.Data.Fintype.Perm

namespace StrictNCategorySanity

open CategoryTheory

/-- The natural numbers as a strict 3-category with one object, one 1-cell, one 2-cell and the
3-cells `ℕ`, all three compositions being addition (the triple delooping of the commutative
monoid `ℕ`): `s_j = t_j = 0` for `j < 3`, and `∗_j` is `+` for `j < 3`. A cell `k ≠ 0` is a
genuine 3-cell, so this is not a strict 2-category; interchange holds because `+` commutes.
Catalogue: ht-def-strict-3-category. -/
def deloopNat : StrictNCategory 3 ℕ where
  src j a := if j < 3 then 0 else a
  tgt j a := if j < 3 then 0 else a
  comp j a b := if j < 3 then a + b else a
  src_of_le j a h := if_neg (by omega)
  tgt_of_le j a h := if_neg (by omega)
  bdry_low i j a h := by split_ifs <;> omega
  bdry_high i j a h := by split_ifs <;> omega
  bdry_comp j a b h := by split_ifs at h ⊢ <;> omega
  bdry_comp_high i j a b h h' := by split_ifs at h' ⊢ <;> omega
  id_comp j a := by split_ifs <;> omega
  comp_id j a := by split_ifs <;> omega
  assoc j a b c h h' := by split_ifs at h h' ⊢ <;> omega
  interchange i j a b c d h h₁ h₂ h₃ := by split_ifs at h₁ h₂ h₃ ⊢ <;> omega

/-- Doubling `k ↦ 2k` is a strict 3-functor `deloopNat → deloopNat` (a monoid endomorphism of `ℕ`
preserves all three compositions).
Catalogue: ht-def-strict-3-category. -/
def doubleFunctor : StrictNFunctor deloopNat deloopNat where
  toFun k := 2 * k
  map_src j a := by simp only [deloopNat]; split_ifs <;> omega
  map_tgt j a := by simp only [deloopNat]; split_ifs <;> omega
  map_comp j a b _ := by simp only [deloopNat]; split_ifs <;> omega

/-- `deloopNat` as an object of the category of strict 3-categories.
Catalogue: ht-def-strict-3-category. -/
def deloopNatCat : StrictNCat.{0} 3 := ⟨ℕ, deloopNat⟩

/-- `deloopNat` has a genuine 3-cell, `1`, whose 2-source is `0`; and `1 ∗₀ 1 = 2`.
Catches a strict `n`-category forcing `s_j = id` already for `j ≥ n - 1` (then `deloopNat`
could not be built), and a composition recording only boundaries.
Catalogue: ht-def-strict-3-category. -/
theorem deloopNat_test :
    deloopNat.src 2 1 = 0 ∧ deloopNat.src 3 1 = 1 ∧ deloopNat.comp 0 1 1 = 2 := by
  decide

/-- Characterisation: every cell of a strict 3-category is a 3-cell, i.e. `s_3 a = t_3 a = a`.
Catches the off-by-one `n < j` in `src_of_le`/`tgt_of_le` (which allows non-identity 4-cells).
Catalogue: ht-def-strict-3-category. -/
theorem src_three_eq_self {C : Type*} (S : StrictNCategory 3 C) (a : C) :
    S.src 3 a = a ∧ S.tgt 3 a = a :=
  ⟨S.src_of_le 3 a le_rfl, S.tgt_of_le 3 a le_rfl⟩

/-- Degenerate case: a strict 0-category is a set — every source and target is the identity, and
`a ∗_j a = a`. Catches the off-by-one `n < j` in `src_of_le` (then `s_0` need not be trivial).
Catalogue: ht-def-strict-3-category. -/
theorem zero_trivial {C : Type*} (S : StrictNCategory 0 C) (j : ℕ) (a : C) :
    S.src j a = a ∧ S.tgt j a = a ∧ S.comp j a a = a := by
  have h := S.id_comp j a
  rw [S.src_of_le j a (Nat.zero_le j)] at h
  exact ⟨S.src_of_le j a (Nat.zero_le j), S.tgt_of_le j a (Nat.zero_le j), h⟩

/-- Test (a strict 1-category is a strict 3-category): the indiscrete category on `X`, with
cells the pairs `(x, y)` (an arrow `x → y`) and diagrammatic composition
`(x, y) ∗₀ (y, z) = (x, z)`, is a strict 3-category. Catches the applicative composition order
(`s_j (a ∗_j b) = s_j b`), under which this composite has the wrong source.
Catalogue: ht-def-strict-3-category. -/
theorem exists_indiscrete (X : Type*) : ∃ S : StrictNCategory 3 (X × X),
    ∀ x y z : X, S.comp 0 (x, y) (y, z) = (x, z) ∧ S.src 0 (x, y) = (x, x) ∧
      S.tgt 0 (x, y) = (y, y) := by
  refine ⟨{
    src := fun j p => if j = 0 then (p.1, p.1) else p
    tgt := fun j p => if j = 0 then (p.2, p.2) else p
    comp := fun j p q => if j = 0 then (p.1, q.2) else p
    src_of_le := fun j a h => if_neg (by omega)
    tgt_of_le := fun j a h => if_neg (by omega)
    bdry_low := fun i j a h => by split_ifs <;> simp_all
    bdry_high := fun i j a h => by split_ifs <;> simp_all
    bdry_comp := fun j a b h => by split_ifs at h ⊢ <;> simp_all
    bdry_comp_high := fun i j a b h h' => by split_ifs <;> simp_all
    id_comp := fun j a => by split_ifs <;> simp_all
    comp_id := fun j a => by split_ifs <;> simp_all
    assoc := fun j a b c h h' => by split_ifs <;> simp_all
    interchange := fun i j a b c d h _ _ _ => by split_ifs <;> simp_all },
    fun x y z => ?_⟩
  simp

/-- Non-instance (Eckmann–Hilton): a non-commutative group `S₃` cannot be the 3-cells of a strict
3-category with one object, one 1-cell and one 2-cell whose compositions `∗₀, ∗₁` are both its
multiplication — interchange forces `στ = τσ`. Catches a definition without the interchange law.
Catalogue: ht-def-strict-3-category. -/
theorem not_deloop_perm (S : StrictNCategory 3 (Equiv.Perm (Fin 3)))
    (hs : ∀ j a, j < 2 → S.src j a = 1) (ht : ∀ j a, j < 2 → S.tgt j a = 1)
    (hc : ∀ j a b, j < 2 → S.comp j a b = a * b) : False := by
  have h := S.interchange 0 1 1 (Equiv.swap 0 1) (Equiv.swap 1 2) 1 zero_lt_one
    (by rw [ht, hs] <;> omega) (by rw [ht, hs] <;> omega) (by rw [ht, hs] <;> omega)
  simp only [fun a b => hc 0 a b (by omega), fun a b => hc 1 a b (by omega), one_mul,
    mul_one] at h
  exact absurd h (by decide)

/-- Non-instance: squaring `k ↦ k²` is not a strict 3-functor `deloopNat → deloopNat` although it
preserves every source and target (`0² = 0`): `(1 + 1)² ≠ 1² + 1²`. Catches a strict functor that
is only required to preserve boundaries (no `map_comp`).
Catalogue: ht-def-strict-3-category. -/
theorem not_sq_functor (F : StrictNFunctor deloopNat deloopNat)
    (hF : ∀ k, F.toFun k = k ^ 2) : False := by
  have h := F.map_comp 0 1 1 (by decide)
  simp only [hF] at h
  exact absurd h (by decide)

/-- Characterisation: composition in `StrictNCat 3` is composition of cell maps in diagrammatic
order, and the identity is the identity map. Catches a category whose morphisms run backwards
(`X ⟶ Y` a strict functor `Y → X`).
Catalogue: ht-def-strict-3-category. -/
theorem comp_toFun {X Y Z : StrictNCat.{0} 3} (F : X ⟶ Y) (G : Y ⟶ Z) (a : X.carrier) :
    (F ≫ G).toFun a = G.toFun (F.toFun a) ∧ (𝟙 X : X ⟶ X).toFun a = a :=
  ⟨rfl, rfl⟩

/-- Doubling, as an endomorphism of `deloopNatCat` in the category `StrictNCat 3`.
Catalogue: ht-def-strict-3-category. -/
def doubleHom : deloopNatCat ⟶ deloopNatCat := doubleFunctor

/-- In `StrictNCat 3`, doubling composed with doubling sends the 3-cell `1` to `4`, and
the structure of `deloopNatCat` is `deloopNat`.
Catalogue: ht-def-strict-3-category. -/
theorem double_comp_double :
    @Eq ℕ ((doubleHom ≫ doubleHom).toFun (1 : ℕ)) 4 ∧
      @Eq ℕ (deloopNatCat.str.src 3 (5 : ℕ)) 5 :=
  ⟨rfl, rfl⟩

/-- Existence of a genuine 3-cell: some strict 3-category on `ℕ` has a cell that is not fixed by
the 2-source. Catches a strict `n`-category that forces `s_j = id` already for `j ≥ n - 1`.
Catalogue: qt-def-strict-n-category. -/
theorem exists_genuine_three_cell : ∃ (S : StrictNCategory 3 ℕ) (a : ℕ), S.src 2 a ≠ a :=
  ⟨deloopNat, 1, by decide⟩

/-- Non-instance over the definitions alone: on any strict 3-category on `ℕ` whose sources and
targets below dimension 3 are `0` and whose compositions below dimension 3 are addition,
squaring `k ↦ k²` (which preserves every source and target) is not a strict 3-functor, since
`(1 + 1)² ≠ 1² + 1²`. Catches a strict functor required to preserve boundaries only.
Catalogue: qt-def-strict-n-category. -/
theorem not_sq_functor_of_add (S : StrictNCategory 3 ℕ)
    (hs : ∀ j a, j < 3 → S.src j a = 0) (ht : ∀ j a, j < 3 → S.tgt j a = 0)
    (hc : ∀ j a b, j < 3 → S.comp j a b = a + b) (F : StrictNFunctor S S)
    (hF : ∀ k, F.toFun k = k ^ 2) : False := by
  have hc0 : ∀ a b, S.comp 0 a b = a + b := fun a b => hc 0 a b (by omega)
  have h := F.map_comp 0 1 1 (by rw [ht 0 1 (by omega), hs 0 1 (by omega)])
  simp only [hF, hc0] at h
  exact absurd h (by decide)

/-- Characterisation: every cell of an object of `StrictNCat 3` is a 3-cell, fixed by `s_3` and
`t_3`. Catches a bundled strict `n`-category whose structure has the wrong dimension.
Catalogue: qt-def-strict-n-category. -/
theorem strictNCat_src_three (X : StrictNCat.{0} 3) (a : X.carrier) :
    X.str.src 3 a = a ∧ X.str.tgt 3 a = a :=
  ⟨X.str.src_of_le 3 a le_rfl, X.str.tgt_of_le 3 a le_rfl⟩

/-- Characterisation: for endomorphisms `F`, `G` of an object of `StrictNCat 3`, the composite
`F ≫ G` acts on cells as `F` first and `G` second. Catches a category of strict 3-categories
whose morphisms run backwards (the opposite category), where `F ≫ G` acts as `G` first.
Catalogue: qt-def-strict-n-category. -/
theorem comp_toFun_endo (X : StrictNCat.{0} 3) (F G : X ⟶ X) (a : X.carrier) :
    (F ≫ G).toFun a = G.toFun (F.toFun a) :=
  rfl

universe u

/-- Characterisation: in any strict `n`-category the `0`-source of the `1`-source of a cell is
its `0`-source (a lower boundary absorbs a higher one). Catches a strict `n`-category without
`bdry_low`.
Catalogue: qt-def-strict-n-category. -/
theorem src_zero_src_one {n : ℕ} {C : Type u} (S : CategoryTheory.StrictNCategory n C) (a : C) :
    S.src 0 (S.src 1 a) = S.src 0 a :=
  (S.bdry_low 0 1 a Nat.zero_lt_one).1

/-- Characterisation: in any strict `n`-category the `1`-source of a `0`-composite is the
`0`-composite of the `1`-sources. Catches a strict `n`-category without `bdry_comp_high`.
Catalogue: qt-def-strict-n-category. -/
theorem src_one_comp_zero {n : ℕ} {C : Type u} (S : CategoryTheory.StrictNCategory n C) (a b : C)
    (h : S.tgt 0 a = S.src 0 b) :
    S.src 1 (S.comp 0 a b) = S.comp 0 (S.src 1 a) (S.src 1 b) :=
  (S.bdry_comp_high 1 0 a b Nat.zero_lt_one h).1

/-- Derived fact: the `0`-source of a `1`-composite is the `0`-source of its first factor (a
vertical composite of `2`-cells lies over the same object). Catches a strict `n`-category
without `bdry_low`, where the `0`-source of a cell is not read off its `1`-source.
Catalogue: qt-def-strict-n-category. -/
theorem src_zero_comp_one {n : ℕ} {C : Type u} (S : CategoryTheory.StrictNCategory n C) (a b : C)
    (h : S.tgt 1 a = S.src 1 b) : S.src 0 (S.comp 1 a b) = S.src 0 a := by
  rw [← (S.bdry_low 0 1 (S.comp 1 a b) Nat.zero_lt_one).1, (S.bdry_comp 1 a b h).1]
  exact (S.bdry_low 0 1 a Nat.zero_lt_one).1

/-- Derived fact: the cells fixed by `s_1` (the cells of dimension at most `1`) are closed under
`∗₀`. Catches a strict `n`-category without `bdry_comp_high`, where the composite of two
`1`-cells may be a genuine `2`-cell.
Catalogue: qt-def-strict-n-category. -/
theorem src_one_comp_zero_eq_self {n : ℕ} {C : Type u} (S : CategoryTheory.StrictNCategory n C)
    (a b : C) (h : S.tgt 0 a = S.src 0 b) (ha : S.src 1 a = a) (hb : S.src 1 b = b) :
    S.src 1 (S.comp 0 a b) = S.comp 0 a b := by
  rw [(S.bdry_comp_high 1 0 a b Nat.zero_lt_one h).1, ha, hb]

/-- Derived fact: in a strict 3-category the composition `∗₃` is trivial, a `3`-composable pair
being one cell twice, with that cell as composite. Catches the off-by-one `n < j` in
`src_of_le` and `tgt_of_le`, which leaves room for `4`-cells composed along `3`-cells.
Catalogue: qt-def-strict-n-category. -/
theorem comp_three_eq {C : Type u} (S : CategoryTheory.StrictNCategory 3 C) (a b : C)
    (h : S.tgt 3 a = S.src 3 b) : a = b ∧ S.comp 3 a b = a :=
  StrictNCatAgreement.comp_of_le S 3 le_rfl a b h

/-- Two strict functors with the same map on cells are equal. -/
theorem strictNFunctor_ext {n : ℕ} {X Y : StrictNCat.{0} n} {F G : X ⟶ Y}
    (h : ∀ a, F.toFun a = G.toFun a) : F = G := by
  obtain ⟨f, _, _, _⟩ := F
  obtain ⟨g, _, _, _⟩ := G
  obtain rfl : f = g := funext h
  rfl

/-- The strict 0-category with a single cell. -/
def pointZero : StrictNCat.{0} 0 where
  carrier := Unit
  str :=
    { src := fun _ a => a
      tgt := fun _ a => a
      comp := fun _ a _ => a
      src_of_le := fun _ _ _ => rfl
      tgt_of_le := fun _ _ _ => rfl
      bdry_low := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
      bdry_high := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
      bdry_comp := fun _ _ _ h => ⟨rfl, h⟩
      bdry_comp_high := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
      id_comp := fun _ _ => rfl
      comp_id := fun _ _ => rfl
      assoc := fun _ _ _ _ _ _ => rfl
      interchange := fun _ _ _ _ _ _ _ _ _ _ => rfl }

/-- A cell of a strict 0-category, as a morphism from the strict 0-category with one cell. -/
def cellZero (X : StrictNCat.{0} 0) (a : X.carrier) : pointZero ⟶ X where
  toFun _ := a
  map_src j _ := (X.str.src_of_le j a (Nat.zero_le j)).symm
  map_tgt j _ := (X.str.tgt_of_le j a (Nat.zero_le j)).symm
  map_comp j _ _ _ := by
    have h := X.str.id_comp j a
    rw [X.str.src_of_le j a (Nat.zero_le j)] at h
    exact h.symm

/-- Characterisation (the objects of `Cat_0` are sets, its morphisms all maps): the category
`StrictNCat 0` is well-pointed, that is, two parallel morphisms that agree after every morphism
out of an object with at most one cell are equal. Catches a bundle whose structure has the wrong
dimension: strict 1-categories are not well-pointed, a strict functor out of the one-cell
category seeing objects only.
Catalogue: qt-def-strict-n-category. -/
theorem strictNCat_zero_wellPointed (X Y : StrictNCat.{0} 0) (f g : X ⟶ Y)
    (h : ∀ T : StrictNCat.{0} 0, Subsingleton T.carrier → ∀ p : T ⟶ X, p ≫ f = p ≫ g) :
    f = g :=
  strictNFunctor_ext fun a =>
    congrArg (fun q : pointZero ⟶ Y => q.toFun ())
      (h pointZero (inferInstanceAs (Subsingleton Unit)) (cellZero X a))

/-- Characterisation (identity cells): in any strict `n`-category a cell is fixed by `s_j`
exactly when it is fixed by `t_j`. Catches a strict `n`-category without `bdry_high`, where a
source need not be its own target.
Catalogue: qt-def-strict-n-category. -/
theorem src_eq_self_iff_tgt_eq_self {n : ℕ} {C : Type u} (S : StrictNCategory n C) (j : ℕ)
    (a : C) : S.src j a = a ↔ S.tgt j a = a := by
  constructor
  · intro h
    have h' := (S.bdry_high j j a le_rfl).2.1
    rwa [h] at h'
  · intro h
    have h' := (S.bdry_high j j a le_rfl).2.2.1
    rwa [h] at h'

/-- Degenerate case (`Cat_0` is `Set`): strict 0-categories with strict functors form a category
equivalent to the category of types, by an equivalence sending a strict 0-category to its type
of cells.
Catalogue: qt-def-strict-n-category. -/
theorem exists_zero_equivalence_type :
    ∃ e : StrictNCat.{u} 0 ≌ Type u, ∀ X : StrictNCat.{u} 0, e.functor.obj X = X.carrier :=
  ⟨StrictNCatAgreement.zeroEquivalence, StrictNCatAgreement.zeroEquivalence_functor_obj⟩

/-- Agreement at `n = 1` (a strict 1-category is a small category): strict 1-categories with
strict functors form a category equivalent to `Cat`, by an equivalence sending a strict
1-category to a category whose objects are its cells fixed by `s_0`. The equivalence is built
from units, both unit laws and associativity of `∗₀`.
Catalogue: qt-def-strict-n-category. -/
theorem exists_one_equivalence_cat :
    ∃ e : StrictNCat.{u} 1 ≌ Cat.{u, u}, ∀ X : StrictNCat.{u} 1,
      Nonempty ((e.functor.obj X : Type u) ≃ {a : X.carrier // X.str.src 0 a = a}) :=
  have := StrictNCatAgreement.toCat_isEquivalence.{u}
  ⟨StrictNCatAgreement.toCat.asEquivalence, fun _ => ⟨Equiv.refl _⟩⟩

/-- The input of the recursion on `n`: the category of strict `n`-categories has finite
products, the product of two objects having the pairs of cells as its cells.
Catalogue: qt-def-strict-n-category. -/
theorem exists_binaryFan_isLimit (n : ℕ) (X Y : StrictNCat.{u} n) :
    Limits.HasFiniteProducts (StrictNCat.{u} n) ∧ ∃ c : Limits.BinaryFan X Y,
      Nonempty (Limits.IsLimit c) ∧ c.pt.carrier = (X.carrier × Y.carrier) :=
  ⟨StrictNCatAgreement.hasFiniteProducts, StrictNCatAgreement.prodFan X Y,
    ⟨StrictNCatAgreement.prodFanIsLimit X Y⟩, rfl⟩

/-- A monoid `M` as a strict 2-category with one object, the `1`-cells `M` and exactly one
`2`-cell between any two `1`-cells: the cell `(u, v)` is the `2`-cell `u ⇒ v`, horizontal
composition `∗₀` multiplies componentwise and vertical composition `∗₁` sends `(u, v)`, `(v, w)`
to `(u, w)`.
Catalogue: qt-def-strict-n-category. -/
def pairDeloop (M : Type*) [Monoid M] : StrictNCategory 2 (M × M) where
  src j p := if j = 0 then (1, 1) else if j = 1 then (p.1, p.1) else p
  tgt j p := if j = 0 then (1, 1) else if j = 1 then (p.2, p.2) else p
  comp j p q := if j = 0 then (p.1 * q.1, p.2 * q.2) else if j = 1 then (p.1, q.2) else p
  src_of_le j p h := by
    rcases j with _ | _ | j
    · omega
    · omega
    · rfl
  tgt_of_le j p h := by
    rcases j with _ | _ | j
    · omega
    · omega
    · rfl
  bdry_low i j p h := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | omega | exact ⟨rfl, rfl, rfl, rfl⟩
  bdry_high i j p h := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | omega | exact ⟨rfl, rfl, rfl, rfl⟩
  bdry_comp j p q h := by
    rcases j with _ | _ | j
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, h⟩
  bdry_comp_high i j p q h h' := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | omega | exact ⟨rfl, rfl⟩
  id_comp j p := by
    rcases j with _ | _ | j
    · exact Prod.ext (one_mul p.1) (one_mul p.2)
    · rfl
    · rfl
  comp_id j p := by
    rcases j with _ | _ | j
    · exact Prod.ext (mul_one p.1) (mul_one p.2)
    · rfl
    · rfl
  assoc j p q r h h' := by
    rcases j with _ | _ | j
    · exact Prod.ext (mul_assoc p.1 q.1 r.1) (mul_assoc p.2 q.2 r.2)
    · rfl
    · rfl
  interchange i j p q r s h h₁ h₂ h₃ := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | omega | rfl

/-- Test (horizontal and vertical composition that differ and do not commute): every monoid
`M` carries the strict 2-category structure on `M × M` in which `∗₀` multiplies componentwise,
`(u, v) ∗₁ (v', w) = (u, w)`, the `1`-source and `1`-target of `(u, v)` are `(u, u)` and
`(v, v)`, and the only object is `(1, 1)`. Catches an interchange law with two factors of one
side transposed, which these composites satisfy for commutative `M` only.
Catalogue: qt-def-strict-n-category. -/
theorem exists_pairDeloop (M : Type) [Monoid M] : ∃ S : StrictNCategory 2 (M × M),
    (∀ p q : M × M, S.comp 0 p q = (p.1 * q.1, p.2 * q.2)) ∧
      (∀ p q : M × M, S.comp 1 p q = (p.1, q.2)) ∧
        ∀ p : M × M, S.src 1 p = (p.1, p.1) ∧ S.tgt 1 p = (p.2, p.2) ∧ S.src 0 p = (1, 1) ∧
          S.tgt 0 p = (1, 1) :=
  ⟨pairDeloop M, fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Value: in the strict 2-category of the permutations of three points, the horizontal
composite of the `2`-cells `1 ⇒ (0 1)` and `1 ⇒ (1 2)` is `1 ⇒ (0 1)(1 2)`, and not
`1 ⇒ (1 2)(0 1)`.
Catalogue: qt-def-strict-n-category. -/
theorem pairDeloop_comp_zero :
    (pairDeloop (Equiv.Perm (Fin 3))).comp 0 (1, Equiv.swap 0 1) (1, Equiv.swap 1 2) =
        (1, Equiv.swap 0 1 * Equiv.swap 1 2) ∧
      (pairDeloop (Equiv.Perm (Fin 3))).comp 0 (1, Equiv.swap 0 1) (1, Equiv.swap 1 2) ≠
        (1, Equiv.swap 1 2 * Equiv.swap 0 1) := by
  decide

end StrictNCategorySanity
