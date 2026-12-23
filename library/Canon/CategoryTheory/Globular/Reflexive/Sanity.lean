import Canon.CategoryTheory.Globular.Reflexive
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring.RingNF

universe u

namespace CategoryTheory

namespace ReflexiveGlobularSet

/-- Cells of the pair model, `X` in dimension `0` and `X × X` above. -/
def pairCell (X : Type u) : ℕ → Type u
  | 0 => X
  | _ + 1 => X × X

/-- Source in the pair model, the first projection in dimension `0`, identity above. -/
def pairSrc (X : Type u) : (j : ℕ) → pairCell X (j + 1) → pairCell X j
  | 0, p => p.1
  | _ + 1, p => p

/-- Target in the pair model, the second projection in dimension `0`, identity above. -/
def pairTgt (X : Type u) : (j : ℕ) → pairCell X (j + 1) → pairCell X j
  | 0, p => p.2
  | _ + 1, p => p

/-- Identities in the pair model, `a ↦ (a, a)` in dimension `0`, identity above. -/
def pairIdent (X : Type u) : (j : ℕ) → pairCell X j → pairCell X (j + 1)
  | 0, a => (a, a)
  | _ + 1, p => p

/-- The pair model on `X` (the codiscrete category on `X` as a reflexive globular set). -/
def pairModel (X : Type u) : ReflexiveGlobularSet.{u} where
  cell := pairCell X
  src {j} := pairSrc X j
  tgt {j} := pairTgt X j
  ident {j} := pairIdent X j
  src_ident {j} _ := by cases j <;> rfl
  tgt_ident {j} _ := by cases j <;> rfl
  src_src {j} _ := by cases j <;> rfl
  tgt_tgt {j} _ := by cases j <;> rfl

/-- The pair model on `ℕ`: a reflexive globular set with `1`-cells `(a, b) : a → b` whose source
and target differ. Constructing it catches a wrong globular identity (`s s = t t` in place of
`s s = s t`), which the pair model violates at the `2`-cell `(0, 1)`.
Catalogue: qt-def-reflexive-globular-set. -/
def pairNat : ReflexiveGlobularSet.{0} := pairModel ℕ

/-- The pair model is not degenerate: the `1`-cell `(0, 1)` has source `0` and target `1`, and its
`2`-dimensional identity has the `0`-dimensional boundary `0 → 1` through both faces. Catches a
globular identity `s s = t t` (there `s (s x) = 0 ≠ 1 = t (t x)` for `x = 1_{(0,1)}`).
Catalogue: qt-def-reflexive-globular-set. -/
theorem pairNat_boundary :
    pairNat.src (j := 0) ((0, 1) : ℕ × ℕ) = (0 : ℕ) ∧
      pairNat.tgt (j := 0) ((0, 1) : ℕ × ℕ) = (1 : ℕ) ∧
      pairNat.src (pairNat.src (pairNat.ident (j := 1) ((0, 1) : ℕ × ℕ))) =
        pairNat.src (pairNat.tgt (pairNat.ident (j := 1) ((0, 1) : ℕ × ℕ))) :=
  ⟨rfl, rfl, pairNat.src_src _⟩

/-- An identity cell is a loop: `s 1_a = t 1_a`. Catches a definition that asks only `s 1_a = a`
(dropping `t 1_a = a`), under which `1_a` may be a non-loop arrow `a → b`.
Catalogue: qt-def-reflexive-globular-set. -/
theorem src_ident_eq_tgt_ident (G : ReflexiveGlobularSet.{u}) {j : ℕ} (a : G.cell j) :
    G.src (G.ident a) = G.tgt (G.ident a) := by
  rw [G.src_ident, G.tgt_ident]

/-- Identities are injective (`a` is recovered as the target of `1_a`). Catches a definition
with no relation between `ident` and the boundary maps.
Catalogue: qt-def-reflexive-globular-set. -/
theorem ident_injective (G : ReflexiveGlobularSet.{u}) (j : ℕ) :
    Function.Injective (G.ident (j := j)) := fun a b h => by
  rw [← G.tgt_ident a, ← G.tgt_ident b, h]

/-- The `0`-source of a `3`-cell does not depend on the faces taken: `s s s x = s t t x`, which
needs both globular identities. Catches dropping `t s = t t` and replacing `s s = s t` by
`s s = t t`.
Catalogue: qt-def-reflexive-globular-set. -/
theorem src_src_src_eq_src_tgt_tgt (G : ReflexiveGlobularSet.{u}) {j : ℕ}
    (x : G.cell (j + 3)) : G.src (G.src (G.src x)) = G.src (G.tgt (G.tgt x)) := by
  rw [G.src_src (G.src x), G.tgt_tgt x]

/-- Dually `t t t x = t s s x`, again through both globular identities. Catches dropping `t s = t t`
or replacing `s s = s t` by `s s = t t`.
Catalogue: qt-def-reflexive-globular-set. -/
theorem tgt_tgt_tgt_eq_tgt_src_src (G : ReflexiveGlobularSet.{u}) {j : ℕ}
    (x : G.cell (j + 3)) : G.tgt (G.tgt (G.tgt x)) = G.tgt (G.src (G.src x)) := by
  rw [← G.tgt_tgt (G.tgt x), G.src_src x]

/-- In the pair model on `ℕ`, the iterated identities on the `0`-cell `3` are `3` in
dimension `0` and the identity arrow `(3, 3)` in dimensions `1` and `2` (a junk or default cell
would be `(0, 0)`, and an arbitrary chosen cell is not computable). Catches `1_{i+1}` taken to be
some cell of dimension `i + 1` rather than `1_{1_i}`.
Catalogue: qt-def-reflexive-globular-set. -/
theorem unitCell_pairNat :
    pairNat.unitCell (3 : ℕ) 0 = (3 : ℕ) ∧ pairNat.unitCell (3 : ℕ) 1 = ((3, 3) : ℕ × ℕ) ∧
      pairNat.unitCell (3 : ℕ) 2 = ((3, 3) : ℕ × ℕ) :=
  ⟨rfl, rfl, rfl⟩

/-- `1_{i+1}` is a loop on `1_i`: `s 1_{i+1} = t 1_{i+1} = 1_i`, in any reflexive globular set.
Catches an iterated identity that is not the identity on the previous one.
Catalogue: qt-def-reflexive-globular-set. -/
theorem src_unitCell_succ (G : ReflexiveGlobularSet.{u}) (e : G.cell 0) (i : ℕ) :
    G.src (G.unitCell e (i + 1)) = G.unitCell e i ∧
      G.tgt (G.unitCell e (i + 1)) = G.unitCell e i :=
  ⟨G.src_ident _, G.tgt_ident _⟩

/-- The iterated identities determine the base point: `e ↦ 1_i(e)` is injective in every
dimension. Catches an iterated identity that forgets `e` (a fixed or chosen cell).
Catalogue: qt-def-reflexive-globular-set. -/
theorem unitCell_injective (G : ReflexiveGlobularSet.{u}) (i : ℕ) :
    Function.Injective (fun e => G.unitCell e i) := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih => exact fun a b h => ih (ident_injective G i h)

/-- Some reflexive globular set has a `1`-cell whose source and target differ (the arrow
`(0, 1) : 0 → 1` of the pair model on `ℕ`). Catches a globular identity `s s = t t` in place of
`s s = s t`: with `s 1_a = t 1_a = a` it forces `s = t` in every dimension, so every cell is a loop.
Catalogue: qt-def-reflexive-globular-set. -/
theorem exists_src_ne_tgt :
    ∃ (G : ReflexiveGlobularSet.{0}) (a : G.cell 1), G.src a ≠ G.tgt a :=
  ⟨pairNat, ((0, 1) : ℕ × ℕ), fun h => Nat.zero_ne_one h⟩

/-- The two faces of a `2`-cell are parallel: `s s x = s t x` and `t s x = t t x`. Catches dropping
the globular identity `t s = t t` (a `2`-cell from `1_a` to an arrow `a → b` with `b ≠ a`).
Catalogue: qt-def-reflexive-globular-set. -/
theorem src_tgt_parallel (G : ReflexiveGlobularSet.{u}) {j : ℕ} (a : G.cell (j + 2)) :
    G.src (G.src a) = G.src (G.tgt a) ∧ G.tgt (G.src a) = G.tgt (G.tgt a) :=
  ⟨G.src_src a, G.tgt_tgt a⟩

universe v

/-- Cells of a category, the objects in dimension `0` and the arrows above. -/
def catCell (C : Type u) [Category.{v} C] : ℕ → Type (max u v)
  | 0 => ULift.{v} C
  | _ + 1 => Σ X Y : C, X ⟶ Y

/-- A category as a reflexive globular set, with only identities above dimension `1`. -/
def catModel (C : Type u) [Category.{v} C] : ReflexiveGlobularSet.{max u v} where
  cell := catCell C
  src {j} := match j with
    | 0 => fun a => ⟨a.1⟩
    | _ + 1 => id
  tgt {j} := match j with
    | 0 => fun a => ⟨a.2.1⟩
    | _ + 1 => id
  ident {j} := match j with
    | 0 => fun X => ⟨X.down, X.down, 𝟙 X.down⟩
    | _ + 1 => id
  src_ident {j} _ := by cases j <;> rfl
  tgt_ident {j} _ := by cases j <;> rfl
  src_src {j} _ := by cases j <;> rfl
  tgt_tgt {j} _ := by cases j <;> rfl

/-- The category of types is a reflexive globular set with an arrow `Bool ⟶ ℕ` from `Bool` to
`ℕ`, different objects. -/
theorem catModel_type :
    (catModel Type).src (j := 0)
        (⟨Bool, ℕ, TypeCat.ofHom fun b => cond b 1 0⟩ : Σ X Y : Type, X ⟶ Y) =
        (⟨Bool⟩ : ULift Type) ∧
      (catModel Type).tgt (j := 0)
        (⟨Bool, ℕ, TypeCat.ofHom fun b => cond b 1 0⟩ : Σ X Y : Type, X ⟶ Y) =
        (⟨ℕ⟩ : ULift Type) :=
  ⟨rfl, rfl⟩


/-- A graph in which every arrow raises a height by one has no loops, so it is not the graph of
`0`-cells and `1`-cells of a reflexive globular set with a `0`-cell: an identity `1`-cell would
be a loop. -/
theorem not_exists_tgt_eq_src_add_one :
    ¬ ∃ (G : ReflexiveGlobularSet.{0}) (f : G.cell 0 → ℤ),
      Nonempty (G.cell 0) ∧ ∀ a : G.cell 1, f (G.tgt a) = f (G.src a) + 1 := by
  rintro ⟨G, f, ⟨x⟩, h⟩
  have hx := h (G.ident x)
  rw [G.src_ident, G.tgt_ident] at hx
  omega

/-- In the pair model on `ℕ`, the iterated identity on `e` is the loop `(e, e)` in every positive
dimension. -/
theorem unitCell_pairNat_succ (e i : ℕ) :
    pairNat.unitCell e (i + 1) = ((e, e) : ℕ × ℕ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change pairNat.ident (pairNat.unitCell e (i + 1)) = _
    rw [ih]
    rfl

/-- In the pair model on `ℕ`, the arrow `(0, 1)`, which is not a loop, is not an iterated identity
in any dimension. -/
theorem unitCell_pairNat_ne (e i : ℕ) : pairNat.unitCell e (i + 1) ≠ ((0, 1) : ℕ × ℕ) := by
  rw [unitCell_pairNat_succ]
  intro h
  have h1 : e = 0 := congrArg (fun p : ℕ × ℕ => p.1) h
  have h2 : e = 1 := congrArg (fun p : ℕ × ℕ => p.2) h
  omega

/-- In a category the iterated identity on an object `X` is the identity arrow of `X` in every
positive dimension. -/
theorem unitCell_catModel_succ (C : Type u) [Category.{v} C] (X : C) (i : ℕ) :
    (catModel C).unitCell ⟨X⟩ (i + 1) = (⟨X, X, 𝟙 X⟩ : Σ X Y : C, X ⟶ Y) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (catModel C).ident ((catModel C).unitCell ⟨X⟩ (i + 1)) = _
    rw [ih]
    rfl

/-- A `2`-cell out of an identity ends at a loop on the same cell: if the source of `x` is the
identity on `a`, then the target of `x` has source `a` and target `a`. So no cell joins the
identity on `a` to an arrow that leaves `a` for, or reaches `a` from, another cell. -/
theorem src_tgt_eq_of_src_eq_ident (G : ReflexiveGlobularSet.{u}) {j : ℕ} (a : G.cell j)
    (x : G.cell (j + 2)) (h : G.src x = G.ident a) :
    G.src (G.tgt x) = a ∧ G.tgt (G.tgt x) = a := by
  rw [← G.src_src, ← G.tgt_tgt, h]
  exact ⟨G.src_ident a, G.tgt_ident a⟩

end ReflexiveGlobularSet

end CategoryTheory
