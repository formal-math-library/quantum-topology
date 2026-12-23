/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.RowTree
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.LayerSegments

/-!
# Slits in cells between sides from the bottom to the top

When every gap of a row is cut by a side from the bottom to the top, every slit is in a cell of its
own between two of these sides, with four triangles.  The vector of such a part of a row is the
composite of those of its cells.

## Main definitions

* `FieldTheoryResults.CouponRows.Cell`: the labels and states of a cell, with the side after it.
* `FieldTheoryResults.CouponRows.cellVector`, `FieldTheoryResults.CouponRows.cellsVector`: the vectors.
* `FieldTheoryResults.CouponRows.endSide`: the last side.

## Main results

* `FieldTheoryResults.CouponRows.cellsVector_append`: two parts.
* `FieldTheoryResults.CouponRows.cellsVector_endTo`: a part up to a given side.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.SurgeryHQFT

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

/-- The labels and the states of the cell of a slit, and the side after it. -/
structure Cell (J I₀ : Type*) where
  /-- The side from the left end to the top. -/
  upLeft : J
  /-- The side from the bottom to the left end. -/
  downLeft : J
  /-- The side from the right end to the top. -/
  upRight : J
  /-- The side from the bottom to the right end. -/
  cut : J
  /-- The side from the bottom to the top after the slit. -/
  side : J
  /-- The states at the left, above, below and at the right of the slit. -/
  state : Fin 4 → I₀

section Labels

variable {J I₀ : Type*}

/-- A cell is five labels and four states. -/
def cellEquiv : J × J × J × J × J × (Fin 4 → I₀) ≃ Cell J I₀ where
  toFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  invFun x := (x.upLeft, x.downLeft, x.upRight, x.cut, x.side, x.state)
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype J] [Fintype I₀] : Fintype (Cell J I₀) :=
  Fintype.ofEquiv _ cellEquiv

/-- The side after the last of some cells that begin at `v`. -/
def endSide (v : J) : List (Cell J I₀) → J
  | [] => v
  | y :: l => endSide y.side l

theorem endSide_append : ∀ (v : J) (l l' : List (Cell J I₀)),
    endSide v (l ++ l') = endSide (endSide v l) l'
  | _, [], _ => rfl
  | _, y :: l, l' => endSide_append y.side l l'

end Labels

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] {G : Type w}
  [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

/-- **The vector of a cell**: from the side before the slit into the side after it and the induced
object of the slit. -/
def cellVector (t : G × J × J) (v : J) (y : Cell J I₀) : S v ⟶ S y.side ⊗ cutObj S S' R t :=
  (vec012 S S' D B B' y.upLeft v y.downLeft (y.state 0) ≫
      (node (vec012 S S' D B B' y.upRight y.upLeft t.2.1 (y.state 1))
          (vec102 S S' D B B' y.upRight y.side y.cut (y.state 3)) (𝟙 (S t.2.1)) ⊗ₘ
        vec021 S S' D B B' t.2.2 y.cut y.downLeft (y.state 2))) ⊗≫
    𝟙 (S y.side ⊗ cutBlock S S' t.2.1 t.2.2 y.cut) ≫
      S y.side ◁ cutIota S S' D hR hS t y.cut

/-- **The vector of a part of a row in cells**, zero unless there is one cell for every slit. -/
def cellsVector : ∀ (ts : List (G × J × J)) (v : J) (_ : List (Cell J I₀)) {X : C}
    (_ : ∀ j, S j ⟶ X), S v ⟶ slotsObj S S' R ts X
  | [], v, [], _, e => e v
  | t :: ts, v, y :: l, _, e =>
    cellVector S S' D B B' hR hS t v y ≫ cellsVector ts y.side l e ▷ cutObj S S' R t
  | [], _, _ :: _, _, _ => 0
  | _ :: _, _, [], _, _ => 0

/-- The identity at the side `t'`, zero at the others. -/
def endTo [DecidableEq J] (t' j : J) : S j ⟶ S t' :=
  if h : j = t' then eqToHom (congrArg S h) else 0

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cells of two parts of a row, one after the other, are those of both. -/
theorem cellsVector_append : ∀ (ts ts' : List (G × J × J)) (v : J) (l l' : List (Cell J I₀))
    (_ : l.length = ts.length) {X : C} (e : ∀ j, S j ⟶ X),
    cellsVector S S' D B B' hR hS ts v l
        (fun b => cellsVector S S' D B B' hR hS ts' b l' e) ≫
      eqToHom (slotsObj_append S S' ts ts' X) =
      cellsVector S S' D B B' hR hS (ts ++ ts') v (l ++ l') e
  | [], ts', v, [], l', _, _, e => by
    simp only [cellsVector, List.nil_append]
    exact Category.comp_id _
  | [], _, _, _ :: _, _, h, _, _ => by simp at h
  | _ :: _, _, _, [], _, h, _, _ => by simp at h
  | t :: ts, ts', v, y :: l, l', h, X, e => by
    have ih := cellsVector_append ts ts' y.side l l' (Nat.succ.inj h) e
    have key : ∀ {A A' P W T : C} (h : A = A') (g : W ⟶ P ⊗ T) (f : P ⟶ A),
        (g ≫ f ▷ T) ≫ eqToHom (congrArg (· ⊗ T) h) = g ≫ (f ≫ eqToHom h) ▷ T := by
      rintro A _ P W T rfl g f
      simp
    simp only [cellsVector, List.cons_append, ← ih]
    exact key (slotsObj_append S S' ts ts' X) _ _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cells of a part of a row use their end at the last side only. -/
theorem cellsVector_congr : ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀)) {X : C}
    (e e' : ∀ j, S j ⟶ X), e (endSide v l) = e' (endSide v l) →
    cellsVector S S' D B B' hR hS ts v l e = cellsVector S S' D B B' hR hS ts v l e'
  | [], _, [], _, _, _, h => h
  | [], _, _ :: _, _, _, _, _ => rfl
  | _ :: _, _, [], _, _, _, _ => rfl
  | t :: ts, v, y :: l, _, e, e', h => by
    simp only [cellsVector, cellsVector_congr ts y.side l e e' h]

omit [Group G] [MonoidalPreadditive C] [DecidableEq G] in
/-- Morphisms of the ends in front of a slit. -/
theorem endHom_cons (t : G × J × J) (ts : List (G × J × J)) {X X' : C} (f : X ⟶ X') :
    endHom R S S' (t :: ts) f = endHom R S S' ts f ▷ cutObj S S' R t := by
  have key : ∀ {O O' P T : C} (i : O ≅ X ⊗ P) (i' : O' ≅ X' ⊗ P),
      (whiskerRightIso i T ≪≫ α_ X P T).hom ≫ f ▷ (P ⊗ T) ≫
          (whiskerRightIso i' T ≪≫ α_ X' P T).inv =
        (i.hom ≫ f ▷ P ≫ i'.inv) ▷ T := by
    intro O O' P T i i'
    simp
  exact key (slotsObjIso R S S' ts X) (slotsObjIso R S S' ts X')

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cells of a part of a row commute with morphisms of the end. -/
theorem cellsVector_endHom : ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀)) {X X' : C}
    (e : ∀ j, S j ⟶ X) (f : X ⟶ X'),
    cellsVector S S' D B B' hR hS ts v l e ≫ endHom R S S' ts f =
      cellsVector S S' D B B' hR hS ts v l fun j => e j ≫ f
  | [], _, [], _, _, e, f => by
    simp only [cellsVector, endHom, slotsObjIso, slotsObj]
    simp
  | [], _, _ :: _, _, _, _, _ => by simp [cellsVector]
  | _ :: _, _, [], _, _, _, _ => by simp [cellsVector]
  | t :: ts, v, y :: l, _, _, e, f => by
    simp only [cellsVector, endHom_cons, ← cellsVector_endHom ts y.side l e f, comp_whiskerRight]
    exact Category.assoc _ _ _

omit [MonoidalLinear k C] in
/-- The cells of a part of a row with the end zero vanish. -/
theorem cellsVector_zero : ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀)) {X : C},
    cellsVector S S' D B B' hR hS ts v l (fun j => (0 : S j ⟶ X)) = 0
  | [], _, [], _ => rfl
  | [], _, _ :: _, _ => rfl
  | _ :: _, _, [], _ => rfl
  | t :: ts, v, y :: l, _ => by
    simp only [cellsVector, cellsVector_zero ts, MonoidalPreadditive.zero_whiskerRight]
    exact comp_zero

omit [MonoidalLinear k C] in
/-- **A part of a row up to the side `t'`** in front of the rest from that side: the cells that
end there, in front of the rest. -/
theorem cellsVector_endTo [DecidableEq J] (ts : List (G × J × J)) (v t' : J) (l : List (Cell J I₀))
    {X : C} (g : ∀ j, S j ⟶ X) :
    cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ endHom R S S' ts (g t') =
      if endSide v l = t' then cellsVector S S' D B B' hR hS ts v l g else 0 := by
  rw [cellsVector_endHom]
  split
  · next h =>
    subst h
    exact cellsVector_congr S S' D B B' hR hS ts v l _ _ (by simp [endTo])
  · next h =>
    rw [cellsVector_congr S S' D B B' hR hS ts v l (fun j => endTo S t' j ≫ g t')
      (fun j => 0) (by simp [endTo, h])]
    exact cellsVector_zero S S' D B B' hR hS ts v l

end FieldTheoryResults.CouponRows

end
