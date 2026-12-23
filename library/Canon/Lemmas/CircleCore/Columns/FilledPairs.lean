/-
Sheets over two families of wells that are filled by states.
-/
import Canon.Lemmas.CircleCore.Columns.LabelledPairs

/-!
# Filled sheets over two families of wells

If the wells of a sheet over two families of wells are filled by states, the sheet gives the
endomorphism of the right wells, followed by that of the left ones.

## Main definitions

* `AdditionalLemmas.CircleCore.filledPairs b`: the cells that fill such a sheet.
* `AdditionalLemmas.CircleCore.toLabelledPairs`: the labels of a filled sheet.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SegalGamma (ofFun)
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The triangle with the first vertex and the last two. -/
def lastTriangle (b : ℕ) : ⦋2⦌ ⟶ ⦋b + 2⦌ :=
  SimplexCategory.mkOfLeComp 0 (Fin.last _).castSucc (Fin.last _) (Fin.zero_le _) (Fin.le_last _)

/-- The cells that fill a sheet over two families of wells. -/
inductive FilledPair
  /-- The line beside the states. -/
  | floor
  /-- The right wells with their states, beside the left states. -/
  | lower
  /-- All wells with their states. -/
  | sheet
  /-- The line beside the left states. -/
  | rim
  /-- The left wells with their states. -/
  | side
  /-- The endomorphism of the right wells first, the left state afterwards. -/
  | turn
  /-- The endomorphisms of both families of wells upon each other. -/
  | column

/-- Sheets over two families of wells that are filled by states. -/
def filledPairs (b : ℕ) : ColumnSystem where
  ι := FilledPair
  c
    | .floor => ((3 : ℕ), op ⦋b + 1⦌)
    | .lower | .rim => ((2 : ℕ), op ⦋b + 2⦌)
    | .sheet | .side => ((1 : ℕ), op ⦋b + 3⦌)
    | .turn => ((2 : ℕ), op ⦋2⦌)
    | .column => ((1 : ℕ), op ⦋3⦌)
  ξ
    | .floor | .lower | .rim | .turn => ofFun ![1]
    | .sheet | .side | .column => 𝟙 _
  κ := Fin 14
  s
    | 0 => .lower
    | 1 => .sheet
    | 2 | 3 => .rim
    | 4 | 5 => .side
    | 6 | 7 | 8 | 9 | 10 => .turn
    | 11 | 12 | 13 => .column
  t
    | 0 => .floor
    | 1 | 2 | 3 | 6 | 7 | 8 | 9 => .lower
    | 4 | 10 => .rim
    | 5 | 12 => .sheet
    | 11 => .turn
    | 13 => .side
  d
    | 0 => ((2 : ℕ), op ⦋b + 1⦌)
    | 1 | 2 | 4 => ((1 : ℕ), op ⦋b + 2⦌)
    | 3 => ((2 : ℕ), op ⦋0⦌)
    | 5 => ((1 : ℕ), op ⦋1⦌)
    | 6 | 7 | 11 | 12 | 13 => ((1 : ℕ), op ⦋2⦌)
    | 8 | 9 | 10 => ((2 : ℕ), op ⦋1⦌)
  f
    | 0 | 1 | 4 => 𝟙 _ ×ₘ (δ (Fin.last _)).op
    | 2 => ofFun ![0, 1] ×ₘ 𝟙 _
    | 3 => 𝟙 _ ×ₘ vertices _ (Fin.last _)
    | 5 => 𝟙 _ ×ₘ (lastEdge _).op
    | 6 => ofFun ![1, 0] ×ₘ 𝟙 _
    | 7 => ofFun ![0, 1] ×ₘ 𝟙 _
    | 8 => 𝟙 _ ×ₘ (δ 2).op
    | 9 => 𝟙 _ ×ₘ (δ 1).op
    | 10 => 𝟙 _ ×ₘ (δ 0).op
    | 11 => 𝟙 _ ×ₘ (δ 3).op
    | 12 => 𝟙 _ ×ₘ (δ 1).op
    | 13 => 𝟙 _ ×ₘ (δ 0).op
  g
    | 0 => ofFun ![1, 2, 1] ×ₘ 𝟙 _
    | 1 | 4 | 11 => ofFun ![1, 1] ×ₘ 𝟙 _
    | 2 => ofFun ![0, 1] ×ₘ 𝟙 _
    | 3 => 𝟙 _ ×ₘ vertices _ (Fin.last _)
    | 5 => 𝟙 _ ×ₘ (lastEdge _).op
    | 6 => ofFun ![1, 0] ×ₘ (σ 1 ≫ SimplexCategory.diag _).op
    | 7 => ofFun ![0, 1] ×ₘ (σ 0 ≫ SimplexCategory.diag _).op
    | 8 => ofFun ![1, 0] ×ₘ (SimplexCategory.diag _).op
    | 9 | 10 => 𝟙 _ ×ₘ (SimplexCategory.diag _).op
    | 12 | 13 => 𝟙 _ ×ₘ (lastTriangle _).op
  μ := Fin 6
  r
    | 0 | 1 => .floor
    | 2 => .lower
    | 3 => .sheet
    | 4 | 5 => .rim
  e
    | 0 => ((3 : ℕ), op ⦋0⦌)
    | 1 => ((1 : ℕ), op ⦋b + 1⦌)
    | 2 | 3 => ((1 : ℕ), op ⦋0⦌)
    | 4 => ((2 : ℕ), op ⦋0⦌)
    | 5 => ((1 : ℕ), op ⦋b + 2⦌)
  p
    | 0 | 4 => 𝟙 _ ×ₘ vertices _ 0
    | 1 => ofFun ![1, 0, 0] ×ₘ 𝟙 _
    | 2 => ofFun ![1, 0] ×ₘ vertices _ (Fin.last _)
    | 3 => 𝟙 _ ×ₘ vertices _ (Fin.last _)
    | 5 => ofFun ![1, 0] ×ₘ 𝟙 _

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ} {W : NUpleSimplicialSpace.{u} n}

namespace filledPairs

variable (x a b)

/-- The line beside the states. -/
def floor : (filledPairs b).space x a ⟶ (grids R).obj ((3 : ℕ), op a, op ⦋b + 1⦌) :=
  (filledPairs b).proj x a .floor

/-- The right wells with their states, beside the left states. -/
def lower : (filledPairs b).space x a ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 2⦌) :=
  (filledPairs b).proj x a .lower

/-- All wells with their states. -/
def sheet : (filledPairs b).space x a ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 3⦌) :=
  (filledPairs b).proj x a .sheet

/-- The line beside the left states. -/
def rim : (filledPairs b).space x a ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 2⦌) :=
  (filledPairs b).proj x a .rim

/-- The left wells with their states. -/
def side : (filledPairs b).space x a ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 3⦌) :=
  (filledPairs b).proj x a .side

/-- The endomorphism of the right wells first, the left state afterwards. -/
def turn : (filledPairs b).space x a ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋2⦌) :=
  (filledPairs b).proj x a .turn

/-- The endomorphisms of both families of wells upon each other. -/
def column : (filledPairs b).space x a ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋3⦌) :=
  (filledPairs b).proj x a .column

theorem lower_floor : lower x a b ≫ stepMap (𝟙 _) (δ (Fin.last _)).op =
    floor x a b ≫ stepMap (ofFun ![1, 2, 1]) (𝟙 _) :=
  (filledPairs b).proj_comp (0 : Fin 14)

theorem sheet_lower : sheet x a b ≫ stepMap (𝟙 _) (δ (Fin.last _)).op =
    lower x a b ≫ stepMap (ofFun ![1, 1]) (𝟙 _) :=
  (filledPairs b).proj_comp (1 : Fin 14)

theorem rim_lower : rim x a b ≫ stepMap (ofFun (m' := 1) ![0, 1]) (𝟙 _) =
    lower x a b ≫ stepMap (ofFun ![0, 1]) (𝟙 _) :=
  (filledPairs b).proj_comp (2 : Fin 14)

theorem rim_last : rim x a b ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) =
    lower x a b ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) :=
  (filledPairs b).proj_comp (3 : Fin 14)

theorem side_rim : side x a b ≫ stepMap (𝟙 _) (δ (Fin.last _)).op =
    rim x a b ≫ stepMap (ofFun ![1, 1]) (𝟙 _) :=
  (filledPairs b).proj_comp (4 : Fin 14)

theorem side_last : side x a b ≫ stepMap (𝟙 _) (lastEdge _).op =
    sheet x a b ≫ stepMap (𝟙 _) (lastEdge _).op :=
  (filledPairs b).proj_comp (5 : Fin 14)

theorem turn_right : turn x a b ≫ stepMap (ofFun (m' := 1) ![1, 0]) (𝟙 _) =
    lower x a b ≫ stepMap (ofFun ![1, 0]) (σ 1 ≫ SimplexCategory.diag _).op :=
  (filledPairs b).proj_comp (6 : Fin 14)

theorem turn_left : turn x a b ≫ stepMap (ofFun (m' := 1) ![0, 1]) (𝟙 _) =
    lower x a b ≫ stepMap (ofFun ![0, 1]) (σ 0 ≫ SimplexCategory.diag _).op :=
  (filledPairs b).proj_comp (7 : Fin 14)

theorem turn_two : turn x a b ≫ stepMap (𝟙 _) (δ 2).op =
    lower x a b ≫ stepMap (ofFun ![1, 0]) (SimplexCategory.diag _).op :=
  (filledPairs b).proj_comp (8 : Fin 14)

theorem turn_one : turn x a b ≫ stepMap (𝟙 _) (δ 1).op =
    lower x a b ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op :=
  (filledPairs b).proj_comp (9 : Fin 14)

theorem turn_zero : turn x a b ≫ stepMap (𝟙 _) (δ 0).op =
    rim x a b ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op :=
  (filledPairs b).proj_comp (10 : Fin 14)

theorem column_three : column x a b ≫ stepMap (𝟙 _) (δ 3).op =
    turn x a b ≫ stepMap (ofFun ![1, 1]) (𝟙 _) :=
  (filledPairs b).proj_comp (11 : Fin 14)

theorem column_one : column x a b ≫ stepMap (𝟙 _) (δ 1).op =
    sheet x a b ≫ stepMap (𝟙 _) (lastTriangle _).op :=
  (filledPairs b).proj_comp (12 : Fin 14)

theorem column_zero : column x a b ≫ stepMap (𝟙 _) (δ 0).op =
    side x a b ≫ stepMap (𝟙 _) (lastTriangle _).op :=
  (filledPairs b).proj_comp (13 : Fin 14)

theorem floor_low : floor x a b ≫ stepMap (𝟙 _) (vertices _ 0) =
    constAt x (ofFun ![1]) _ _ _ :=
  (filledPairs b).proj_face (0 : Fin 6)

theorem floor_line : floor x a b ≫ stepMap (ofFun ![1, 0, 0]) (𝟙 _) =
    constAt x (𝟙 _) _ _ _ :=
  ((filledPairs b).proj_face (1 : Fin 6)).trans
    (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl))

theorem lower_top : lower x a b ≫ stepMap (ofFun ![1, 0]) (vertices _ (Fin.last _)) =
    constAt x (𝟙 _) _ _ _ :=
  ((filledPairs b).proj_face (2 : Fin 6)).trans
    (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl))

theorem sheet_top : sheet x a b ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) =
    constAt x (𝟙 _) _ _ _ :=
  (filledPairs b).proj_face (3 : Fin 6)

theorem rim_low : rim x a b ≫ stepMap (𝟙 _) (vertices _ 0) =
    constAt x (ofFun ![1]) _ _ _ :=
  (filledPairs b).proj_face (4 : Fin 6)

theorem rim_line : rim x a b ≫ stepMap (ofFun ![1, 0]) (𝟙 _) =
    constAt x (𝟙 _) _ _ _ :=
  ((filledPairs b).proj_face (5 : Fin 6)).trans
    (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl))

theorem floor_wall : IsWalled x (ofFun ![1]) (floor x a b) :=
  (filledPairs b).proj_line .floor

theorem lower_wall : IsWalled x (ofFun ![1]) (lower x a b) :=
  (filledPairs b).proj_line .lower

theorem sheet_wall : IsWalled x (𝟙 _) (sheet x a b) :=
  (filledPairs b).proj_line .sheet

theorem rim_wall : IsWalled x (ofFun ![1]) (rim x a b) :=
  (filledPairs b).proj_line .rim

theorem side_wall : IsWalled x (𝟙 _) (side x a b) :=
  (filledPairs b).proj_line .side

theorem turn_wall : IsWalled x (ofFun ![1]) (turn x a b) :=
  (filledPairs b).proj_line .turn

theorem column_wall : IsWalled x (𝟙 _) (column x a b) :=
  (filledPairs b).proj_line .column

variable {x a b}

theorem hom_ext {f g : W ⟶ (filledPairs b).space x a} (h₁ : f ≫ floor x a b = g ≫ floor x a b)
    (h₂ : f ≫ lower x a b = g ≫ lower x a b) (h₃ : f ≫ sheet x a b = g ≫ sheet x a b)
    (h₄ : f ≫ rim x a b = g ≫ rim x a b) (h₅ : f ≫ side x a b = g ≫ side x a b)
    (h₆ : f ≫ turn x a b = g ≫ turn x a b) (h₇ : f ≫ column x a b = g ≫ column x a b) : f = g :=
  ColumnSystem.hom_ext fun
    | .floor => h₁
    | .lower => h₂
    | .sheet => h₃
    | .rim => h₄
    | .side => h₅
    | .turn => h₆
    | .column => h₇

/-- The cells that fill a sheet over two families of wells. -/
def lift {l : W ⟶ (grids R).obj ((3 : ℕ), op a, op ⦋b + 1⦌)} (wl : IsWalled x (ofFun ![1]) l)
    {q : W ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 2⦌)} (wq : IsWalled x (ofFun ![1]) q)
    {z : W ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 3⦌)} (wz : IsWalled x (𝟙 _) z)
    {r : W ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 2⦌)} (wr : IsWalled x (ofFun ![1]) r)
    {s : W ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 3⦌)} (ws : IsWalled x (𝟙 _) s)
    {t : W ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋2⦌)} (wt : IsWalled x (ofFun ![1]) t)
    {c : W ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋3⦌)} (wc : IsWalled x (𝟙 _) c)
    (ql : q ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = l ≫ stepMap (ofFun ![1, 2, 1]) (𝟙 _))
    (zq : z ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = q ≫ stepMap (ofFun ![1, 1]) (𝟙 _))
    (rq : r ≫ stepMap (ofFun (m' := 1) ![0, 1]) (𝟙 _) = q ≫ stepMap (ofFun ![0, 1]) (𝟙 _))
    (rq' : r ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) = q ≫ stepMap (𝟙 _)
      (vertices _ (Fin.last _)))
    (sr : s ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = r ≫ stepMap (ofFun ![1, 1]) (𝟙 _))
    (sz : s ≫ stepMap (𝟙 _) (lastEdge _).op = z ≫ stepMap (𝟙 _) (lastEdge _).op)
    (t₁ : t ≫ stepMap (ofFun (m' := 1) ![1, 0]) (𝟙 _) =
      q ≫ stepMap (ofFun ![1, 0]) (σ 1 ≫ SimplexCategory.diag _).op)
    (t₂ : t ≫ stepMap (ofFun (m' := 1) ![0, 1]) (𝟙 _) =
      q ≫ stepMap (ofFun ![0, 1]) (σ 0 ≫ SimplexCategory.diag _).op)
    (t₃ : t ≫ stepMap (𝟙 _) (δ 2).op = q ≫ stepMap (ofFun ![1, 0]) (SimplexCategory.diag _).op)
    (t₄ : t ≫ stepMap (𝟙 _) (δ 1).op = q ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op)
    (t₅ : t ≫ stepMap (𝟙 _) (δ 0).op = r ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op)
    (c₁ : c ≫ stepMap (𝟙 _) (δ 3).op = t ≫ stepMap (ofFun ![1, 1]) (𝟙 _))
    (c₂ : c ≫ stepMap (𝟙 _) (δ 1).op = z ≫ stepMap (𝟙 _) (lastTriangle _).op)
    (c₃ : c ≫ stepMap (𝟙 _) (δ 0).op = s ≫ stepMap (𝟙 _) (lastTriangle _).op)
    (low : l ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x (ofFun ![1]) _ _ _)
    (line : l ≫ stepMap (ofFun ![1, 0, 0]) (𝟙 _) = constAt x (𝟙 _) _ _ _)
    (top : q ≫ stepMap (ofFun ![1, 0]) (vertices _ (Fin.last _)) = constAt x (𝟙 _) _ _ _)
    (top' : z ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) = constAt x (𝟙 _) _ _ _)
    (low' : r ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x (ofFun ![1]) _ _ _)
    (line' : r ≫ stepMap (ofFun ![1, 0]) (𝟙 _) = constAt x (𝟙 _) _ _ _) :
    W ⟶ (filledPairs b).space x a :=
  ColumnSystem.lift
    (fun
      | .floor => l
      | .lower => q
      | .sheet => z
      | .rim => r
      | .side => s
      | .turn => t
      | .column => c)
    (fun (j : Fin 14) => match j with
      | 0 => ql
      | 1 => zq
      | 2 => rq
      | 3 => rq'
      | 4 => sr
      | 5 => sz
      | 6 => t₁
      | 7 => t₂
      | 8 => t₃
      | 9 => t₄
      | 10 => t₅
      | 11 => c₁
      | 12 => c₂
      | 13 => c₃)
    (fun (j : Fin 6) => match j with
      | 0 => low
      | 1 => line.trans
          (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl))
      | 2 => top.trans
          (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl))
      | 3 => top'
      | 4 => low'
      | 5 => line'.trans
          (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl)))
    fun
      | .floor => wl
      | .lower => wq
      | .sheet => wz
      | .rim => wr
      | .side => ws
      | .turn => wt
      | .column => wc

end filledPairs

/-- An equation between faces holds for the upper parts. -/
theorem upper_eq {m m' : SegalGamma} {γ : m ⟶ m'} {N : ℕ}
    {f : W ⟶ (grids R).obj (m', op a, op ⦋N + 2⦌)} {g : W ⟶ (grids R).obj (m, op a, op ⦋N + 1⦌)}
    (h : f ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = g ≫ stepMap γ (𝟙 _)) :
    (f ≫ stepMap (𝟙 _) (δ 0).op) ≫ stepMap (𝟙 _) (δ (Fin.last _)).op =
      (g ≫ stepMap (𝟙 _) (δ 0).op) ≫ stepMap γ (𝟙 _) := by
  rw [stepMap_stepMap, stepMap_stepMap]
  exact comp_stepMap_eq h (𝟙 _) (δ 0).op rfl (δ_last_op_comp_δ_zero_op _) (id_comm _)
    (id_comm _).symm

/-- The labels of a filled sheet over two families of wells. -/
def toLabelledPairs : (filledPairs b).space x a ⟶ (labelledPairs b).space x a :=
  labelledPairs.lift
    (v := filledPairs.floor x a b ≫ stepMap (ofFun ![0, 1, 2]) (𝟙 _))
    (l := filledPairs.floor x a b ≫ stepMap (𝟙 _) (δ 0).op)
    (q := filledPairs.lower x a b ≫ stepMap (𝟙 _) (δ 0).op)
    (z := filledPairs.sheet x a b ≫ stepMap (𝟙 _) (δ 0).op)
    (r := filledPairs.rim x a b ≫ stepMap (𝟙 _) (δ 0).op)
    (s := filledPairs.side x a b ≫ stepMap (𝟙 _) (δ 0).op)
    ((filledPairs.floor_wall x a b).map (SegalGamma.hom_ext (by decide)))
    ((filledPairs.floor_wall x a b).map (Category.comp_id _))
    ((filledPairs.lower_wall x a b).map (Category.comp_id _))
    ((filledPairs.sheet_wall x a b).map (Category.comp_id _))
    ((filledPairs.rim_wall x a b).map (Category.comp_id _))
    ((filledPairs.side_wall x a b).map (Category.comp_id _))
    (by rw [stepMap_stepMap, stepMap_stepMap, id_comm, id_comm])
    (upper_eq (filledPairs.lower_floor x a b)) (upper_eq (filledPairs.sheet_lower x a b))
    (by
      rw [stepMap_stepMap, stepMap_stepMap]
      exact comp_stepMap_eq (filledPairs.rim_lower x a b) (𝟙 _) (δ 0).op (id_comm _)
        (id_comm _).symm
        (id_comm _) (id_comm _).symm)
    (by
      rw [stepMap_stepMap, stepMap_stepMap]
      exact filledPairs.rim_last x a b)
    (upper_eq (filledPairs.side_rim x a b))
    (by
      rw [stepMap_stepMap, stepMap_stepMap, δ_zero_op_comp_lastEdge]
      exact filledPairs.side_last x a b)
    (by
      rw [stepMap_stepMap]
      exact comp_stepMap_eq_constAt (filledPairs.floor_low x a b) (ofFun ![0, 1, 2]) (𝟙 _)
          (id_comm _).symm (id_comm _) (SegalGamma.hom_ext (by decide)))
    (by
      rw [stepMap_stepMap]
      exact comp_stepMap_eq_constAt (filledPairs.floor_line x a b) (𝟙 _) (δ 0).op
          (id_comm _) (id_comm _).symm (Category.comp_id _))
    (by
      rw [stepMap_stepMap]
      exact comp_stepMap_eq_constAt (filledPairs.lower_top x a b) (𝟙 _) (𝟙 _)
          (id_comm _) rfl (Category.comp_id _))
    (by
      rw [stepMap_stepMap]
      exact filledPairs.sheet_top x a b)
    (by
      rw [stepMap_stepMap]
      exact comp_stepMap_eq_constAt (filledPairs.rim_line x a b) (𝟙 _) (δ 0).op
          (id_comm _) (id_comm _).symm (Category.comp_id _))

section Labels

variable (x a b)

theorem toLabelledPairs_comp_state : toLabelledPairs ≫ labelledPairs.state x a b =
    filledPairs.floor x a b ≫ stepMap (ofFun ![0, 1, 2]) (𝟙 _) :=
  rfl

theorem toLabelledPairs_comp_floor : toLabelledPairs ≫ labelledPairs.floor x a b =
    filledPairs.floor x a b ≫ stepMap (𝟙 _) (δ 0).op :=
  rfl

theorem toLabelledPairs_comp_lower : toLabelledPairs ≫ labelledPairs.lower x a b =
    filledPairs.lower x a b ≫ stepMap (𝟙 _) (δ 0).op :=
  rfl

theorem toLabelledPairs_comp_sheet : toLabelledPairs ≫ labelledPairs.sheet x a b =
    filledPairs.sheet x a b ≫ stepMap (𝟙 _) (δ 0).op :=
  rfl

theorem toLabelledPairs_comp_rim : toLabelledPairs ≫ labelledPairs.rim x a b =
    filledPairs.rim x a b ≫ stepMap (𝟙 _) (δ 0).op :=
  rfl

theorem toLabelledPairs_comp_side : toLabelledPairs ≫ labelledPairs.side x a b =
    filledPairs.side x a b ≫ stepMap (𝟙 _) (δ 0).op :=
  rfl

end Labels

end AdditionalLemmas.CircleCore

end
