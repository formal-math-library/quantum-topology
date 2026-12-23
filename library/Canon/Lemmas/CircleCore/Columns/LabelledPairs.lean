/-
Sheets that pass two families of wells one after the other.
-/
import Canon.Lemmas.CircleCore.Columns.Walled
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# Sheets over two families of wells

A sheet has two families of wells, the left ones and the right ones. From bottom to top it passes
the right wells first. Below the level at which it has passed them it consists of a sheet over the
right wells and, beside it, a surface over the left ones. Together with it we consider the sheet
over the left wells alone: it has the same upper part, and below it is a line beside that surface.

## Main definitions

* `AdditionalLemmas.CircleCore.labelledPairs b`: such a sheet, with a chain of `b` surfaces and a state
  in two colours in its wells.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SegalGamma (ofFun)
open SimplexCategory (δ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The last edge of a simplex. -/
def lastEdge (b : ℕ) : ⦋1⦌ ⟶ ⦋b + 1⦌ :=
  SimplexCategory.mkOfSucc (Fin.last b)

theorem δ_zero_op_comp_lastEdge (b : ℕ) : (δ 0).op ≫ (lastEdge b).op = (lastEdge (b + 1)).op :=
  Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)

/-- The cells of a sheet over two families of wells. -/
inductive LabelledPair
  /-- The states in both colours, with the surfaces above them. -/
  | state
  /-- The line beside the surfaces. -/
  | floor
  /-- The sheet over the right wells, beside a surface over the left ones. -/
  | lower
  /-- The sheet over all wells. -/
  | sheet
  /-- The line beside the surface over the left wells. -/
  | rim
  /-- The sheet over the left wells alone. -/
  | side

/-- Sheets over two families of wells. The lowest `b` steps consist of surfaces in both colours and
a line beside them. -/
def labelledPairs (b : ℕ) : ColumnSystem where
  ι := LabelledPair
  c
    | .state => ((2 : ℕ), op ⦋b + 1⦌)
    | .floor => ((3 : ℕ), op ⦋b⦌)
    | .lower => ((2 : ℕ), op ⦋b + 1⦌)
    | .sheet => ((1 : ℕ), op ⦋b + 2⦌)
    | .rim => ((2 : ℕ), op ⦋b + 1⦌)
    | .side => ((1 : ℕ), op ⦋b + 2⦌)
  ξ
    | .state => ofFun ![0]
    | .floor | .lower | .rim => ofFun ![1]
    | .sheet | .side => 𝟙 _
  κ := Fin 7
  s
    | 0 => .state
    | 1 => .lower
    | 2 => .sheet
    | 3 | 4 => .rim
    | 5 | 6 => .side
  t
    | 0 | 1 => .floor
    | 2 | 3 | 4 => .lower
    | 5 => .rim
    | 6 => .sheet
  d
    | 0 | 1 => ((2 : ℕ), op ⦋b⦌)
    | 2 | 3 | 5 => ((1 : ℕ), op ⦋b + 1⦌)
    | 4 => ((2 : ℕ), op ⦋0⦌)
    | 6 => ((1 : ℕ), op ⦋1⦌)
  f
    | 0 => 𝟙 _ ×ₘ (δ 0).op
    | 1 | 2 | 5 => 𝟙 _ ×ₘ (δ (Fin.last _)).op
    | 3 => ofFun ![0, 1] ×ₘ 𝟙 _
    | 4 => 𝟙 _ ×ₘ vertices _ (Fin.last _)
    | 6 => 𝟙 _ ×ₘ (lastEdge _).op
  g
    | 0 => ofFun ![0, 1, 2] ×ₘ 𝟙 _
    | 1 => ofFun ![1, 2, 1] ×ₘ 𝟙 _
    | 2 | 5 => ofFun ![1, 1] ×ₘ 𝟙 _
    | 3 => ofFun ![0, 1] ×ₘ 𝟙 _
    | 4 => 𝟙 _ ×ₘ vertices _ (Fin.last _)
    | 6 => 𝟙 _ ×ₘ (lastEdge _).op
  μ := Fin 5
  r
    | 0 => .state
    | 1 => .floor
    | 2 => .lower
    | 3 => .sheet
    | 4 => .rim
  e
    | 0 => ((2 : ℕ), op ⦋0⦌)
    | 1 => ((1 : ℕ), op ⦋b⦌)
    | 2 | 3 => ((1 : ℕ), op ⦋0⦌)
    | 4 => ((1 : ℕ), op ⦋b + 1⦌)
  p
    | 0 => 𝟙 _ ×ₘ vertices _ 0
    | 1 => ofFun ![1, 0, 0] ×ₘ 𝟙 _
    | 2 => ofFun ![1, 0] ×ₘ vertices _ (Fin.last _)
    | 3 => 𝟙 _ ×ₘ vertices _ (Fin.last _)
    | 4 => ofFun ![1, 0] ×ₘ 𝟙 _

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ} {W : NUpleSimplicialSpace.{u} n}

namespace labelledPairs

variable (x a b)

/-- The states in both colours, with the surfaces above them. -/
def state : (labelledPairs b).space x a ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌) :=
  (labelledPairs b).proj x a .state

/-- The line beside the surfaces. -/
def floor : (labelledPairs b).space x a ⟶ (grids R).obj ((3 : ℕ), op a, op ⦋b⦌) :=
  (labelledPairs b).proj x a .floor

/-- The sheet over the right wells, beside a surface over the left ones. -/
def lower : (labelledPairs b).space x a ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌) :=
  (labelledPairs b).proj x a .lower

/-- The sheet over all wells. -/
def sheet : (labelledPairs b).space x a ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 2⦌) :=
  (labelledPairs b).proj x a .sheet

/-- The line beside the surface over the left wells. -/
def rim : (labelledPairs b).space x a ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌) :=
  (labelledPairs b).proj x a .rim

/-- The sheet over the left wells alone. -/
def side : (labelledPairs b).space x a ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 2⦌) :=
  (labelledPairs b).proj x a .side

theorem state_upper : state x a b ≫ stepMap (𝟙 _) (δ 0).op =
    floor x a b ≫ stepMap (ofFun ![0, 1, 2]) (𝟙 _) :=
  (labelledPairs b).proj_comp (0 : Fin 7)

theorem lower_floor : lower x a b ≫ stepMap (𝟙 _) (δ (Fin.last _)).op =
    floor x a b ≫ stepMap (ofFun ![1, 2, 1]) (𝟙 _) :=
  (labelledPairs b).proj_comp (1 : Fin 7)

theorem sheet_lower : sheet x a b ≫ stepMap (𝟙 _) (δ (Fin.last _)).op =
    lower x a b ≫ stepMap (ofFun ![1, 1]) (𝟙 _) :=
  (labelledPairs b).proj_comp (2 : Fin 7)

theorem rim_lower : rim x a b ≫ stepMap (ofFun (m' := 1) ![0, 1]) (𝟙 _) =
    lower x a b ≫ stepMap (ofFun ![0, 1]) (𝟙 _) :=
  (labelledPairs b).proj_comp (3 : Fin 7)

theorem rim_last : rim x a b ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) =
    lower x a b ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) :=
  (labelledPairs b).proj_comp (4 : Fin 7)

theorem side_rim : side x a b ≫ stepMap (𝟙 _) (δ (Fin.last _)).op =
    rim x a b ≫ stepMap (ofFun ![1, 1]) (𝟙 _) :=
  (labelledPairs b).proj_comp (5 : Fin 7)

theorem side_last : side x a b ≫ stepMap (𝟙 _) (lastEdge _).op =
    sheet x a b ≫ stepMap (𝟙 _) (lastEdge _).op :=
  (labelledPairs b).proj_comp (6 : Fin 7)

theorem state_low : state x a b ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x (ofFun ![0]) _ _ _ :=
  (labelledPairs b).proj_face (0 : Fin 5)

theorem floor_line : floor x a b ≫ stepMap (ofFun ![1, 0, 0]) (𝟙 _) = constAt x (𝟙 _) _ _ _ :=
  ((labelledPairs b).proj_face (1 : Fin 5)).trans
    (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl))

theorem lower_top : lower x a b ≫ stepMap (ofFun ![1, 0]) (vertices _ (Fin.last _)) =
    constAt x (𝟙 _) _ _ _ :=
  ((labelledPairs b).proj_face (2 : Fin 5)).trans
    (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl))

theorem sheet_top : sheet x a b ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) = constAt x (𝟙 _) _ _ _ :=
  (labelledPairs b).proj_face (3 : Fin 5)

theorem rim_line : rim x a b ≫ stepMap (ofFun ![1, 0]) (𝟙 _) = constAt x (𝟙 _) _ _ _ :=
  ((labelledPairs b).proj_face (4 : Fin 5)).trans
    (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl))

theorem state_wall : IsWalled x (ofFun ![0]) (state x a b) :=
  (labelledPairs b).proj_line .state

theorem floor_wall : IsWalled x (ofFun ![1]) (floor x a b) :=
  (labelledPairs b).proj_line .floor

theorem lower_wall : IsWalled x (ofFun ![1]) (lower x a b) :=
  (labelledPairs b).proj_line .lower

theorem sheet_wall : IsWalled x (𝟙 _) (sheet x a b) :=
  (labelledPairs b).proj_line .sheet

theorem rim_wall : IsWalled x (ofFun ![1]) (rim x a b) :=
  (labelledPairs b).proj_line .rim

theorem side_wall : IsWalled x (𝟙 _) (side x a b) :=
  (labelledPairs b).proj_line .side

variable {x a b}

theorem hom_ext {f g : W ⟶ (labelledPairs b).space x a} (h₁ : f ≫ state x a b = g ≫ state x a b)
    (h₂ : f ≫ floor x a b = g ≫ floor x a b) (h₃ : f ≫ lower x a b = g ≫ lower x a b)
    (h₄ : f ≫ sheet x a b = g ≫ sheet x a b) (h₅ : f ≫ rim x a b = g ≫ rim x a b)
    (h₆ : f ≫ side x a b = g ≫ side x a b) : f = g :=
  ColumnSystem.hom_ext fun
    | .state => h₁
    | .floor => h₂
    | .lower => h₃
    | .sheet => h₄
    | .rim => h₅
    | .side => h₆

/-- The cells of a sheet over two families of wells. -/
def lift {v : W ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌)} (wv : IsWalled x (ofFun ![0]) v)
    {l : W ⟶ (grids R).obj ((3 : ℕ), op a, op ⦋b⦌)} (wl : IsWalled x (ofFun ![1]) l)
    {q : W ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌)} (wq : IsWalled x (ofFun ![1]) q)
    {z : W ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 2⦌)} (wz : IsWalled x (𝟙 _) z)
    {r : W ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌)} (wr : IsWalled x (ofFun ![1]) r)
    {s : W ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 2⦌)} (ws : IsWalled x (𝟙 _) s)
    (vl : v ≫ stepMap (𝟙 _) (δ 0).op = l ≫ stepMap (ofFun ![0, 1, 2]) (𝟙 _))
    (ql : q ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = l ≫ stepMap (ofFun ![1, 2, 1]) (𝟙 _))
    (zq : z ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = q ≫ stepMap (ofFun ![1, 1]) (𝟙 _))
    (rq : r ≫ stepMap (ofFun (m' := 1) ![0, 1]) (𝟙 _) = q ≫ stepMap (ofFun ![0, 1]) (𝟙 _))
    (rq' : r ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) = q ≫ stepMap (𝟙 _)
      (vertices _ (Fin.last _)))
    (sr : s ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = r ≫ stepMap (ofFun ![1, 1]) (𝟙 _))
    (sz : s ≫ stepMap (𝟙 _) (lastEdge _).op = z ≫ stepMap (𝟙 _) (lastEdge _).op)
    (low : v ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x (ofFun ![0]) _ _ _)
    (line : l ≫ stepMap (ofFun ![1, 0, 0]) (𝟙 _) = constAt x (𝟙 _) _ _ _)
    (top : q ≫ stepMap (ofFun ![1, 0]) (vertices _ (Fin.last _)) = constAt x (𝟙 _) _ _ _)
    (top' : z ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) = constAt x (𝟙 _) _ _ _)
    (line' : r ≫ stepMap (ofFun ![1, 0]) (𝟙 _) = constAt x (𝟙 _) _ _ _) :
    W ⟶ (labelledPairs b).space x a :=
  ColumnSystem.lift
    (fun
      | .state => v
      | .floor => l
      | .lower => q
      | .sheet => z
      | .rim => r
      | .side => s)
    (fun (j : Fin 7) => match j with
      | 0 => vl
      | 1 => ql
      | 2 => zq
      | 3 => rq
      | 4 => rq'
      | 5 => sr
      | 6 => sz)
    (fun (j : Fin 5) => match j with
      | 0 => low
      | 1 => line.trans
          (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl))
      | 2 => top.trans
          (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl))
      | 3 => top'
      | 4 => line'.trans
          (congrArg (constAt x · _ _ _) (SegalGamma.hom_ext (m := 1) fun | 0 | 1 => rfl)))
    fun
      | .state => wv
      | .floor => wl
      | .lower => wq
      | .sheet => wz
      | .rim => wr
      | .side => ws

end labelledPairs

end AdditionalLemmas.CircleCore

end
