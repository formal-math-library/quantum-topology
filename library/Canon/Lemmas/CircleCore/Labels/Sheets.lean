/-
Sheets with wells that are filled by states.
-/
import Canon.Lemmas.CircleCore.Fillers.Chosen
import Canon.Lemmas.CircleCore.Labels.Points

/-!
# Sheets with filled wells

A state on the circles at the bottom of some wells in a sheet gives an endomorphism of the sheet
without wells: the sheet is put on top of the state, beside which it is a plain line. The sheet may
have any number of columns.

## Main definitions and results

* `AdditionalLemmas.CircleCore.labelledWells b`: a sheet with wells, the chain of `b` surfaces in its
  lower part with a state under it, and the line beside that chain.
* `AdditionalLemmas.CircleCore.filledWells b`: the line beside the state and the chain of surfaces, and
  the whole with the upper part of the sheet on top.
* `AdditionalLemmas.CircleCore.toLabelledWells`: the labels of filled wells.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The cells of a sheet with wells and a state in them. -/
inductive LabelledWell
  /-- The state, with a chain of surfaces above it. -/
  | state
  /-- The line beside the chain of surfaces. -/
  | floor
  /-- The sheet. -/
  | sheet

open SegalGamma in
/-- Sheets with wells and states in them. The lowest `b` steps of the sheet consist of a chain of
surfaces and a line beside it. -/
def labelledWells (b : ℕ) : ColumnSystem where
  ι := LabelledWell
  c
    | .state => ((1 : ℕ), op ⦋b + 1⦌)
    | .floor => ((2 : ℕ), op ⦋b⦌)
    | .sheet => ((1 : ℕ), op ⦋b + 1⦌)
  ξ
    | .state => collapse
    | .floor => insertion 0
    | .sheet => 𝟙 _
  κ := Bool
  s k := bif k then .floor else .state
  t k := bif k then .sheet else .floor
  d _ := ((1 : ℕ), op ⦋b⦌)
  f
    | false => 𝟙 _ ×ₘ (SimplexCategory.δ 0).op
    | true => fold ×ₘ 𝟙 _
  g
    | false => segalMorphism 2 1 ×ₘ 𝟙 _
    | true => 𝟙 _ ×ₘ (SimplexCategory.δ (Fin.last _)).op
  μ := LabelledWell
  r := id
  e
    | .state => ((1 : ℕ), op ⦋0⦌)
    | .floor => ((1 : ℕ), op ⦋b⦌)
    | .sheet => ((1 : ℕ), op ⦋0⦌)
  p
    | .state => 𝟙 _ ×ₘ vertices (b + 1) 0
    | .floor => segalMorphism 2 0 ×ₘ 𝟙 _
    | .sheet => 𝟙 _ ×ₘ vertices (b + 1) (Fin.last _)

open SegalGamma in
/-- Sheets with wells that are filled by states: the line beside a state with a chain of `b`
surfaces above it, and the whole with the upper part of the sheet on top. -/
def filledWells (b : ℕ) : ColumnSystem where
  ι := Bool
  c
    | false => ((2 : ℕ), op ⦋b + 1⦌)
    | true => ((1 : ℕ), op ⦋b + 2⦌)
  ξ
    | false => insertion 0
    | true => 𝟙 _
  κ := Unit
  s _ := false
  t _ := true
  d _ := ((1 : ℕ), op ⦋b + 1⦌)
  f _ := fold ×ₘ 𝟙 _
  g _ := 𝟙 _ ×ₘ (SimplexCategory.δ (Fin.last _)).op
  μ := LabelledWell
  r
    | .state => false
    | .floor => false
    | .sheet => true
  e
    | .state => ((2 : ℕ), op ⦋0⦌)
    | .floor => ((1 : ℕ), op ⦋b + 1⦌)
    | .sheet => ((1 : ℕ), op ⦋0⦌)
  p
    | .state => 𝟙 _ ×ₘ vertices (b + 1) 0
    | .floor => segalMorphism 2 0 ×ₘ 𝟙 _
    | .sheet => 𝟙 _ ×ₘ vertices (b + 2) (Fin.last _)

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ} {W : NUpleSimplicialSpace.{u} n}

namespace labelledWells

variable (x a b)

/-- The state, with the chain of surfaces above it. -/
def state : (labelledWells b).space x a ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 1⦌) :=
  (labelledWells b).proj x a .state

/-- The line beside the chain of surfaces. -/
def floor : (labelledWells b).space x a ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b⦌) :=
  (labelledWells b).proj x a .floor

/-- The sheet with wells. -/
def sheet : (labelledWells b).space x a ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 1⦌) :=
  (labelledWells b).proj x a .sheet

theorem state_upper : state x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) =
    floor x a b ≫ (grids R).map (SegalGamma.segalMorphism 2 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _) :=
  ColumnSystem.proj_comp (S := labelledWells b) false

theorem floor_fold : floor x a b ≫ (grids R).map (SegalGamma.fold ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
    sheet x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ (Fin.last _)).op) :=
  ColumnSystem.proj_comp (S := labelledWells b) true

theorem state_low : state x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0) =
    constAt x SegalGamma.collapse _ _ _ :=
  ColumnSystem.proj_face (S := labelledWells b) .state

theorem floor_line : floor x a b ≫ (grids R).map (SegalGamma.segalMorphism 2 0 ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
    constAt x (𝟙 _) _ _ _ :=
  (ColumnSystem.proj_face (S := labelledWells b) .floor).trans
    (congrArg (constAt x · _ _ _) (SegalGamma.insertion_comp_segalMorphism_self 0))

theorem sheet_top : sheet x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) (Fin.last _)) =
    constAt x (𝟙 _) _ _ _ :=
  ColumnSystem.proj_face (S := labelledWells b) .sheet

theorem state_wall (v : ⦋0⦌ ⟶ a) : state x a b ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) =
    constAt x SegalGamma.collapse _ _ _ :=
  ColumnSystem.proj_line (S := labelledWells b) .state v

theorem floor_wall (v : ⦋0⦌ ⟶ a) : floor x a b ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) =
    constAt x (SegalGamma.insertion 0) _ _ _ :=
  ColumnSystem.proj_line (S := labelledWells b) .floor v

theorem sheet_wall (v : ⦋0⦌ ⟶ a) : sheet x a b ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) =
    constAt x (𝟙 _) _ _ _ :=
  ColumnSystem.proj_line (S := labelledWells b) .sheet v

@[reassoc]
theorem restrict_state {a' : SimplexCategory} (φ : a' ⟶ a) :
    ColumnSystem.restrict φ ≫ state x a' b = state x a b ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) :=
  rfl

@[reassoc]
theorem restrict_floor {a' : SimplexCategory} (φ : a' ⟶ a) :
    ColumnSystem.restrict φ ≫ floor x a' b = floor x a b ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) :=
  rfl

@[reassoc]
theorem restrict_sheet {a' : SimplexCategory} (φ : a' ⟶ a) :
    ColumnSystem.restrict φ ≫ sheet x a' b = sheet x a b ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) :=
  rfl

variable {x a b}

theorem hom_ext {f g : W ⟶ (labelledWells b).space x a}
    (h₁ : f ≫ state x a b = g ≫ state x a b) (h₂ : f ≫ floor x a b = g ≫ floor x a b)
    (h₃ : f ≫ sheet x a b = g ≫ sheet x a b) : f = g :=
  ColumnSystem.hom_ext fun
    | .state => h₁
    | .floor => h₂
    | .sheet => h₃

/-- A state, the line beside the surfaces above it, and a sheet with wells. -/
def lift (t : W ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 1⦌))
    (l : W ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b⦌))
    (z : W ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 1⦌))
    (htl : t ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) =
      l ≫ (grids R).map (SegalGamma.segalMorphism 2 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _))
    (hlz : l ≫ (grids R).map (SegalGamma.fold ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
      z ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ (Fin.last _)).op))
    (low : t ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0) =
      constAt x SegalGamma.collapse _ _ _)
    (line : l ≫ (grids R).map (SegalGamma.segalMorphism 2 0 ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
      constAt x (𝟙 _) _ _ _)
    (top : z ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) (Fin.last _)) =
      constAt x (𝟙 _) _ _ _)
    (ht : ∀ v : ⦋0⦌ ⟶ a, t ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) =
      constAt x SegalGamma.collapse _ _ _)
    (hl : ∀ v : ⦋0⦌ ⟶ a, l ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) =
      constAt x (SegalGamma.insertion 0) _ _ _)
    (hz : ∀ v : ⦋0⦌ ⟶ a, z ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) = constAt x (𝟙 _) _ _ _) :
    W ⟶ (labelledWells b).space x a :=
  ColumnSystem.lift
    (fun
      | .state => t
      | .floor => l
      | .sheet => z)
    (fun
      | false => htl
      | true => hlz)
    (fun
      | .state => low
      | .floor => line.trans
          (congrArg (constAt x · _ _ _) (SegalGamma.insertion_comp_segalMorphism_self 0)).symm
      | .sheet => top)
    fun
      | .state, v => ht v
      | .floor, v => hl v
      | .sheet, v => hz v

end labelledWells

namespace filledWells

variable (x a b)

/-- The line beside the state and the chain of surfaces above it. -/
def beside : (filledWells b).space x a ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌) :=
  (filledWells b).proj x a false

/-- The state and the line beside it, with the sheet on top. -/
def whole : (filledWells b).space x a ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 2⦌) :=
  (filledWells b).proj x a true

theorem beside_fold : beside x a b ≫ (grids R).map (SegalGamma.fold ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
    whole x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ (Fin.last _)).op) :=
  ColumnSystem.proj_comp (S := filledWells b) ()

theorem beside_low : beside x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0) =
    constAt x (SegalGamma.insertion 0) _ _ _ :=
  ColumnSystem.proj_face (S := filledWells b) .state

theorem beside_line : beside x a b ≫ (grids R).map (SegalGamma.segalMorphism 2 0 ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
    constAt x (𝟙 _) _ _ _ :=
  (ColumnSystem.proj_face (S := filledWells b) .floor).trans
    (congrArg (constAt x · _ _ _) (SegalGamma.insertion_comp_segalMorphism_self 0))

theorem whole_top : whole x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 2) (Fin.last _)) =
    constAt x (𝟙 _) _ _ _ :=
  ColumnSystem.proj_face (S := filledWells b) .sheet

theorem beside_wall (v : ⦋0⦌ ⟶ a) : beside x a b ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) =
    constAt x (SegalGamma.insertion 0) _ _ _ :=
  ColumnSystem.proj_line (S := filledWells b) false v

theorem whole_wall (v : ⦋0⦌ ⟶ a) : whole x a b ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) =
    constAt x (𝟙 _) _ _ _ :=
  ColumnSystem.proj_line (S := filledWells b) true v

@[reassoc]
theorem restrict_beside {a' : SimplexCategory} (φ : a' ⟶ a) :
    ColumnSystem.restrict φ ≫ beside x a' b = beside x a b ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) :=
  rfl

@[reassoc]
theorem restrict_whole {a' : SimplexCategory} (φ : a' ⟶ a) :
    ColumnSystem.restrict φ ≫ whole x a' b = whole x a b ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) :=
  rfl

variable {x a b}

theorem hom_ext {f g : W ⟶ (filledWells b).space x a} (h₁ : f ≫ beside x a b = g ≫ beside x a b)
    (h₂ : f ≫ whole x a b = g ≫ whole x a b) : f = g :=
  ColumnSystem.hom_ext fun
    | false => h₁
    | true => h₂

/-- A line beside a state, and the whole sheet. -/
def lift (P : W ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌))
    (T : W ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 2⦌))
    (h : P ≫ (grids R).map (SegalGamma.fold ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
      T ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ (Fin.last _)).op))
    (low : P ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0) =
      constAt x (SegalGamma.insertion 0) _ _ _)
    (line : P ≫ (grids R).map (SegalGamma.segalMorphism 2 0 ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
      constAt x (𝟙 _) _ _ _)
    (top : T ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 2) (Fin.last _)) =
      constAt x (𝟙 _) _ _ _)
    (hP : ∀ v : ⦋0⦌ ⟶ a, P ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) =
      constAt x (SegalGamma.insertion 0) _ _ _)
    (hT : ∀ v : ⦋0⦌ ⟶ a, T ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) = constAt x (𝟙 _) _ _ _) :
    W ⟶ (filledWells b).space x a :=
  ColumnSystem.lift
    (fun
      | false => P
      | true => T)
    (fun _ => h)
    (fun
      | .state => low
      | .floor => line.trans
          (congrArg (constAt x · _ _ _) (SegalGamma.insertion_comp_segalMorphism_self 0)).symm
      | .sheet => top)
    fun
      | false, v => hP v
      | true, v => hT v

end filledWells

/-- The outer faces of a chain commute. -/
theorem outer_comp_outer (b : ℕ) : (SimplexCategory.δ (0 : Fin (b + 3))).op ≫
    (SimplexCategory.δ (Fin.last (b + 1))).op =
      (SimplexCategory.δ (Fin.last (b + 2))).op ≫ (SimplexCategory.δ 0).op :=
  congrArg Quiver.Hom.op
    (SimplexCategory.δ_comp_δ (i := (0 : Fin (b + 2))) (j := Fin.last _) (Fin.zero_le _)).symm

/-- The last vertex of the face opposite to the first one. -/
theorem outer_comp_last (b : ℕ) : (SimplexCategory.δ (0 : Fin (b + 3))).op ≫
    vertices (b + 1) (Fin.last _) = vertices (b + 2) (Fin.last _) :=
  rfl

/-- The top of the upper part. -/
theorem outer_comp_top {m : SegalGamma} {a : SimplexCategoryᵒᵖ}
    (y : W ⟶ (grids R).obj (m, a, op ⦋b + 2⦌)) :
    (y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op)) ≫
      (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) (Fin.last _)) =
        y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 2) (Fin.last _)) := by
  rw [Category.assoc, ← Functor.map_comp]
  exact congrArg (fun g => y ≫ (grids R).map g)
    (Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) (outer_comp_last b)))

/-- The labels of filled wells. -/
def toLabelledWells : (filledWells b).space x a ⟶ (labelledWells b).space x a :=
  labelledWells.lift
    (filledWells.beside x a b ≫ (grids R).map (SegalGamma.segalMorphism 2 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _))
    (filledWells.beside x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op))
    (filledWells.whole x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op))
    (map_comp_map_eq (label_comp_step _ _))
    ((map_comp_map_eq (label_comp_step _ _).symm).trans ((congrArg (· ≫ (grids R).map _)
      (filledWells.beside_fold x a b)).trans
        (map_comp_map_eq (Prod.ext rfl (Prod.ext rfl (outer_comp_outer b).symm)))))
    (map_comp_map_eq_constAt (label_comp_step _ _) (filledWells.beside_low x a b)
      insertion_comp_segalMorphism_one)
    (map_comp_map_eq_constAt (label_comp_step _ _).symm (filledWells.beside_line x a b)
      (Category.comp_id _))
    ((outer_comp_top _).trans (filledWells.whole_top x a b))
    (fun v => map_comp_map_eq_constAt (face_comp_line _ _ _) (filledWells.beside_wall x a b v)
      insertion_comp_segalMorphism_one)
    (fun v => map_comp_map_eq_constAt (face_comp_line _ _ _) (filledWells.beside_wall x a b v)
      (Category.comp_id _))
    fun v => map_comp_map_eq_constAt (face_comp_line _ _ _) (filledWells.whole_wall x a b v)
      (Category.comp_id _)

@[reassoc]
theorem toLabelledWells_comp_state : toLabelledWells ≫ labelledWells.state x a b =
    filledWells.beside x a b ≫ (grids R).map (SegalGamma.segalMorphism 2 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _) :=
  rfl

@[reassoc]
theorem toLabelledWells_comp_floor : toLabelledWells ≫ labelledWells.floor x a b =
    filledWells.beside x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) :=
  rfl

@[reassoc]
theorem toLabelledWells_comp_sheet : toLabelledWells ≫ labelledWells.sheet x a b =
    filledWells.whole x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) :=
  rfl

end AdditionalLemmas.CircleCore

end
