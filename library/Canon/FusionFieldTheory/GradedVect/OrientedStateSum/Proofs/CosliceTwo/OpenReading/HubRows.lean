/-
The rows of lines of a truncation in the hub.
-/
import Canon.HigherCat.Truncation
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedHub
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RectangleValues

/-!
# Rows in the hub

A line with ends at units of a truncation is a cell of the hub with no steps in the last
direction.  So at a rectangle it gives the cell of its part on the lower side, degenerate in that
direction, naturally in the rectangle and in the map of units.  These are the values of the lines
at the rectangles, and they are natural in squares.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.hubRow`: the cell of a part of a line, with `hubRow_map` and
  `map_hubRow`.
* `FusionFieldTheory.CosliceTwo.hubRows`: **the values of the lines at the rectangles.**
* `FusionFieldTheory.CosliceTwo.rectangleValues_hubRows`, `hubRows_relHomMap`: their values and
  their naturality.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Three maps of homotopy fibre products composed. -/
theorem hoPullback_map_comp_three {A B D A₁ B₁ D₁ A₂ B₂ D₂ A₃ B₃ D₃ : SSet.{0}}
    {f : A ⟶ D} {g : B ⟶ D} {f₁ : A₁ ⟶ D₁} {g₁ : B₁ ⟶ D₁} {f₂ : A₂ ⟶ D₂} {g₂ : B₂ ⟶ D₂}
    {f₃ : A₃ ⟶ D₃} {g₃ : B₃ ⟶ D₃} {a : A ⟶ A₁} {b : B ⟶ B₁} {c : D ⟶ D₁}
    {h : f ≫ c = a ≫ f₁} {k : g ≫ c = b ≫ g₁} {a' : A₁ ⟶ A₂} {b' : B₁ ⟶ B₂} {c' : D₁ ⟶ D₂}
    {h' : f₁ ≫ c' = a' ≫ f₂} {k' : g₁ ≫ c' = b' ≫ g₂} {a'' : A₂ ⟶ A₃} {b'' : B₂ ⟶ B₃}
    {c'' : D₂ ⟶ D₃} {h'' : f₂ ≫ c'' = a'' ≫ f₃} {k'' : g₂ ≫ c'' = b'' ≫ g₃} {α : A ⟶ A₃}
    {β : B ⟶ B₃} {γ : D ⟶ D₃} {hα : f ≫ γ = α ≫ f₃} {hβ : g ≫ γ = β ≫ g₃}
    (ea : a ≫ a' ≫ a'' = α) (eb : b ≫ b' ≫ b'' = β) (ec : c ≫ c' ≫ c'' = γ) :
    hoPullback.map a b c h k ≫ hoPullback.map a' b' c' h' k' ≫ hoPullback.map a'' b'' c'' h'' k'' =
      hoPullback.map α β γ hα hβ := by
  rw [hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ ea eb ec

/-- Two commuting squares of maps of homotopy fibre products. -/
theorem hoPullback_map_comp_square {A B D A₁ B₁ D₁ A₂ B₂ D₂ A₃ B₃ D₃ : SSet.{0}}
    {f : A ⟶ D} {g : B ⟶ D} {f₁ : A₁ ⟶ D₁} {g₁ : B₁ ⟶ D₁} {f₂ : A₂ ⟶ D₂} {g₂ : B₂ ⟶ D₂}
    {f₃ : A₃ ⟶ D₃} {g₃ : B₃ ⟶ D₃} {a : A ⟶ A₁} {b : B ⟶ B₁} {c : D ⟶ D₁}
    {h : f ≫ c = a ≫ f₁} {k : g ≫ c = b ≫ g₁} {a' : A₁ ⟶ A₃} {b' : B₁ ⟶ B₃} {c' : D₁ ⟶ D₃}
    {h' : f₁ ≫ c' = a' ≫ f₃} {k' : g₁ ≫ c' = b' ≫ g₃} {x : A ⟶ A₂} {y : B ⟶ B₂} {z : D ⟶ D₂}
    {hx : f ≫ z = x ≫ f₂} {kx : g ≫ z = y ≫ g₂} {x' : A₂ ⟶ A₃} {y' : B₂ ⟶ B₃} {z' : D₂ ⟶ D₃}
    {hx' : f₂ ≫ z' = x' ≫ f₃} {kx' : g₂ ≫ z' = y' ≫ g₃}
    (ea : a ≫ a' = x ≫ x') (eb : b ≫ b' = y ≫ y') (ec : c ≫ c' = z ≫ z') :
    hoPullback.map a b c h k ≫ hoPullback.map a' b' c' h' k' =
      hoPullback.map x y z hx kx ≫ hoPullback.map x' y' z' hx' kx' := by
  rw [hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ ea eb ec

/-- The index of the cell of the part of a line on the second entry of a pair. -/
def hubRowIndex (e : SimplexCategory) (K : Fin 2 → SimplexCategory) {n : SimplexCategory}
    (g : K 1 ⟶ n) :
    (consFunctor 2).obj (e, hubPlace.obj K) ⟶
      (appendZeroFunctor 2 1).obj ((consFunctor 1).obj (e, lineLevel n)) :=
  fun i ↦ match i with
    | 0 => 𝟙 e
    | 1 => g
    | 2 => SimplexCategory.const (K 0) ⦋0⦌ 0

/-- The indices are natural in the ends, in the pair and in the line. -/
theorem hubRowIndex_comp {e e' : SimplexCategory} (c : e' ⟶ e) {K K' : Fin 2 → SimplexCategory}
    (φ : K' ⟶ K) {n n' : SimplexCategory} (g : K 1 ⟶ n) (d : n ⟶ n') :
    (consFunctor 2).map ((c, hubPlace.map φ) : (e', hubPlace.obj K') ⟶ (e, hubPlace.obj K)) ≫
        hubRowIndex e K g ≫
          (appendZeroFunctor 2 1).map ((consFunctor 1).map
            ((𝟙 e, lineHom d) : (e, lineLevel n) ⟶ (e, lineLevel n'))) =
      hubRowIndex e' K' (φ 1 ≫ g ≫ d) ≫
        (appendZeroFunctor 2 1).map ((consFunctor 1).map
          ((c, 𝟙 (lineLevel n')) : (e', lineLevel n') ⟶ (e, lineLevel n'))) :=
  funext fun i ↦ by
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The units of a square, on both ends. -/
theorem curryMap_tensorHom_square {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{0} (n + 1)}
    {u : U ⟶ X} {u' : U' ⟶ X'} {a : U ⟶ U'} {b : X ⟶ X'} (w : u ≫ b = a ≫ u') :
    ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)) ≫
        ((curryMap b).app (op ⦋0⦌) ⊗ₘ (curryMap b).app (op ⦋0⦌)) =
      ((curryMap a).app (op ⦋0⦌) ⊗ₘ (curryMap a).app (op ⦋0⦌)) ≫
        ((curryMap u').app (op ⦋0⦌) ⊗ₘ (curryMap u').app (op ⦋0⦌)) := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← NatTrans.comp_app,
    ← NatTrans.comp_app, ← curryMap_comp, ← curryMap_comp, w]

variable {U X U' X' : NUpleSimplicialSpace.{0} 3}

/-- The truncated diagram. -/
abbrev truncated (U : NUpleSimplicialSpace.{0} 3) : NUpleSimplicialSpace.{0} 2 :=
  (appendZeroFunctor 2 1).op ⋙ U

/-- The truncated map. -/
abbrev truncatedMap (u : U ⟶ X) : truncated U ⟶ truncated X :=
  Functor.whiskerLeft (appendZeroFunctor 2 1).op u

/-- A truncated cell of the part of a line. -/
def rowCell (U : NUpleSimplicialSpace.{0} 3) (e : SimplexCategory)
    (K : Fin 2 → SimplexCategory) {n : SimplexCategory} (g : K 1 ⟶ n) :
    ((truncated U).curry.obj (op e)).obj (op (lineLevel n)) ⟶
      (U.curry.obj (op e)).obj (op (hubPlace.obj K)) :=
  U.map (hubRowIndex e K g).op

/-- Cells of parts are natural in the ends. -/
theorem rowCell_curry (U : NUpleSimplicialSpace.{0} 3) {e e' : SimplexCategory} (c : e' ⟶ e)
    (K : Fin 2 → SimplexCategory) {n : SimplexCategory} (g : K 1 ⟶ n) :
    ((truncated U).curry.map c.op).app (op (lineLevel n)) ≫ rowCell U e' K g =
      rowCell U e K g ≫ (U.curry.map c.op).app (op (hubPlace.obj K)) := by
  refine (U.map_comp _ _).symm.trans (Eq.trans (congrArg U.map (Quiver.Hom.unop_inj
    (funext fun i ↦ ?_))) (U.map_comp _ _))
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- Cells of parts are natural in the pair and in the line. -/
theorem rowCell_map (U : NUpleSimplicialSpace.{0} 3) (e : SimplexCategory)
    {K K' : Fin 2 → SimplexCategory} (φ : K' ⟶ K) {n n' : SimplexCategory} (g : K 1 ⟶ n)
    (d : n ⟶ n') :
    ((truncated U).curry.obj (op e)).map (lineHom d).op ≫ rowCell U e K g ≫
        (U.curry.obj (op e)).map (hubPlace.map φ).op =
      rowCell U e K' (φ 1 ≫ g ≫ d) := by
  refine (congrArg (_ ≫ ·) (U.map_comp _ _).symm).trans ((U.map_comp _ _).symm.trans
    (congrArg U.map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- Cells of parts are natural in the diagram. -/
theorem rowCell_natural (a : U ⟶ U') (e : SimplexCategory) (K : Fin 2 → SimplexCategory)
    {n : SimplexCategory} (g : K 1 ⟶ n) :
    ((curryMap (truncatedMap a)).app (op e)).app (op (lineLevel n)) ≫ rowCell U' e K g =
      rowCell U e K g ≫ ((curryMap a).app (op e)).app (op (hubPlace.obj K)) :=
  (a.naturality (hubRowIndex e K g).op).symm

variable (u : U ⟶ X)

/-- Cells of parts commute with the ends. -/
theorem rowCell_ends (X : NUpleSimplicialSpace.{0} 3) (K : Fin 2 → SimplexCategory)
    {n : SimplexCategory} (g : K 1 ⟶ n) :
    (ends (n := 1) (truncated X)).app (op (lineLevel n)) ≫
        (rowCell X ⦋0⦌ K g ⊗ₘ rowCell X ⦋0⦌ K g) =
      rowCell X ⦋1⦌ K g ≫ (ends (n := 2) X).app (op (hubPlace.obj K)) := by
  let k := op (lineLevel n)
  let k' := op (hubPlace.obj K)
  change CartesianMonoidalCategory.lift
      (((truncated X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
      (((truncated X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k) ≫ _ =
    _ ≫ CartesianMonoidalCategory.lift ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k')
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k')
  exact lift_comp_tensorHom (rowCell_curry X (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) K g)
    (rowCell_curry X (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) K g)

/-- Cells of parts commute with the units. -/
theorem rowCell_units (K : Fin 2 → SimplexCategory) {n : SimplexCategory} (g : K 1 ⟶ n) :
    ((curryMap (truncatedMap u)).app (op ⦋0⦌) ⊗ₘ (curryMap (truncatedMap u)).app (op ⦋0⦌)).app
        (op (lineLevel n)) ≫ (rowCell X ⦋0⦌ K g ⊗ₘ rowCell X ⦋0⦌ K g) =
      (rowCell U ⦋0⦌ K g ⊗ₘ rowCell U ⦋0⦌ K g) ≫
        ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op (hubPlace.obj K)) :=
  tensorHom_comp_congr (rowCell_natural u ⦋0⦌ K g)

/-- **The cell of the hub of a part of a line.** -/
def hubRow (K : Fin 2 → SimplexCategory) {n : SimplexCategory} (g : K 1 ⟶ n) :
    (lineDiagram (truncatedMap u)).obj (op n) ⟶ (hubPlace.op ⋙ relHom u).obj (op K) :=
  hoPullback.map (rowCell X ⦋1⦌ K g) (rowCell U ⦋0⦌ K g ⊗ₘ rowCell U ⦋0⦌ K g)
    (rowCell X ⦋0⦌ K g ⊗ₘ rowCell X ⦋0⦌ K g) (rowCell_ends X K g) (rowCell_units u K g)

variable {u}

/-- Cells of parts of lines are natural in the pair and in the line. -/
theorem map_hubRow {K K' : Fin 2 → SimplexCategory} (φ : K' ⟶ K) {n n' : SimplexCategory}
    (g : K 1 ⟶ n) (d : n ⟶ n') :
    (lineDiagram (truncatedMap u)).map d.op ≫ hubRow u K g ≫
        (hubPlace.op ⋙ relHom u).map φ.op = hubRow u K' (φ 1 ≫ g ≫ d) := by
  have hU := rowCell_map U ⦋0⦌ φ g d
  have hX := rowCell_map X ⦋0⦌ φ g d
  apply hoPullback_map_comp_three (rowCell_map X ⦋1⦌ φ g d)
  · exact (congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _)).trans
      ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) hU hU))
  · exact (congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _)).trans
      ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) hX hX))
  exacts [((ends (n := 1) (truncated X)).naturality _).symm,
    (((curryMap (truncatedMap u)).app (op ⦋0⦌) ⊗ₘ
      (curryMap (truncatedMap u)).app (op ⦋0⦌)).naturality _).symm,
    ((ends (n := 2) X).naturality _).symm,
    (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).naturality _).symm]

/-- A shorter line, read on a part. -/
theorem lineMap_hubRow (K : Fin 2 → SimplexCategory) {n n' : SimplexCategory} (g : K 1 ⟶ n)
    (d : n ⟶ n') : (lineDiagram (truncatedMap u)).map d.op ≫ hubRow u K g = hubRow u K (g ≫ d) := by
  have h := map_hubRow (u := u) (𝟙 K) g d
  rw [op_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h.trans (congrArg (hubRow u K) (Category.id_comp _))

/-- A smaller pair, read on a part. -/
theorem hubRow_map {K K' : Fin 2 → SimplexCategory} (φ : K' ⟶ K) {n : SimplexCategory}
    (g : K 1 ⟶ n) :
    hubRow u K g ≫ (hubPlace.op ⋙ relHom u).map φ.op = hubRow u K' (φ 1 ≫ g) := by
  have h := map_hubRow (u := u) φ g (𝟙 n)
  rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h

variable (u)

/-- The rows of lines at the rectangles, as a map of diagrams of pairs. -/
def hubRowsPairs : rectangles (lineDiagram (truncatedMap u)) ⟶ hubPlace.op ⋙ relHom u where
  app K := hubRow u K.unop (lowerSide (K.unop 0) (K.unop 1))
  naturality K K' φ := by
    refine (lineMap_hubRow K'.unop _ _).trans (Eq.trans ?_
      (hubRow_map φ.unop (lowerSide (K.unop 0) (K.unop 1))).symm)
    exact congrArg (hubRow u K'.unop) (lowerSide_joinDesc _ _
      ((isBelow_sides (K.unop 0) (K.unop 1)).precomp (φ.unop 0) (φ.unop 1)))

/-- **The values of the lines at the rectangles.** -/
def hubRows : lineDiagram (truncatedMap u) ⟶ values (hubPlace.op ⋙ relHom u) :=
  toValues (hubRowsPairs u)

/-- **Their values are the cells of the lower sides.** -/
theorem rectangleValues_hubRows {W : SSet.{0}} {n a b : SimplexCategory}
    (x : W ⟶ (lineDiagram (truncatedMap u)).obj (op n)) (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    (rectangleValues (x ≫ (hubRows u).app (op n))).map f g h =
      x ≫ hubRow u (pairIndex a b) g := by
  refine (rectangleValues_toValues _ x f g h).trans (congrArg (x ≫ ·) ?_)
  exact (lineMap_hubRow (pairIndex a b) _ _).trans
    (congrArg (hubRow u (pairIndex a b)) (lowerSide_joinDesc _ _ _))

variable {u} {u' : U' ⟶ X'} {a : U ⟶ U'} {b : X ⟶ X'} (w : u ≫ b = a ≫ u')

/-- Cells of parts of lines are natural in squares. -/
theorem hubRow_relHomMap (K : Fin 2 → SimplexCategory) {n : SimplexCategory} (g : K 1 ⟶ n)
    (w' : truncatedMap u ≫ truncatedMap b = truncatedMap a ≫ truncatedMap u') :
    (lineDiagramMap (truncatedMap a) (truncatedMap b) w').app (op n) ≫ hubRow u' K g =
      hubRow u K g ≫ (relHomMap a b w).app (op (hubPlace.obj K)) :=
by
  apply hoPullback_map_comp_square (rowCell_natural b ⦋1⦌ K g)
  · exact (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·)
      (rowCell_natural a ⦋0⦌ K g) (rowCell_natural a ⦋0⦌ K g)).trans
        (tensorHom_comp_tensorHom _ _ _ _).symm)
  · exact (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·)
      (rowCell_natural b ⦋0⦌ K g) (rowCell_natural b ⦋0⦌ K g)).trans
        (tensorHom_comp_tensorHom _ _ _ _).symm)
  exacts [NatTrans.congr_app (ends_comp_tensorHom (truncatedMap b)) _,
    NatTrans.congr_app (curryMap_tensorHom_square w') _,
    NatTrans.congr_app (ends_comp_tensorHom b) _,
    NatTrans.congr_app (curryMap_tensorHom_square w) _]

/-- **The values of lines are natural in squares.** -/
theorem hubRows_relHomMap
    (w' : truncatedMap u ≫ truncatedMap b = truncatedMap a ≫ truncatedMap u') :
    lineDiagramMap (truncatedMap a) (truncatedMap b) w' ≫ hubRows u' =
      toValues (hubRowsPairs u ≫ Functor.whiskerLeft hubPlace.op (relHomMap a b w)) := by
  refine (comp_toValues _ _).trans (congrArg toValues ?_)
  exact NatTrans.ext (funext fun K ↦ hubRow_relHomMap w K.unop _ w')

end FusionFieldTheory.CosliceTwo
