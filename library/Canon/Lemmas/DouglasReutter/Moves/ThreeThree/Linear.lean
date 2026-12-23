/-
Linearity of the operations on cells.
-/
import Canon.Lemmas.DouglasReutter.Moves.Short

/-!
# Linearity of the operations on cells

In a prefusion 2-category whiskering and tensoring of cells and the trace of a cell are linear.

* `DouglasReutter.Moves.isLinearMap_pre`, `isLinearMap_post`, `isLinearMap_tensL`,
  `isLinearMap_tensR`: whiskering and tensoring.
* `DouglasReutter.Moves.isLinearMap_cellTrace_comp`: the trace of a composite.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k) {x y z : List B}

include h in
/-- Whiskering on the left is linear. -/
theorem isLinearMap_pre (u : M.Word x y) {p q : M.Word y z} :
    IsLinearMap k (Cell.pre u : Cell p q → Cell (u.append p) (u.append q)) := by
  have := h.locallyLinear
  constructor <;> intros <;>
    simp only [Cell.pre, LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]

include h in
/-- Whiskering on the right is linear. -/
theorem isLinearMap_post {p q : M.Word x y} (v : M.Word y z) :
    IsLinearMap k (fun α : Cell p q => α.post v) := by
  have := h.locallyLinear
  constructor <;> intros <;>
    simp only [Cell.post, LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]

omit [Bicategory.Strict B] in
/-- Transport along equalities of objects is linear. -/
theorem isLinearMap_homCast {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y} :
    IsLinearMap k ((homCast hX hY).map : (f ⟶ g) → _) := by
  subst hX hY
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

include h in
/-- Tensoring with lists on both sides is linear. -/
theorem isLinearMap_tens (l r : List B) {p q : M.Word x z} :
    IsLinearMap k (Cell.tens l r : Cell p q → Cell (p.tens l r) (q.tens l r)) := by
  constructor <;> intros <;>
    simp only [Cell.tens, SemistrictMonoidal.tensorBetween, Functor.comp_map, h.tensorRight_map_add,
      h.tensorRight_map_smul, h.tensorLeft_map_add, h.tensorLeft_map_smul,
      (isLinearMap_homCast (k := k) _ _).map_add, (isLinearMap_homCast (k := k) _ _).map_smul,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]

include h in
/-- Tensoring on the right is linear. -/
theorem isLinearMap_tensR (r : List B) {p q : M.Word x z} :
    IsLinearMap k (fun α : Cell p q => α.tensR r) :=
  isLinearMap_tens h [] r

include h in
/-- Tensoring on the left is linear. -/
theorem isLinearMap_tensL (l : List B) {p q : M.Word x z} :
    IsLinearMap k (fun α : Cell p q => α.tensL l) := by
  have key : ∀ {x' z' : List B} (hx : l ++ x ++ [] = x') (hz : l ++ z ++ [] = z')
      {p' q' : M.Word x' z'} (hp : (p.tens l []).cast hx hz = p')
      (hq : (q.tens l []).cast hx hz = q'),
      IsLinearMap k (fun α : Cell p q => ((α.tens l []).reindex hx hz).cast hp hq) := by
    intro x' z' hx hz p' q' hp hq
    subst hx hz hp hq
    exact isLinearMap_tens h l []
  exact key _ _ _ _

variable [IsAlgClosed k] {P : M.PlanarPivotal} (S : Pivotal P)

include h in
/-- The trace of a composite is linear in its middle cell. -/
theorem isLinearMap_cellTrace_comp {w w₁ w₂ : M.Word x z} (α : Cell w w₁) (β : Cell w₂ w) :
    IsLinearMap k (fun γ : Cell w₁ w₂ => cellTrace h S (α ≫ γ ≫ β)) := by
  constructor <;> intros <;>
    simp only [cellTrace, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, h.backTrace_add, h.backTrace_smul]
  · exact map_add h.endUnitEquiv _ _
  · exact map_smul h.endUnitEquiv _ _

end DouglasReutter.Moves
