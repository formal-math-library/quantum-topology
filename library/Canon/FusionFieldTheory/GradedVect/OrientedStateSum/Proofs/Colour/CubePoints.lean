/-
Slabs and triangles of squares as data of two edges.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CubeCells
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.TriangleChains

/-!
# Slabs between boxes as data of two edges

A cell of a target is read at an index through operators of its two directions. A slab with a
triangle of squares closing it, whose first face stands still at an edge out of the unit and whose
columns stand still, is so read as the data of two edges of the undercategory.

## Main definitions and results

* `FusionFieldTheory.Codiagonal.readCell`: a cell read at an index.
* `FusionFieldTheory.Codiagonal.exists_cubeCells`: **the data of two edges.**
-/

open CategoryTheory Simplicial Opposite
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Local (Index vertexIndex)
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {K : SSet.{0}} {m a b a' b' : ℕ}
  {q q' : Fin 2 → SimplexCategory}

/-- An index mapped to the index of cells by its two entries. -/
def toCell (f : q 0 ⟶ ⦋a⦌) (g : q 1 ⟶ ⦋b⦌) : q ⟶ cellIndex a b :=
  fun i => match i with
  | (0 : Fin 2) => f
  | (1 : Fin 2) => g

/-- A cell read at an index. -/
def readCell (f : q 0 ⟶ ⦋a⦌) (g : q 1 ⟶ ⦋b⦌)
    (z : K ⟶ (Functor.uncurry.obj C).obj (Index.mk m (cellIndex a b))) :
    K ⟶ (C.obj (m : SegalGamma)).obj (op q) :=
  z ≫ (Functor.uncurry.obj C).map (vertexIndex m (toCell f g))

/-- A cell read through operators is their image read. -/
theorem readCell_comp (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) {f : q 0 ⟶ ⦋a⦌} {g : q 1 ⟶ ⦋b⦌}
    {f' : q' 0 ⟶ ⦋a'⦌} {g' : q' 1 ⟶ ⦋b'⦌} (h : q' ⟶ q) (hf : f' ≫ θ = h 0 ≫ f)
    (hg : g' ≫ θ' = h 1 ≫ g)
    (z : K ⟶ (Functor.uncurry.obj C).obj (Index.mk m (cellIndex a b))) :
    readCell f g z ≫ (C.obj (m : SegalGamma)).map h.op =
      readCell f' g' (z ≫ (Functor.uncurry.obj C).map (cellMap m θ θ')) := by
  have e : (C.obj (m : SegalGamma)).map h.op =
      (Functor.uncurry.obj C).map (vertexIndex m h) := by
    change _ = (C.map (𝟙 _)).app _ ≫ _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl
  refine (congrArg (readCell f g z ≫ ·) e).trans ((Category.assoc _ _ _).trans (Eq.trans ?_
    (Category.assoc _ _ _).symm))
  refine congrArg (z ≫ ·) (((Functor.uncurry.obj C).map_comp _ _).symm.trans
    ((congrArg (Functor.uncurry.obj C).map ?_).trans ((Functor.uncurry.obj C).map_comp _ _)))
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i => ?_))
  fin_cases i
  exacts [hf.symm, hg.symm]

/-- **The data of two edges.** A slab whose first face stands still at an edge out of the unit,
with a triangle of squares on its middle face whose columns stand still. -/
theorem exists_cubeCells
    (Θ : K ⟶ (Functor.uncurry.obj C).obj (Index.mk m (cellIndex 2 1)))
    (τ : K ⟶ (Functor.uncurry.obj C).obj (Index.mk m (cellIndex 1 2)))
    (F : K ⟶ (Functor.uncurry.obj C).obj (Index.mk m (cellIndex 1 0)))
    (x : Fin 2 → (K ⟶ (Functor.uncurry.obj C).obj (Index.mk m (cellIndex 0 0))))
    (p : K ⟶ (C.obj (0 : ℕ)).obj (op pointIndex))
    (h₂ : Θ ≫ (Functor.uncurry.obj C).map (cellMap m (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)) =
      F ≫ (Functor.uncurry.obj C).map (cellMap m (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1))))
    (hF : F ≫ (Functor.uncurry.obj C).map
      (cellMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)) = x 0)
    (hp : readCell (q := colLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (x 0) =
      p ≫ (unitColumn C).app (Index.mk m (pairIndex ⦋0⦌ ⦋0⦌)))
    (hτ : τ ≫ (Functor.uncurry.obj C).map (cellMap m (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3))) =
      Θ ≫ (Functor.uncurry.obj C).map (cellMap m (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)))
    (hτc : ∀ i : Fin 2, τ ≫ (Functor.uncurry.obj C).map
        (cellMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋2⦌)) =
      x i ≫ (Functor.uncurry.obj C).map
        (cellMap m (𝟙 ⦋0⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0))) :
    ∃ c : CubeCells C m K,
      c.cube = readCell (q := shiftLevels.obj (pairIndex ⦋1⦌ ⦋1⦌)) (𝟙 ⦋2⦌) (𝟙 ⦋1⦌) Θ ∧
      c.triangle = readCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋2⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋2⦌) τ ∧
      c.start = readCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) F ∧
      c.column = readCell (q := pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (x 1) ∧
      c.point = p := by
  let qS := shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)
  let qC := colLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)
  let qQ := shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)
  let qT := shiftLevels.obj (pairIndex ⦋0⦌ ⦋2⦌)
  let qK := shiftLevels.obj (pairIndex ⦋1⦌ ⦋1⦌)
  let cube := readCell (q := qK) (𝟙 ⦋2⦌) (𝟙 ⦋1⦌) Θ
  let triangle := readCell (q := qT) (𝟙 ⦋1⦌) (𝟙 ⦋2⦌) τ
  let start := readCell (q := qS) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) F
  let column := readCell (q := pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (x 1)
  let Q : (K ⟶ (Functor.uncurry.obj C).obj (Index.mk m (cellIndex 1 1))) →
      (K ⟶ (C.obj (m : SegalGamma)).obj (op qQ)) := readCell (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
  have start_head : start ≫ (C.obj (m : SegalGamma)).map (shiftHead.app _).op =
      p ≫ (unitColumn C).app (Index.mk m (pairIndex ⦋0⦌ ⦋0⦌)) :=
    (readCell_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌) (q' := qC) (f' := 𝟙 ⦋0⦌)
      (g' := 𝟙 ⦋0⦌) (shiftHead.app (pairIndex ⦋0⦌ ⦋0⦌)) (by rfl) (by rfl) F).trans
        ((congrArg (readCell (q := qC) _ _) hF).trans hp)
  have cube_start : cube ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map
      (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌))).op =
      start ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).op := by
    refine (readCell_comp (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) (q' := qQ) (f' := 𝟙 ⦋1⦌)
      (g' := 𝟙 ⦋1⦌) (shiftLevels.map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌)))
      ?_ (by rfl) Θ).trans ((congrArg Q h₂).trans (Eq.symm ?_))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by
        change Fin 2 at k; fin_cases k <;> rfl))
    refine readCell_comp (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1)) (q' := qQ) (f' := 𝟙 ⦋1⦌)
      (g' := 𝟙 ⦋1⦌) (shiftLevels.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
      ?_ (SimplexCategory.isTerminalZero.hom_ext _ _) F
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by
      change Fin 2 at k; fin_cases k <;> rfl))
  have triangle_face : triangle ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map
      (pairHom (𝟙 ⦋0⦌) (SimplexCategory.δ (2 : Fin 3)))).op =
      cube ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌))).op := by
    refine (readCell_comp (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3)) (q' := qQ) (f' := 𝟙 ⦋1⦌)
      (g' := 𝟙 ⦋1⦌) (shiftLevels.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.δ (2 : Fin 3))))
      ?_ (by rfl) τ).trans ((congrArg Q hτ).trans (Eq.symm ?_))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by
        change Fin 2 at k; fin_cases k <;> rfl))
    refine readCell_comp (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) (q' := qQ) (f' := 𝟙 ⦋1⦌)
      (g' := 𝟙 ⦋1⦌) (shiftLevels.map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)))
      ?_ (by rfl) Θ
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by
      change Fin 2 at k; fin_cases k <;> rfl))
  have triangle_head : triangle ≫ (C.obj (m : SegalGamma)).map (shiftHead.app _).op =
      p ≫ (unitColumn C).app (Index.mk m (pairIndex ⦋0⦌ ⦋2⦌)) := by
    refine (readCell_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋2⦌)
      (q' := colLevels.obj (pairIndex ⦋0⦌ ⦋2⦌)) (f' := 𝟙 ⦋0⦌) (g' := 𝟙 ⦋2⦌)
      (shiftHead.app (pairIndex ⦋0⦌ ⦋2⦌)) (by rfl) (by rfl) τ).trans
        ((congrArg (readCell (q := colLevels.obj (pairIndex ⦋0⦌ ⦋2⦌)) _ _) (hτc 0)).trans ?_)
    refine (readCell_comp (𝟙 ⦋0⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) (q := qC) (f := 𝟙 ⦋0⦌)
      (g := 𝟙 ⦋0⦌) (colLevels.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)))
      (SimplexCategory.isTerminalZero.hom_ext _ _) (SimplexCategory.isTerminalZero.hom_ext _ _)
      (x 0)).symm.trans ?_
    exact (congrArg (· ≫ _) hp).trans ((Category.assoc _ _ _).trans
      (congrArg (p ≫ ·) (unitColumn_map _)))
  have triangle_tail : triangle ≫ (C.obj (m : SegalGamma)).map (shiftTail.app _).op =
      column ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app (pairIndex ⦋0⦌ ⦋2⦌)).op := by
    refine (readCell_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋2⦌)
      (q' := pairIndex ⦋0⦌ ⦋2⦌) (f' := 𝟙 ⦋0⦌) (g' := 𝟙 ⦋2⦌)
      (shiftTail.app (pairIndex ⦋0⦌ ⦋2⦌)) ?_ (by rfl) τ).trans
        ((congrArg (readCell (q := pairIndex ⦋0⦌ ⦋2⦌) _ _) (hτc 1)).trans
          (readCell_comp (𝟙 ⦋0⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) (q := pairIndex ⦋0⦌ ⦋0⦌)
            (f := 𝟙 ⦋0⦌) (g := 𝟙 ⦋0⦌) (rowCollapse.app (pairIndex ⦋0⦌ ⦋2⦌))
            (SimplexCategory.isTerminalZero.hom_ext _ _)
            (SimplexCategory.isTerminalZero.hom_ext _ _) (x 1)).symm)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by
      change Fin 1 at k; fin_cases k; rfl))
  exact ⟨⟨cube, triangle, start, column, p, start_head, cube_start, triangle_face,
    triangle_head, triangle_tail⟩, rfl, rfl, rfl, rfl, rfl⟩

end FusionFieldTheory.Codiagonal

end
