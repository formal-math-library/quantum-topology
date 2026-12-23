/-
Rows moved along paths with pins moved vertex by vertex.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowCells

/-!
# Rows moved along paths

Choose once, for each path at a vertex and each pin at its start, a square which moves the pin
along the path.  Then a path of simplices from a pinned one is a path of pinned simplices to its
end with the moved pins, and the restriction of this path to a face depends on the path and the
pins of that face alone.  So two rows moved along paths with one restriction to an edge are
compared there by one cell.

## Main definitions and results

* `HigherCat.Bridge.moveFamily`, `HigherCat.Bridge.movePins`: the moved pins.
* `HigherCat.Bridge.moveFamily_levelMap`: **moves restrict to faces.**
* `FusionFieldTheory.CosliceTwo.SimplexFamily.CellFamily.ofMove`: the cells of a move.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.CellFamily.eqToHom_comp_at_ofMove`: **on an edge
  they depend on the path and the pins of the edge alone.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (lift fst snd)

noncomputable section

namespace HigherCat.Bridge

section Filler

variable {Z : SSet.{0}} [SSet.KanComplex Z] (π κ : Δ[1] ⟶ Z) {m : Z _⦋0⦌}
  (h₀ : intervalVertex 0 ≫ κ = intervalVertex 0 ≫ π) (h₁ : intervalVertex 1 ≫ κ = SSet.const m)

/-- The chosen square which moves a pin along a path. -/
def vertexFiller : Δ[1] ⊗ Δ[1] ⟶ Z :=
  (exists_vertexFiller π κ h₀ h₁).choose

/-- Its sides. -/
theorem vertexFiller_spec :
    pathSpace.incl Δ[1] 0 ≫ vertexFiller π κ h₀ h₁ = π ∧
      pathSpace.incl Δ[1] 1 ≫ vertexFiller π κ h₀ h₁ = SSet.const m ∧
        Δ[1] ◁ intervalVertex 0 ≫ vertexFiller π κ h₀ h₁ = fst _ _ ≫ κ :=
  (exists_vertexFiller π κ h₀ h₁).choose_spec

/-- It depends on the path and the pin alone. -/
theorem vertexFiller_congr {π' κ' : Δ[1] ⟶ Z} {m' : Z _⦋0⦌}
    {h₀' : intervalVertex 0 ≫ κ' = intervalVertex 0 ≫ π'}
    {h₁' : intervalVertex 1 ≫ κ' = SSet.const m'} (hπ : π = π') (hκ : κ = κ') (hm : m = m') :
    vertexFiller π κ h₀ h₁ = vertexFiller π' κ' h₀' h₁' := by
  subst hπ hκ hm
  rfl

end Filler

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  [SSet.KanComplex ((Y _⦋0⦌).obj (op ⦋0⦌))] {N : ℕ} {z z' : levelPoint Y N}
  (γ : Δ[1] ⟶ (Y _⦋N⦌).obj (op ⦋0⦌)) (h₀ : intervalVertex 0 ≫ γ = SSet.const z)
  (h₁ : intervalVertex 1 ≫ γ = SSet.const z') (Q : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) z)

omit [SSet.KanComplex ((Y _⦋0⦌).obj (op ⦋0⦌))] in
include h₀ in
/-- A pin starts where the path of its vertex does. -/
theorem path_start_eq_vertexPath (v : Fin (N + 1)) :
    intervalVertex 0 ≫ Q.path v =
      intervalVertex 0 ≫ γ ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ v).op).app (op ⦋0⦌) :=
  (Q.path_start v).trans (((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₀).trans (SSet.const_comp _ _))).symm)

/-- The pins moved along a path, as a family over it. -/
def moveFamily : VertexPathFamily (N := op ⦋N⦌) (a := op ⦋0⦌) γ where
  mark := Q.mark
  path v := vertexFiller _ _ (path_start_eq_vertexPath γ h₀ Q v) (Q.path_end v)
  path_start v := (vertexFiller_spec _ _ (path_start_eq_vertexPath γ h₀ Q v) (Q.path_end v)).1
  path_end v := (vertexFiller_spec _ _ (path_start_eq_vertexPath γ h₀ Q v) (Q.path_end v)).2.1

/-- The end of the parameter as a section. -/
theorem intervalVertex_comp_lift_one (i : Fin 2) :
    intervalVertex i ≫ lift (𝟙 (Δ[1] : SSet.{0}))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) =
      intervalVertex 1 ≫ pathSpace.incl Δ[1] i := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [pathSpace.incl, intervalVertex, SSet.comp_const]

/-- **The moved pins** at the end of the path. -/
def movePins : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) z' where
  mark := Q.mark
  path v := lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
    (moveFamily γ h₀ Q).path v
  path_start v := by
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (moveFamily γ h₀ Q).path v)
      (intervalVertex_comp_lift_one 0)).trans ((Category.assoc _ _ _).trans
        (congrArg (intervalVertex 1 ≫ ·) ((moveFamily γ h₀ Q).path_start v))))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₁).trans (SSet.const_comp _ _))
  path_end v := ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (moveFamily γ h₀ Q).path v)
    (intervalVertex_comp_lift_one 1)).trans ((Category.assoc _ _ _).trans
      (congrArg (intervalVertex 1 ≫ ·) ((moveFamily γ h₀ Q).path_end v))))).trans
        (SSet.comp_const _ _)

/-- A move starts at the given pins. -/
theorem intervalVertex_zero_moveFamily :
    intervalVertex 0 ≫ pinFamily (moveFamily γ h₀ Q) = SSet.const (pinPoint Q) :=
  const_comp_pinFamily _ _ Q h₀ rfl fun v ↦
    (vertexFiller_spec _ _ (path_start_eq_vertexPath γ h₀ Q v) (Q.path_end v)).2.2

/-- A move ends at the moved pins. -/
theorem intervalVertex_one_moveFamily :
    intervalVertex 1 ≫ pinFamily (moveFamily γ h₀ Q) =
      SSet.const (pinPoint (movePins γ h₀ h₁ Q)) := by
  refine const_comp_pinFamily _ _ (movePins γ h₀ h₁ Q) h₁ rfl fun v ↦ ?_
  refine Eq.trans (congrArg (· ≫ (moveFamily γ h₀ Q).path v) (?_ : _ = fst _ _ ≫
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)))) (Category.assoc _ _ _)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [intervalVertex, SSet.comp_const]

omit [SSet.KanComplex ((Y _⦋0⦌).obj (op ⦋0⦌))] in
/-- The path of a face at its vertices. -/
theorem comp_levelMap_vertexPath {M : ℕ} (θ : ⦋M⦌ ⟶ ⦋N⦌) (v : Fin (M + 1)) :
    (γ ≫ (Y.map θ.op).app (op ⦋0⦌)) ≫
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋M⦌ v).op).app (op ⦋0⦌) =
      γ ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ (θ.toOrderHom v)).op).app (op ⦋0⦌) :=
  (Category.assoc _ _ _).trans (congrArg (γ ≫ ·) (congrArg (fun t ↦ t.app (op ⦋0⦌))
    (Y.map_comp θ.op (SimplexCategory.const ⦋0⦌ ⦋M⦌ v).op)).symm)

/-- **Moves restrict to faces.** On a face the move is that of the path of the face and the pins
of its vertices. -/
theorem moveFamily_levelMap {M : ℕ} (θ : ⦋M⦌ ⟶ ⦋N⦌) {y : levelPoint Y M}
    {γ' : Δ[1] ⟶ (Y _⦋M⦌).obj (op ⦋0⦌)} (hγ : γ ≫ (Y.map θ.op).app (op ⦋0⦌) = γ')
    (h₀' : intervalVertex 0 ≫ γ' = SSet.const y) (R : VertexPaths (N := op ⦋M⦌) (a := op ⦋0⦌) y)
    (hm : ∀ v, Q.mark (θ.toOrderHom v) = R.mark v)
    (hp : ∀ v, Q.path (θ.toOrderHom v) = R.path v) :
    pinFamily (moveFamily γ h₀ Q) ≫ ((pinned Y).map θ.op).app (op ⦋0⦌) =
      pinFamily (moveFamily γ' h₀' R) := by
  subst hγ
  exact pinFamily_levelMap θ.op _ _ rfl hm fun v ↦ vertexFiller_congr _ _
    (path_start_eq_vertexPath γ h₀ Q _) (Q.path_end _)
    (h₀' := path_start_eq_vertexPath _ h₀' R v) (h₁' := R.path_end v)
    (comp_levelMap_vertexPath γ θ v).symm (hp v) (congrArg (degeneratePoint _) (hm v))

/-- The moved pins at a vertex depend on its path and pin alone. -/
theorem movePins_path_eq {M : ℕ} {y y' : levelPoint Y M} {γ' : Δ[1] ⟶ (Y _⦋M⦌).obj (op ⦋0⦌)}
    (h₀' : intervalVertex 0 ≫ γ' = SSet.const y) (h₁' : intervalVertex 1 ≫ γ' = SSet.const y')
    (R : VertexPaths (N := op ⦋M⦌) (a := op ⦋0⦌) y) {v : Fin (N + 1)} {w : Fin (M + 1)}
    (hγ : γ ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ v).op).app (op ⦋0⦌) =
      γ' ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋M⦌ w).op).app (op ⦋0⦌))
    (hm : Q.mark v = R.mark w) (hp : Q.path v = R.path w) :
    (movePins γ h₀ h₁ Q).path v = (movePins γ' h₀' h₁' R).path w :=
  congrArg (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ ·)
    (vertexFiller_congr _ _ (path_start_eq_vertexPath γ h₀ Q _) (Q.path_end _)
      (h₀' := path_start_eq_vertexPath γ' h₀' R w) (h₁' := R.path_end w) hγ hp
      (congrArg (degeneratePoint _) hm))

end HigherCat.Bridge

namespace FusionFieldTheory.CosliceTwo.SimplexFamily.CellFamily

open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  [SSet.KanComplex ((Y _⦋0⦌).obj (op ⦋0⦌))] {h : IsMarked (pinnedMark Y)} {N : ℕ}
  {z z' : levelPoint Y N} (γ : Δ[1] ⟶ (Y _⦋N⦌).obj (op ⦋0⦌))
  (h₀ : intervalVertex 0 ≫ γ = SSet.const z) (h₁ : intervalVertex 1 ≫ γ = SSet.const z')
  (Q : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) z)

/-- **The cells of a move** from a pinned row to the end of its path with the moved pins. -/
def ofMove :
    CellFamily h (ofPoint (pinPoint Q)) (ofPoint (pinPoint (movePins γ h₀ h₁ Q))) :=
  ofPath (pinFamily (moveFamily γ h₀ Q)) (intervalVertex_zero_moveFamily γ h₀ Q)
    (intervalVertex_one_moveFamily γ h₀ h₁ Q)

/-- The cells of a move are invertible. -/
theorem isIso_at_ofMove {p q : Fin (N + 1)} (hpq : p ≤ q) :
    IsIso ((ofMove (h := h) γ h₀ h₁ Q).at_ hpq) :=
  isIso_at_ofPath _ _ _ hpq

/-- **The cell of a move on an edge depends on the path and the pins of the edge alone.** -/
theorem eqToHom_comp_at_ofMove {x x' : levelPoint Y N} {γ' : Δ[1] ⟶ (Y _⦋N⦌).obj (op ⦋0⦌)}
    (h₀' : intervalVertex 0 ≫ γ' = SSet.const x) (h₁' : intervalVertex 1 ≫ γ' = SSet.const x')
    (Q' : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) x) {p q : Fin (N + 1)} (hpq : p ≤ q)
    (hγ : γ ≫ (Y.map (SimplexCategory.mkHom (twoChain hpq)).op).app (op ⦋0⦌) =
      γ' ≫ (Y.map (SimplexCategory.mkHom (twoChain hpq)).op).app (op ⦋0⦌))
    (hm : ∀ v, Q.mark (twoChain hpq v) = Q'.mark (twoChain hpq v))
    (hp : ∀ v, Q.path (twoChain hpq v) = Q'.path (twoChain hpq v))
    (ex : HoPoint.mk (hZ := h.isPinned.segal 1) ((ofPoint (pinPoint Q)).edge hpq) =
      HoPoint.mk ((ofPoint (pinPoint Q')).edge hpq))
    (ey : HoPoint.mk (hZ := h.isPinned.segal 1)
        ((ofPoint (pinPoint (movePins γ h₀ h₁ Q))).edge hpq) =
      HoPoint.mk ((ofPoint (pinPoint (movePins γ' h₀' h₁' Q'))).edge hpq)) :
    eqToHom ex ≫ (ofMove (h := h) γ' h₀' h₁' Q').at_ hpq =
      (ofMove (h := h) γ h₀ h₁ Q).at_ hpq ≫ eqToHom ey := by
  let θ := SimplexCategory.mkHom (twoChain hpq)
  let R : VertexPaths (N := op ⦋1⦌) (a := op ⦋0⦌) (levelMap θ z) :=
    { mark := fun v ↦ Q.mark (θ.toOrderHom v)
      path := fun v ↦ Q.path (θ.toOrderHom v)
      path_start := fun v ↦ (Q.path_start _).trans (congrArg SSet.const
        (congrArg (fun t ↦ (t.app (op ⦋0⦌)).app (op ⦋0⦌) z) (Y.map_comp θ.op
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)))
      path_end := fun v ↦ Q.path_end _ }
  have hr : intervalVertex 0 ≫ γ ≫ (Y.map θ.op).app (op ⦋0⦌) = SSet.const (levelMap θ z) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans (SSet.const_comp _ _))
  refine eqToHom_comp_at_ofPath _ _ _ _ hpq ?_ ex ey
  exact (moveFamily_levelMap γ h₀ Q θ rfl hr R (fun _ ↦ rfl) fun _ ↦ rfl).trans
    (moveFamily_levelMap γ' h₀' Q' θ hγ.symm hr R (fun v ↦ (hm v).symm) fun v ↦ (hp v).symm).symm

end FusionFieldTheory.CosliceTwo.SimplexFamily.CellFamily
