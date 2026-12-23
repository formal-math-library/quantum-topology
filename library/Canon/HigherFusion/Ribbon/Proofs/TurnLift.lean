import Canon.HigherFusion.Ribbon.Proofs.TurnApp
import Canon.HigherFusion.Ribbon.Proofs.TurnLiftCheck

/-!
# The lift of the turn

Where turns exist at the cells over a point with one level in the last direction the components
are turns everywhere, as every operator from a cell of one gap and one height factors through such
a cell after a restriction to a vertex.  So they are stable under pulling back and form a morphism
to the restriction along the loop of one turn, which lifts it.

## Main definitions

* `HigherFusion.turnHom`: the morphism.

## Main results

* `HigherFusion.isTurn_turnApp`: the components are turns.
* `HigherFusion.hasLoopLift_of_split`: the turn lifts.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

section LevelCells

variable (e : BoxCell) (k : Fin (e.cell.dim + 1)) (t : Fin (e.cell.len 2 + 1))

/-- The indices of all intervals of the first two directions at one position in the last. -/
def levelSelection : ∀ i : Fin 3, Fin ((![e.cell.len 0, e.cell.len 1, 0] : Fin 3 → ℕ) i + 1) →o
    Fin (e.cell.len i + 1)
  | 0 => OrderHom.id
  | 1 => OrderHom.id
  | 2 => OrderHom.const _ t

/-- It selects different intervals. -/
theorem levelSelection_injective : ∀ i, Function.Injective (levelSelection e t i)
  | 0 => fun _ _ h => h
  | 1 => fun _ _ h => h
  | 2 => fun a b _ => Subsingleton.elim (α := Fin 1) a b

/-- The cell at a vertex and a position in the last direction. -/
abbrev levelCell : BoxCell :=
  (e.param (OrderHom.const (Fin 1) k)).select (levelSelection e t) (levelSelection_injective e t)

/-- Its operator. -/
abbrev levelCellOperator : levelCell e k t ⟶ e :=
  (e.param (OrderHom.const (Fin 1) k)).selectOperator (levelSelection e t)
    (levelSelection_injective e t) ≫ restrictOperator e.cell (OrderHom.const (Fin 1) k)

/-- It carries unit squares to unit squares. -/
theorem keepsSquares_levelCellOperator : KeepsSquares (levelCellOperator e k t) :=
  keepsSquares_of_index fun i hi j => by
    fin_cases i <;> first | rfl | exact absurd rfl hi

end LevelCells

/-- An operator from a cell over a point with one height factors through the cell at a vertex and
a position. -/
theorem exists_toLevelCell {c e : BoxCell} (hd : c.cell.dim = 0) (h2 : c.cell.len 2 = 0)
    (u : c ⟶ e) :
    ∃ (k : Fin (e.cell.dim + 1)) (t : Fin (e.cell.len 2 + 1)) (v : c ⟶ levelCell e k t),
      v ≫ levelCellOperator e k t = u := by
  have hs : ∀ p : Fin (c.cell.dim + 1), p = 0 := fun p => Fin.ext (by have := p.isLt; simp; omega)
  have ht : ∀ j : Fin (c.cell.len 2 + 1), j = 0 := fun j =>
    Fin.ext (by have := j.isLt; simp; omega)
  let k := u.1.1 0
  have hk : (OrderHom.const (Fin 1) k).comp (OrderHom.const (Fin (c.cell.dim + 1)) (0 : Fin 1)) =
      u.1.1 := OrderHom.ext _ _ (funext fun p => (congrArg u.1.1 (hs p)).symm)
  let u₁ : c ⟶ e.param (OrderHom.const (Fin 1) k) :=
    ⟨(OrderHom.const _ (0 : Fin 1), u.1.2), fun i j p => by
      have hp : ExtSimplex.map (OrderHom.const (Fin 1) k)
          (ExtSimplex.map (OrderHom.const (Fin (c.cell.dim + 1)) (0 : Fin 1)) p) =
            ExtSimplex.map u.1.1 p := by
        rw [← ExtSimplex.map_comp, ← OrderHom.comp_coe, hk]
      change (e.cell.I i).a (u.1.2 i j) (ExtSimplex.map (OrderHom.const (Fin 1) k)
          (ExtSimplex.map (OrderHom.const (Fin (c.cell.dim + 1)) (0 : Fin 1)) p)) ≤ _ ∧
        _ ≤ (e.cell.I i).b (u.1.2 i j) (ExtSimplex.map (OrderHom.const (Fin 1) k)
          (ExtSimplex.map (OrderHom.const (Fin (c.cell.dim + 1)) (0 : Fin 1)) p))
      rw [hp]
      exact u.2 i j p⟩
  let w : ∀ i : Fin 3,
      Fin (c.cell.len i + 1) →o Fin ((![e.cell.len 0, e.cell.len 1, 0] : Fin 3 → ℕ) i + 1)
    | 0 => u.1.2 0
    | 1 => u.1.2 1
    | 2 => OrderHom.const _ 0
  have hw : ∀ i, (levelSelection e (u.1.2 2 0) i).comp (w i) = u.1.2 i := fun i => by
    fin_cases i
    exacts [rfl, rfl, OrderHom.ext _ _ (funext fun j => (congrArg (u.1.2 2) (ht j)).symm)]
  refine ⟨k, u.1.2 2 0, BoxCell.toSelect u₁ w hw, ?_⟩
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (BoxCell.toSelect_comp u₁ w hw)).trans ?_)
  exact Subtype.ext (Prod.ext hk rfl)

/-- Pullbacks along the inclusion of a vertex are equal only for equal morphisms. -/
theorem eq_of_pullShift_restrictOperator {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0}}
    {P : BoxCellᵒᵖ ⥤ Type} (φ : PseudoSection P (indexed M)) (α : P ⟶ P) {c : BoxCell}
    (k : Fin (c.cell.dim + 1)) (y : P.obj (op c)) {T T' : φ.obj y ⟶ φ.obj (α.app (op c) y)}
    (h : φ.pullShift α (restrictOperator c.cell (OrderHom.const (Fin 1) k)).op y T =
      φ.pullShift α (restrictOperator c.cell (OrderHom.const (Fin 1) k)).op y T') : T = T' :=
  PseudoSection.map_injective_of_id (M.map_id (op (BoxCell.toIndex.obj c)))
    ((φ.pullShift_eq_iff α _ y).1 h)

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}
  {X : FramedPictureCell} {σ : PseudoSection (framedSet X) (cellGroupoids E)}
  (hsplit : ∀ ⦃d : BoxCell⦄, d.cell.dim = 0 → d.cell.len 2 = 0 →
    ∀ x : (framedSet X).obj (op d), ∃ T, IsTurn θ σ x T)

/-- Agreement with the candidate over a vertex is agreement with it. -/
theorem turnsAlong_of_restrict {c e : BoxCell} (hc : HasOneGap c) (u : c ⟶ e)
    (x : (framedSet X).obj (op e)) {T : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x)}
    (h : TurnsAlong θ σ (c := c.param (OrderHom.const (Fin 1) (0 : Fin (c.cell.dim + 1)))) hc
      (restrictOperator c.cell (OrderHom.const (Fin 1) (0 : Fin (c.cell.dim + 1))) ≫ u) x T) :
    TurnsAlong θ σ hc u x T :=
  eq_of_pullShift_restrictOperator σ (turnShift X) _ _
    (((turnsAlong_comp_iff _ _ u x).1 h).trans
      (pullShift_turnCandidate hc (c' := c.param (OrderHom.const (Fin 1)
        (0 : Fin (c.cell.dim + 1)))) hc _ (fun _ _ _ => rfl) _).symm)

include hsplit

/-- **The components are turns.** -/
theorem isTurn_turnApp {e : BoxCell} (x : (framedSet X).obj (op e)) :
    IsTurn θ σ x (turnApp θ σ x) :=
  isTurn_of_turnsAlong fun c hc u => by
    refine turnsAlong_of_restrict (hasOneGap_of_len hc) u x ?_
    obtain ⟨k, t, v, hv⟩ := exists_toLevelCell (c := c.param (OrderHom.const (Fin 1)
      (0 : Fin (c.cell.dim + 1)))) rfl (congrFun hc 2)
      (restrictOperator c.cell (OrderHom.const (Fin 1) (0 : Fin (c.cell.dim + 1))) ≫ u)
    rw [← hv]
    refine (turnsAlong_comp_iff _ v _ x).2 ?_
    rw [pullShift_turnApp θ σ (keepsSquares_levelCellOperator e k t) x]
    obtain ⟨T, hT⟩ := hsplit rfl rfl ((framedSet X).map (levelCellOperator e k t).op x)
    rw [← hT.eq_turnApp]
    exact hT.turnsAlong
      (c := c.param (OrderHom.const (Fin 1) (0 : Fin (c.cell.dim + 1)))) hc v

/-- The components are stable under pulling back. -/
theorem pullShift_turnApp_of_turns {d d' : BoxCellᵒᵖ} (f : d ⟶ d') (x : (framedSet X).obj d) :
    σ.pullShift (turnShift X) f x (turnApp θ σ x) = turnApp θ σ ((framedSet X).map f x) :=
  IsTurn.eq_turnApp (isTurn_of_turnsAlong fun _ hc u =>
    (turnsAlong_comp_iff _ u f.unop x).1 ((isTurn_turnApp hsplit x).turnsAlong hc _))

/-- **The morphism of the components.** -/
def turnHom : σ ⟶ (PseudoSection.precomp (turnShift X)).obj σ :=
  σ.ofPullShift (turnShift X) (fun x => turnApp θ σ x)
    fun f x => pullShift_turnApp_of_turns hsplit f x

omit hsplit in
/-- At an element of a cell with one gap the component is the candidate. -/
theorem turnApp_eq_turnCandidate {c : BoxCell} (hc : HasOneGap c)
    (y : (framedSet X).obj (op c)) : turnApp θ σ y = turnCandidate θ σ hc y :=
  Conjugate.eq ((σ.pullShift_id (turnShift X) y (turnApp θ σ y)).symm.trans
    ((Conjugate.of_eq (turnsAlong_turnApp θ σ hc (u := 𝟙 c)
      (keepsSquares_of_index fun _ _ _ => rfl) y)).trans
        (Conjugate.of_eq_congr (fun w => turnCandidate θ σ hc w)
          ((framedSet X).map_id_apply _ y))))

/-- **The turn lifts** where turns exist at the cells over a point with one level. -/
theorem hasLoopLift_of_split : HasLoopLift θ σ turnForward := fun _ =>
  ⟨turnHom hsplit, isLoopLift_of_candidate fun _ _ hJ y =>
    turnApp_eq_turnCandidate (hasOneGap_of_len hJ) y⟩

end HigherFusion

end
