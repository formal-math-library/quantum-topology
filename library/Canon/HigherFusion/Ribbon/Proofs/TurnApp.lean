import Canon.HigherFusion.Ribbon.Proofs.LoopLiftUnique
import Canon.HigherFusion.Ribbon.Proofs.SelectedCells
import Canon.HigherFusion.Ribbon.Proofs.ShiftedMorphisms
import Canon.HigherFusion.Ribbon.Proofs.TurnCandidateNatural

/-!
# The component of the lift of the turn

At an element of any cell exactly one morphism to the value at the shifted element goes to the
candidate along the operators round the unit squares.  It goes to the candidate along every
operator from a cell with one gap that carries unit squares to unit squares, and it is pulled
back to itself along such operators.  So it is the turn wherever a turn exists.

## Main definitions

* `HigherFusion.KeepsSquares`: the operators that carry unit squares to unit squares.
* `HigherFusion.TurnsAlong`: a morphism goes to the candidate along an operator.
* `HigherFusion.turnApp`: the component.

## Main results

* `HigherFusion.IsTurn.eq_turnApp`, `HigherFusion.pullShift_turnApp`.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- An operator carries unit squares to unit squares. -/
def KeepsSquares {c e : BoxCell} (u : c ⟶ e) : Prop :=
  ∀ i : Fin 3, i ≠ 2 → ∀ j : Fin (c.cell.len i), ∃ r : Fin (e.cell.len i),
    u.1.2 i j.castSucc = r.castSucc ∧ u.1.2 i j.succ = r.succ

/-- Such operators compose. -/
theorem KeepsSquares.comp {c c' e : BoxCell} {v : c' ⟶ c} {u : c ⟶ e} (hv : KeepsSquares v)
    (hu : KeepsSquares u) : KeepsSquares (v ≫ u) := fun i hi j => by
  obtain ⟨r, h₀, h₁⟩ := hv i hi j
  obtain ⟨q, q₀, q₁⟩ := hu i hi r
  exact ⟨q, (congrArg (u.1.2 i) h₀).trans q₀, (congrArg (u.1.2 i) h₁).trans q₁⟩

/-- An operator that is the identity on the indices of the first two directions carries unit
squares to unit squares. -/
theorem keepsSquares_of_index {c e : BoxCell} {u : c ⟶ e}
    (h : ∀ i : Fin 3, i ≠ 2 → ∀ j, (u.1.2 i j : ℕ) = j) : KeepsSquares u := fun i hi j => by
  have h₁ := h i hi j.succ
  have hlt := (u.1.2 i j.succ).isLt
  simp only [Fin.val_succ] at h₁
  exact ⟨⟨j, by omega⟩, Fin.ext (h i hi j.castSucc), Fin.ext ((h i hi j.succ).trans rfl)⟩

/-- The operator round a unit square carries the square to it. -/
theorem keepsSquares_squarePartOperator (d : BoxCell) (r : Fin (BoxCell.toIndex.obj d 0).len)
    (s : Fin (BoxCell.toIndex.obj d 1).len) (t : Fin ((BoxCell.toIndex.obj d 2).len + 1)) :
    KeepsSquares (restrictOperator (squarePart d r s t).cell
      (OrderHom.const (Fin 1) (0 : Fin (d.cell.dim + 1))) ≫ squarePartOperator d r s t) := by
  intro i hi j
  fin_cases i
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨r, rfl, rfl⟩
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨s, rfl, rfl⟩
  · exact absurd rfl hi

section GapParts

variable (e : BoxCell) (r : Fin (e.cell.len 0)) (s : Fin (e.cell.len 1))

/-- The indices of the intervals round a unit square at all heights. -/
def gapIndex : ∀ i : Fin 3,
    Fin ((![1, 1, e.cell.len 2] : Fin 3 → ℕ) i + 1) →o Fin (e.cell.len i + 1)
  | 0 => pairHom (Fin.castSucc_le_succ r)
  | 1 => pairHom (Fin.castSucc_le_succ s)
  | 2 => OrderHom.id

/-- It selects different intervals. -/
theorem gapIndex_injective : ∀ i, Function.Injective (gapIndex e r s i)
  | 0 => fun a b h => by
    fin_cases a <;> fin_cases b <;>
      first
        | rfl
        | exact absurd h (Fin.castSucc_lt_succ (i := r)).ne
        | exact absurd h (Fin.castSucc_lt_succ (i := r)).ne'
  | 1 => fun a b h => by
    fin_cases a <;> fin_cases b <;>
      first
        | rfl
        | exact absurd h (Fin.castSucc_lt_succ (i := s)).ne
        | exact absurd h (Fin.castSucc_lt_succ (i := s)).ne'
  | 2 => fun _ _ h => h

/-- The cell round a unit square at all heights. -/
abbrev gapPart : BoxCell :=
  e.select (gapIndex e r s) (gapIndex_injective e r s)

/-- It has one gap. -/
theorem hasOneGap_gapPart : HasOneGap (gapPart e r s) := fun i hi => by
  fin_cases i <;> first | rfl | exact absurd rfl hi

/-- Its operator. -/
abbrev gapPartOperator : gapPart e r s ⟶ e :=
  e.selectOperator (gapIndex e r s) (gapIndex_injective e r s)

end GapParts

/-- An operator from a cell with one gap that carries unit squares to unit squares factors through
the cell round a unit square at all heights. -/
theorem exists_toGapPart {c e : BoxCell} (hc : HasOneGap c) {u : c ⟶ e} (hu : KeepsSquares u) :
    ∃ (r : Fin (e.cell.len 0)) (s : Fin (e.cell.len 1)) (v : c ⟶ gapPart e r s),
      (∀ i : Fin 3, i ≠ 2 → ∀ j, (v.1.2 i j : ℕ) = j) ∧ v ≫ gapPartOperator e r s = u := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  obtain ⟨r, r₀, r₁⟩ := hu 0 (by decide) ⟨0, by omega⟩
  obtain ⟨s, s₀, s₁⟩ := hu 1 (by decide) ⟨0, by omega⟩
  let w : ∀ i : Fin 3, Fin (c.cell.len i + 1) →o Fin ((![1, 1, e.cell.len 2] : Fin 3 → ℕ) i + 1)
    | 0 => ⟨Fin.cast (by simp [h0]), fun _ _ h => h⟩
    | 1 => ⟨Fin.cast (by simp [h1]), fun _ _ h => h⟩
    | 2 => u.1.2 2
  have hj : ∀ {n : ℕ} (h : n = 1) (j : Fin (n + 1)), j = Fin.castSucc ⟨0, by omega⟩ ∨
      j = Fin.succ ⟨0, by omega⟩ := fun h j => by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hz | hz
    · exact Or.inl (Fin.ext hz)
    · exact Or.inr (Fin.ext (by have := j.isLt; simp only [Fin.val_succ]; omega))
  have hw : ∀ i, (gapIndex e r s i).comp (w i) = u.1.2 i := fun i => by
    fin_cases i
    · refine OrderHom.ext _ _ (funext fun j => ?_)
      rcases hj h0 j with rfl | rfl
      exacts [r₀.symm, r₁.symm]
    · refine OrderHom.ext _ _ (funext fun j => ?_)
      rcases hj h1 j with rfl | rfl
      exacts [s₀.symm, s₁.symm]
    · rfl
  refine ⟨r, s, BoxCell.toSelect u w hw, fun i hi j => ?_, BoxCell.toSelect_comp u w hw⟩
  fin_cases i
  exacts [rfl, rfl, absurd rfl hi]

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] (θ : 𝟭 E ≅ 𝟭 E)
  {X : FramedPictureCell} (σ : PseudoSection (framedSet X) (cellGroupoids E))

/-- A morphism to the value at the shifted element goes to the candidate along an operator. -/
def TurnsAlong {c e : BoxCell} (hc : HasOneGap c) (u : c ⟶ e) (x : (framedSet X).obj (op e))
    (T : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x)) : Prop :=
  σ.pullShift (turnShift X) u.op x T = turnCandidate θ σ hc ((framedSet X).map u.op x)

variable {θ σ}

/-- The candidates are pulled back to candidates along the operators that are the identity on the
indices of the first two directions. -/
theorem pullShift_turnCandidate {c c' : BoxCell} (hc : HasOneGap c) (hc' : HasOneGap c')
    (v : c' ⟶ c) (hv : ∀ i : Fin 3, i ≠ 2 → ∀ j, (v.1.2 i j : ℕ) = j)
    (y : (framedSet X).obj (op c)) :
    σ.pullShift (turnShift X) v.op y (turnCandidate θ σ hc y) =
      turnCandidate θ σ hc' ((framedSet X).map v.op y) :=
  (σ.eq_pullShift (turnShift X) v.op y (turnCandidate_map v hc hc' hv y).symm).symm

/-- Along a composite a morphism goes to the candidate when its pullback does. -/
theorem turnsAlong_comp_iff {c e e' : BoxCell} (hc : HasOneGap c) (u : c ⟶ e') (w : e' ⟶ e)
    (x : (framedSet X).obj (op e)) {T : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x)} :
    TurnsAlong θ σ hc (u ≫ w) x T ↔
      TurnsAlong θ σ hc u ((framedSet X).map w.op x) (σ.pullShift (turnShift X) w.op x T) := by
  have h := σ.pullShift_comp (turnShift X) w.op u.op x T
  have h' : Conjugate (turnCandidate θ σ hc ((framedSet X).map (u ≫ w).op x))
      (turnCandidate θ σ hc ((framedSet X).map u.op ((framedSet X).map w.op x))) :=
    Conjugate.of_eq_congr (fun y => turnCandidate θ σ hc y)
      ((framedSet X).map_comp_apply w.op u.op x)
  exact ⟨fun ha => Conjugate.eq (h.symm.trans ((Conjugate.of_eq ha).trans h')),
    fun hb => Conjugate.eq (h.trans ((Conjugate.of_eq hb).trans h'.symm))⟩

/-- Going to the candidate passes to operators that are the identity on the indices of the first
two directions. -/
theorem TurnsAlong.comp {c c' e : BoxCell} {hc : HasOneGap c} {u : c ⟶ e}
    {x : (framedSet X).obj (op e)} {T : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x)}
    (h : TurnsAlong θ σ hc u x T) (hc' : HasOneGap c') (v : c' ⟶ c)
    (hv : ∀ i : Fin 3, i ≠ 2 → ∀ j, (v.1.2 i j : ℕ) = j) :
    TurnsAlong θ σ hc' (v ≫ u) x T :=
  (turnsAlong_comp_iff hc' v u x).2
    ((congrArg (σ.pullShift (turnShift X) v.op _) h).trans (pullShift_turnCandidate hc hc' v hv _))

/-- A turn goes to the candidates along the operators from cells of one gap and one height. -/
theorem IsTurn.turnsAlong {e : BoxCell} {x : (framedSet X).obj (op e)}
    {T : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x)} (h : IsTurn θ σ x T) ⦃c : BoxCell⦄
    (hc : c.cell.len = ![1, 1, 0]) (u : c ⟶ e) : TurnsAlong θ σ (hasOneGap_of_len hc) u x T :=
  (σ.eq_pullShift (turnShift X) u.op x (h hc u).symm).symm

/-- Going to the candidates along all these is being a turn. -/
theorem isTurn_of_turnsAlong {e : BoxCell} {x : (framedSet X).obj (op e)}
    {T : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x)}
    (h : ∀ ⦃c : BoxCell⦄ (hc : c.cell.len = ![1, 1, 0]) (u : c ⟶ e),
      TurnsAlong θ σ (hasOneGap_of_len hc) u x T) : IsTurn θ σ x T := fun _ hc u =>
  (((Conjugate.refl _).comp (Conjugate.comp_eqToHom _ _).symm).trans
    (Conjugate.of_eq (σ.iso_comp_pullShift (turnShift X) u.op x T).symm)).trans
      ((Conjugate.refl _).comp (Conjugate.of_eq (h hc u)))

/-- Morphisms that go to the candidates round the unit squares are equal. -/
theorem turnsAlong_ext {e : BoxCell} {x : (framedSet X).obj (op e)}
    {T T' : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x)}
    (h : ∀ r s t, TurnsAlong θ σ (c := (squarePart e r s t).param
      (OrderHom.const (Fin 1) (0 : Fin (e.cell.dim + 1)))) (hasOneGap_of_len rfl)
        (restrictOperator (squarePart e r s t).cell
          (OrderHom.const (Fin 1) (0 : Fin (e.cell.dim + 1))) ≫ squarePartOperator e r s t) x T)
    (h' : ∀ r s t, TurnsAlong θ σ (c := (squarePart e r s t).param
      (OrderHom.const (Fin 1) (0 : Fin (e.cell.dim + 1)))) (hasOneGap_of_len rfl)
        (restrictOperator (squarePart e r s t).cell
          (OrderHom.const (Fin 1) (0 : Fin (e.cell.dim + 1))) ≫ squarePartOperator e r s t) x T') :
    T = T' :=
  hom_ext_squarePart e fun r s t =>
    (σ.pullShift_eq_iff (turnShift X) _ x).1 ((h r s t).trans (h' r s t).symm)

/-- A morphism that is given at every part round a unit square is given. -/
theorem exists_map_gapPartOperator {e : BoxCell} {z z' : (cellGroupoids E).obj (op e)}
    (G : ∀ r s, ((cellGroupoids E).map (gapPartOperator e r s).op).toFunctor.obj z ⟶
      ((cellGroupoids E).map (gapPartOperator e r s).op).toFunctor.obj z') :
    ∃ T : z ⟶ z', ∀ r s,
      ((cellGroupoids E).map (gapPartOperator e r s).op).toFunctor.map T = G r s := by
  have hiso : ∀ r s t, IsIso ((gridDiagram.gap (k := op (BoxCell.toIndex.obj (gapPart e r s)))
      (0 : Fin 1) (0 : Fin 1) t).map (G r s)) := fun r s t =>
    @Functor.map_isIso _ _ _ _ _ _ _ (G r s)
      (@IsGroupoid.all_isIso _ _ (cellGroupoids.isGroupoid E (op (gapPart e r s))) _ _ (G r s))
  obtain ⟨T, hT, -⟩ := gridDiagram.existsUnique_hom_gap (k := op (BoxCell.toIndex.obj e))
    (x := z) (y := z') (fun r s t => @asIso _ _ _ _ _ (hiso r s t))
    fun r s t => gridDiagram.step_naturality (k := op (BoxCell.toIndex.obj (gapPart e r s)))
      (G r s) t (Fin.castSucc_le_succ (0 : Fin 1)) (Fin.castSucc_le_succ (0 : Fin 1))
  refine ⟨T, fun r s => gridDiagram.hom_ext_gap fun r' s' t => ?_⟩
  obtain rfl : r' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : s' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact hT r s t

/-- Morphisms to the values at shifted elements, given at every part round a unit square, are the
pullbacks of one. -/
theorem exists_pullShift_gapPartOperator {P : BoxCellᵒᵖ ⥤ Type}
    (φ : PseudoSection P (cellGroupoids E)) (α : P ⟶ P) {e : BoxCell} (x : P.obj (op e))
    (S : ∀ r s, φ.obj (P.map (gapPartOperator e r s).op x) ⟶
      φ.obj (α.app (op (gapPart e r s)) (P.map (gapPartOperator e r s).op x))) :
    ∃ T : φ.obj x ⟶ φ.obj (α.app (op e) x), ∀ r s,
      φ.pullShift α (gapPartOperator e r s).op x T = S r s := by
  let q := fun r s => eqToHom
    (congrArg φ.obj (NatTrans.naturality_apply α (gapPartOperator e r s).op x))
  obtain ⟨T, hT⟩ := exists_map_gapPartOperator (z := φ.obj x) (z' := φ.obj (α.app (op e) x))
    fun r s => (φ.iso (gapPartOperator e r s).op x).hom ≫ S r s ≫ q r s ≫
      (φ.iso (gapPartOperator e r s).op (α.app (op e) x)).inv
  refine ⟨T, fun r s => ?_⟩
  rw [PseudoSection.pullShift, hT r s]
  simp [q]

variable (θ σ)

/-- There is a morphism that goes to the candidates round the unit squares at all heights. -/
theorem exists_turnsAlong_gapPart {e : BoxCell} (x : (framedSet X).obj (op e)) :
    ∃ T : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x), ∀ r s,
      TurnsAlong θ σ (hasOneGap_gapPart e r s) (gapPartOperator e r s) x T :=
  exists_pullShift_gapPartOperator σ (turnShift X) x fun r s =>
    turnCandidate θ σ (hasOneGap_gapPart e r s) ((framedSet X).map (gapPartOperator e r s).op x)

/-- **The component of the lift of the turn.** -/
def turnApp {e : BoxCell} (x : (framedSet X).obj (op e)) :
    σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x) :=
  (exists_turnsAlong_gapPart θ σ x).choose

/-- It goes to the candidate along every operator from a cell with one gap that carries unit
squares to unit squares. -/
theorem turnsAlong_turnApp {c e : BoxCell} (hc : HasOneGap c) {u : c ⟶ e} (hu : KeepsSquares u)
    (x : (framedSet X).obj (op e)) : TurnsAlong θ σ hc u x (turnApp θ σ x) := by
  obtain ⟨r, s, v, hv, rfl⟩ := exists_toGapPart hc hu
  exact ((exists_turnsAlong_gapPart θ σ x).choose_spec r s).comp hc v hv

variable {θ σ}

/-- A morphism with this property round the unit squares is the component. -/
theorem eq_turnApp {e : BoxCell} {x : (framedSet X).obj (op e)}
    {T : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x)}
    (h : ∀ r s t, TurnsAlong θ σ (c := (squarePart e r s t).param
      (OrderHom.const (Fin 1) (0 : Fin (e.cell.dim + 1)))) (hasOneGap_of_len rfl)
        (restrictOperator (squarePart e r s t).cell
          (OrderHom.const (Fin 1) (0 : Fin (e.cell.dim + 1))) ≫ squarePartOperator e r s t) x T) :
    T = turnApp θ σ x :=
  turnsAlong_ext h fun r s t =>
    turnsAlong_turnApp θ σ _ (keepsSquares_squarePartOperator e r s t) x

/-- **A turn is the component.** -/
theorem IsTurn.eq_turnApp {e : BoxCell} {x : (framedSet X).obj (op e)}
    {T : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x)} (h : IsTurn θ σ x T) :
    T = turnApp θ σ x :=
  HigherFusion.eq_turnApp fun _ _ _ => h.turnsAlong rfl _

variable (θ σ)

/-- **The components are pulled back to components along the operators that carry unit squares
to unit squares.** -/
theorem pullShift_turnApp {e e' : BoxCell} {w : e' ⟶ e} (hw : KeepsSquares w)
    (x : (framedSet X).obj (op e)) :
    σ.pullShift (turnShift X) w.op x (turnApp θ σ x) = turnApp θ σ ((framedSet X).map w.op x) :=
  eq_turnApp fun r s t => (turnsAlong_comp_iff _ _ w x).1
    (turnsAlong_turnApp θ σ _ ((keepsSquares_squarePartOperator e' r s t).comp hw) x)

end HigherFusion

end
