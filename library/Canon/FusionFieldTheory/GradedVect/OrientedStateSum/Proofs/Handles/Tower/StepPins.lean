/-
Pins of a step which restrict at both ends to moved pins.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.EdgePins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedRows

/-!
# Pins of a step

The rows of a step may be pinned at the two middle vertices by any paths.  So when pins moved to
the two ends of the step differ at each middle vertex by the edge of the step over it, the step has
pins with their marks, equal to its own at the outer vertices, which restrict at both ends to the
moved pins up to homotopy.

## Main results

* `FusionFieldTheory.Handles.Tower.StepRows.exists_stepPins`: **the pins.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CobordismLurie.HomotopyBicategory (isCompleteSegalSpace_cellsOne_row)

noncomputable section

namespace FusionFieldTheory.Handles.Tower

open CosliceTwo SimplexFamily

variable {X : NUpleSimplicialSpace.{0} 2} {hX : IsCompleteNFoldSegal X}
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  {hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌)}
  {R : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌} {a b : hoCat (legsHom l l)} {f : a ⟶ b}

/-- The edge of a step over a vertex. -/
abbrev stepVertex (R : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌) (v : Fin 4) :
    (((X.cells 1) _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
  vertexOf (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋1⦌) (stepCell R) v

/-- **Pins of a step.** See the module's doc. -/
theorem StepRows.exists_stepPins [SSet.KanComplex (((X.cells 1) _⦋0⦌).obj (op ⦋0⦌))]
    (r : StepRows hX hu R f) {x : Fin 2 → levelPoint (X.cells 1) 3}
    (γ : Fin 2 → (Δ[1] ⟶ ((X.cells 1) _⦋3⦌).obj (op ⦋0⦌)))
    (h₀ : ∀ i, intervalVertex 0 ≫ γ i = SSet.const (x i))
    (h₁ : ∀ i, intervalVertex 1 ≫ γ i = SSet.const (stepEnd R i))
    (P : ∀ i, VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋0⦌) (x i))
    (hP : (P 0).mark = (P 1).mark) (hP₀ : (P 0).mark (0 : Fin 4) = r.Q.mark (0 : Fin 4))
    (hP₃ : (P 0).mark (3 : Fin 4) = r.Q.mark (3 : Fin 4))
    (h : ∀ v : Fin 4, v ≠ 0 → v ≠ 3 →
      ∀ {p q m : HoPoint (isCompleteSegalSpace_cellsOne_row hX (op ⦋0⦌)).1}
        (hp : edgeSource ((X.cells 1) _⦋0⦌) (stepVertex R v) = p.point)
        (hq : edgeTarget ((X.cells 1) _⦋0⦌) (stepVertex R v) = q.point)
        (_ : (P 0).mark v = m.point)
        (a₀ : pathEnd ((movePins (γ 0) (h₀ 0) (h₁ 0) (P 0)).path v) 0 = p.point)
        (a₁ : pathEnd ((movePins (γ 0) (h₀ 0) (h₁ 0) (P 0)).path v) 1 = m.point)
        (b₀ : pathEnd ((movePins (γ 1) (h₀ 1) (h₁ 1) (P 1)).path v) 0 = q.point)
        (b₁ : pathEnd ((movePins (γ 1) (h₀ 1) (h₁ 1) (P 1)).path v) 1 = m.point),
        HoPoint.edgeHom (stepVertex R v) hp hq ≫
            HoPoint.pathCell ((movePins (γ 1) (h₀ 1) (h₁ 1) (P 1)).path v) b₀ b₁ =
          HoPoint.pathCell ((movePins (γ 0) (h₀ 0) (h₁ 0) (P 0)).path v) a₀ a₁) :
    ∃ Q : VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋1⦌) (stepCell R),
      (Q.mark (0 : Fin 4) = r.Q.mark (0 : Fin 4) ∧ Q.path (0 : Fin 4) = r.Q.path (0 : Fin 4)) ∧
      (Q.mark (3 : Fin 4) = r.Q.mark (3 : Fin 4) ∧ Q.path (3 : Fin 4) = r.Q.path (3 : Fin 4)) ∧
      (∀ i, (P i).mark = Q.mark) ∧
      ∀ i (v : Fin 4), v ≠ 0 → v ≠ 3 →
        pathArrow ((movePins (γ i) (h₀ i) (h₁ i) (P i)).path v) =
          pathArrow ((Q.endPins i).path v) := by
  classical
  let Y := X.cells 1
  let π : ∀ (_ : Fin 2) (_ : Fin 4), Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌) := fun i v =>
    (movePins (γ i) (h₀ i) (h₁ i) (P i)).path v
  have start : ∀ (i : Fin 2) (v : Fin 4), intervalVertex 0 ≫ π i v = SSet.const
      (((Y _⦋0⦌).map (endMap i)).app (op ⦋0⦌) (stepVertex R v)) := fun i v =>
    ((movePins (γ i) (h₀ i) (h₁ i) (P i)).path_start v).trans (congrArg SSet.const
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((Y.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ v).op).naturality (endMap i)) (op ⦋0⦌))
          (stepCell R)))
  have last : ∀ (i : Fin 2) (v : Fin 4),
      intervalVertex 1 ≫ π i v = SSet.const ((P 0).mark v) := fun i v => by
    have hd : degeneratePoint (op ⦋0⦌) ((P i).mark v) = (P i).mark v :=
      congrArg (fun t => t.app (op ⦋0⦌) ((P i).mark v))
        ((congrArg (Y _⦋0⦌).map (congrArg Quiver.Hom.op
          (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 ⦋0⦌)))).trans ((Y _⦋0⦌).map_id _))
    refine ((movePins (γ i) (h₀ i) (h₁ i) (P i)).path_end v).trans (congrArg SSet.const ?_)
    refine hd.trans ?_
    fin_cases i
    exacts [rfl, (congrFun hP v).symm]
  have key : ∀ v : Fin 4, v ≠ 0 → v ≠ 3 → ∃ Q : Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋1⦌),
      intervalVertex 0 ≫ Q = SSet.const (stepVertex R v) ∧
      intervalVertex 1 ≫ Q = SSet.const (degeneratePoint (op ⦋1⦌) ((P 0).mark v)) ∧
      ∀ i, pathArrow (Q ≫ (Y _⦋0⦌).map (endMap i)) = pathArrow (π i v) := fun v hv hv' =>
    exists_cellPin hX (fun i => π i v) (fun i => start i v) (fun i => last i v)
      (p := ⟨edgeSource (Y _⦋0⦌) (stepVertex R v)⟩)
      (q := ⟨edgeTarget (Y _⦋0⦌) (stepVertex R v)⟩) (r := ⟨(P 0).mark v⟩) rfl rfl
      (pathEnd_eq_of_comp_eq (start 0 v)) (pathEnd_eq_of_comp_eq (last 0 v))
      (pathEnd_eq_of_comp_eq (start 1 v)) (pathEnd_eq_of_comp_eq (last 1 v))
      (h v hv hv' rfl rfl rfl _ _ _ _)
  choose q q₀ q₁ hq using key
  let Q : VertexPaths (Y := Y) (N := op ⦋3⦌) (a := op ⦋1⦌) (stepCell R) :=
    { mark := (P 0).mark
      path := fun v => if h : v = (0 : Fin 4) ∨ v = (3 : Fin 4) then r.Q.path v else
        q v (fun e => h (Or.inl e)) fun e => h (Or.inr e)
      path_start := fun v => by
        split_ifs with hv
        exacts [r.Q.path_start v, q₀ _ _ _]
      path_end := fun v => by
        split_ifs with hv
        · refine (r.Q.path_end v).trans (congrArg (fun t => SSet.const (degeneratePoint _ t)) ?_)
          rcases hv with rfl | rfl
          exacts [hP₀.symm, hP₃.symm]
        · exact q₁ _ _ _ }
  have outer : ∀ v : Fin 4, v = 0 ∨ v = 3 → Q.path v = r.Q.path v := fun v hv => dif_pos hv
  have inner : ∀ (v : Fin 4) (hv : v ≠ 0) (hv' : v ≠ 3), Q.path v = q v hv hv' := fun v hv hv' =>
    dif_neg fun e => e.elim hv hv'
  refine ⟨Q, ⟨hP₀, outer 0 (Or.inl rfl)⟩, ⟨hP₃, outer 3 (Or.inr rfl)⟩,
    Fin.forall_fin_two.2 ⟨rfl, hP.symm⟩, fun i v hv hv' => ?_⟩
  refine (hq v hv hv' i).symm.trans ?_
  exact congrArg (fun t => pathArrow (t ≫ (Y _⦋0⦌).map (endMap i))) (inner v hv hv').symm

end FusionFieldTheory.Handles.Tower
