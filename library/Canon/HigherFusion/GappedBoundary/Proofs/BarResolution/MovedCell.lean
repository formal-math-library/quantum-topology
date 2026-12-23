import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceHom
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.CellWhisker
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.ModuleMap

/-!
# The action of moved modules

The bridge of a cell of index `(1, 1, 0)` ending at `2` is a cell of index `(2, 1, 0)` between the
objects of the cell and the new target, with first side the cell, long side the moved cell and
second side degenerate on the value of the map of slices at the point.

## Main results

* `HigherFusion.BarResolution.movedCell_spec`
* `HigherFusion.BarResolution.isDegenerateComposite_moduleMap`: the moved action is the action
  composed with the value of the map of slices at the point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion.Condensation

noncomputable section

namespace HigherFusion

namespace BarResolution

/-- A map in the first direction. -/
abbrev firstMap {a b : ℕ} (T : Fin 2 → SimplexCategory) (f : ⦋a⦌ ⟶ ⦋b⦌) :
    (consFunctor 2).obj (⦋a⦌, T) ⟶ (consFunctor 2).obj (⦋b⦌, T) :=
  (consFunctor 2).map ((f, 𝟙 T) :
    ((⦋a⦌, T) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋b⦌, T))

/-- Two maps into a shifted index agree if they do in the first direction. -/
theorem hom_shift_ext {K c : Fin 3 → SimplexCategory} {f g : c ⟶ K}
    (h₀ : ∀ i, (f 0).toOrderHom i = (g 0).toOrderHom i) (h : ∀ j : Fin 2, f j.succ = g j.succ) :
    f = g := by
  funext j
  induction j using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h₀))
  | succ j => exact h j

/-- The index `(1, 1, 0)` of an action cell. -/
abbrev actionIndex : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))

variable {B : Canon.MultiSimplicialSpace.{0} 3} {S : Set (Fin 3)} {h₂ : (2 : Fin 3) ∈ S}
  {ρ : moduleSubShape S ⟶ B} {r : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
  (Q : slice B (targetObject h₂ ρ) ⟶ slice B r)

/-- The value of a map of slices at the point, as an arrow of the base. -/
def pointArrow : (NUpleSimplicialSpace.curry B _⦋1⦌).Obj :=
  act B (consShift 0 (op (zeroIndex 2)))
    (((slicePoint B (targetObject h₂ ρ) ≫ Q).app (op _)).app (op ⦋0⦌)
      ⟨(Quiver.Hom.op (fun _ => SimplexCategory.const _ _ 0) :
        op (fun _ => ⦋0⦌) ⟶ op ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)))⟩).1

/-- The object of a cell at a vertex, with its value. -/
def vertexValue (w : (moduleCells S).obj (op actionIndex)) (j : Fin 2) :
    (B.obj (op (zeroIndex 3))) _⦋0⦌ :=
  baseValue ρ ((moduleCells S).map (Quiver.Hom.op
    (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (fun _ => SimplexCategory.const _ _ 0) :
      zeroIndex 3 ⟶ actionIndex)) w) (op ⦋0⦌)

variable (hQ : Q ≫ sliceProj B r = sliceProj B (targetObject h₂ ρ))

/-- **The cell of a moved action.** The bridge of a cell of index `(1, 1, 0)` ending at `2`, read
with the new vertex as a third one in the first direction. -/
def movedCell (w : (moduleCells S).obj (op actionIndex)) (hw : w.1.obj (Fin.last _) = 2) :
    ((NUpleSimplicialSpace.curry B _⦋2⦌).obj (oneIndex 1)) _⦋0⦌ :=
  act B (consShift 1 (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) (bridge Q w hw (op ⦋0⦌))

/-- The cell of the action moved from an object other than `2`: its first side is the cell, its
long side the moved cell and its second side degenerate on the value of the map of slices at the
point. -/
theorem movedCell_spec (w : (moduleCells S).obj (op actionIndex))
    (hw : w.1.obj (Fin.last _) = 2) (hw₀ : w.1.obj 0 ≠ 2) :
    (∀ j, cellEnd B j (movedCell Q w hw) =
      objVertex B (![vertexValue (ρ := ρ) w 0, targetObject h₂ ρ, r] j) (oneIndex 1)) ∧
    (((NUpleSimplicialSpace.curry B).δ 2).app (oneIndex 1)).app (op ⦋0⦌) (movedCell Q w hw) =
      baseValue ρ w (op ⦋0⦌) ∧
    (((NUpleSimplicialSpace.curry B).δ 1).app (oneIndex 1)).app (op ⦋0⦌) (movedCell Q w hw) =
      ((moduleMap Q hQ).app (op actionIndex)).app (op ⦋0⦌) w ∧
    (((NUpleSimplicialSpace.curry B).δ 0).app (oneIndex 1)).app (op ⦋0⦌) (movedCell Q w hw) =
      ((NUpleSimplicialSpace.curry B _⦋1⦌).map (toZero (oneIndex 1).unop).op).app (op ⦋0⦌)
        (pointArrow Q) := by
  let T : Fin 2 → SimplexCategory := (consFunctor 1).obj (⦋1⦌, zeroIndex 1)
  let σ := bridge Q w hw (op ⦋0⦌)
  have front : ∀ {c : Fin 3 → SimplexCategory} (g : c ⟶ actionIndex),
      act B (g ≫ frontFirst actionIndex) σ = baseValue ρ ((moduleCells S).map g.op w) _ :=
    fun g => (act_comp B _ g σ).symm.trans
      ((congrArg (act B g) (bridge_front Q hQ w hw)).trans (baseValue_map ρ w g))
  have hobj : ∀ (v : Fin 2) (i : Fin 1),
      (((moduleCells S).map (firstMap T (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).op w).1.obj i) =
        w.1.obj v := fun _ _ => rfl
  have vert : ∀ v : Fin 2,
      baseValue ρ ((moduleCells S).map (firstMap T (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).op w)
          (op ⦋0⦌) =
        (B.map (toZero ((consFunctor 2).obj (⦋0⦌, T))).op).app (op ⦋0⦌)
          (vertexValue (ρ := ρ) w v) := fun v => by
    rw [vertexValue]
    refine Eq.trans ?_ (baseValue_map ρ _ (toZero ((consFunctor 2).obj (⦋0⦌, T)))).symm
    refine congrArg (fun u => baseValue ρ u (op ⦋0⦌)) (Subtype.ext ?_)
    exact MonadModulesCell.eq_of_obj_eq _ _ rfl
  refine ⟨fun j => ?_, ?_, ?_, ?_⟩
  · refine (act_comp B _ _ σ).trans (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
    fin_cases j
    · refine (congrArg (act B · σ) (hom_shift_ext
        (g := firstMap T (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ frontFirst actionIndex) ?_ ?_)).trans
          ((front (firstMap T (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).trans (vert 0))
      · intro i; rfl
      · intro _; rfl
    · refine (congrArg (act B · σ) (hom_shift_ext
        (g := firstMap T (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ frontFirst actionIndex) ?_ ?_)).trans
          ((front (firstMap T (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).trans ?_)
      · intro i; rfl
      · intro _; rfl
      exact (baseValue_eq_degenerateAt h₂ ρ _ fun i => (hobj 1 i).trans hw).trans
        (degenerateAt_zero _ _ _)
    · exact (((Q.app (op actionIndex)).app (op ⦋0⦌)
          (extend (baseValue ρ w _) (topAt_baseValue h₂ ρ w hw))).2
        _ (firstMap T (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ consShift 1 (op T)) fun _ => rfl).trans
        (degenerateAt_zero _ _ _)
  · refine (act_comp B _ _ σ).trans ((congrArg (act B · σ) (hom_shift_ext ?_ ?_)).trans
      (bridge_front Q hQ w hw))
    · intro i; fin_cases i <;> rfl
    · intro _; rfl
  · rw [moduleMap_app_of_last_eq Q hQ hw]
    refine (act_comp B _ _ σ).trans (congrArg (act B · σ) (hom_shift_ext ?_ ?_))
    · intro i
      change _ = (shiftTopPush (moduleCut w)).toOrderHom i.castSucc
      rw [shiftTopPush_castSucc]
      fin_cases i
      · refine Eq.trans ?_ (if_pos (show (moduleCut w).toOrderHom 0 = 0 from if_neg hw₀)).symm
        rfl
      · have h₁ : (moduleCut w).toOrderHom (Fin.last 1) = 1 := if_pos hw
        refine Eq.trans ?_ (if_neg fun e => ?_).symm
        · rfl
        · exact absurd (h₁.symm.trans e) (by decide)
    · intro _; rfl
  · let g := firstMap T (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    have hg : ((moduleCells S).map g.op w).1.obj (Fin.last _) = 2 := hw
    let x : ((basePoint.{0} : Canon.MultiSimplicialSpace.{0} 3).obj
        (op ((consFunctor 2).obj (⦋0⦌, T)))) _⦋0⦌ :=
      ⟨(Quiver.Hom.op (fun _ => SimplexCategory.const _ _ 0) :
        op (fun _ => ⦋0⦌) ⟶ op ((consFunctor 2).obj (⦋0⦌, T)))⟩
    have e₁ := (bridge_map Q w hw g hg).trans
      (bridge_last Q _ (fun i => (hobj 1 i).trans hw) x)
    refine (act_comp B _ _ σ).trans ?_
    refine (congrArg (act B · σ)
      (hom_shift_ext (g := consShift 0 (op T) ≫ shiftFirst.map g) ?_ ?_)).trans
      ((act_comp B _ _ σ).symm.trans ((congrArg (act B (consShift 0 (op T))) e₁).trans ?_))
    · intro i; fin_cases i <;> rfl
    · intro _; rfl
    · let P := slicePoint B (targetObject h₂ ρ) ≫ Q
      let τ : (consFunctor 2).obj (⦋0⦌, T) ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
        (consFunctor 2).map ((𝟙 ⦋0⦌, toZero T) :
          ((⦋0⦌, T) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 2))
      let x₀ : ((basePoint.{0} : Canon.MultiSimplicialSpace.{0} 3).obj
          (op ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)))) _⦋0⦌ :=
        ⟨(Quiver.Hom.op (fun _ => SimplexCategory.const _ _ 0) :
          op (fun _ => ⦋0⦌) ⟶ op ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)))⟩
      have ex : ((basePoint.{0} : Canon.MultiSimplicialSpace.{0} 3).map τ.op).app (op ⦋0⦌) x₀ = x :=
        ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))
      have e₂ := (congrArg ((P.app _).app (op ⦋0⦌)) ex).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (P.naturality τ.op) (op ⦋0⦌)) x₀)
      refine (congrArg (act B (consShift 0 (op T))) (congrArg Subtype.val e₂)).trans ?_
      refine (act_comp B _ _ _).trans (Eq.trans ?_ (act_comp B _ _ _).symm)
      refine congrArg (act B · _) (hom_shift_ext ?_ ?_)
      · intro i; fin_cases i <;> rfl
      · intro j; rfl

include hQ in
/-- The value of a map of slices at the point is an arrow from `p` to `r`. -/
theorem cellEnd_pointArrow (j : Fin 2) :
    cellEnd B j (pointArrow Q) =
      objVertex B (![targetObject h₂ ρ, r] j) (op (zeroIndex 2)) := by
  let c := (consFunctor 2).obj (⦋0⦌, zeroIndex 2)
  let x₀ : ((basePoint.{0} : Canon.MultiSimplicialSpace.{0} 3).obj (op c)) _⦋0⦌ :=
    ⟨(Quiver.Hom.op (fun _ => SimplexCategory.const _ _ 0) : op (fun _ => ⦋0⦌) ⟶ op c)⟩
  let P := slicePoint B (targetObject h₂ ρ) ≫ Q
  refine (act_comp B _ _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
  fin_cases j
  · refine (congrArg (act B · _) (hom_shift_ext (g := frontFirst c) ?_ ?_)).trans ?_
    · intro i; fin_cases i; rfl
    · intro _; rfl
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hQ (op c))
      (op ⦋0⦌)) (((slicePoint B (targetObject h₂ ρ)).app (op c)).app (op ⦋0⦌) x₀)).trans ?_
    exact (degenerateAt_map B _ (frontFirst c).op _).trans (degenerateAt_zero _ _ _)
  · exact (((P.app (op c)).app (op ⦋0⦌) x₀).2 _
      (firstMap (zeroIndex 2) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ consShift 0 (op (zeroIndex 2)))
        fun _ => rfl).trans (degenerateAt_zero _ _ _)

/-- The value of a map of slices at the point, as an arrow with constant paths. -/
abbrev pointArrowHom : (NUpleSimplicialSpace.homSpace B (targetObject h₂ ρ) r).Obj :=
  arrowAt (pointArrow Q) (cellEnd_pointArrow Q hQ)

variable {w : (moduleCells S).obj (op actionIndex)} (hw : w.1.obj (Fin.last _) = 2)
  (hw₀ : w.1.obj 0 ≠ 2)

include Q hQ hw hw₀

/-- The ends of an action cell. -/
theorem cellEnd_baseValue (j : Fin 2) :
    cellEnd B (a := 1) (K := oneIndex 1) j (baseValue ρ w (op ⦋0⦌)) =
      objVertex B (![vertexValue (ρ := ρ) w 0, targetObject h₂ ρ] j) (oneIndex 1) := by
  obtain ⟨h, e, -⟩ := movedCell_spec Q hQ w hw hw₀
  refine (congrArg (cellEnd B (a := 1) (K := oneIndex 1) j) e).symm.trans
    ((cellEnd_face (movedCell Q w hw) h 2 j).trans ?_)
  fin_cases j <;> rfl

/-- The ends of a moved action cell. -/
theorem cellEnd_moduleMap (j : Fin 2) :
    cellEnd B (a := 1) (K := oneIndex 1) j
        (((moduleMap Q hQ).app (op actionIndex)).app (op ⦋0⦌) w) =
      objVertex B (![vertexValue (ρ := ρ) w 0, r] j) (oneIndex 1) := by
  obtain ⟨h, -, e, -⟩ := movedCell_spec Q hQ w hw hw₀
  refine (congrArg (cellEnd B (a := 1) (K := oneIndex 1) j) e).symm.trans
    ((cellEnd_face (movedCell Q w hw) h 1 j).trans ?_)
  fin_cases j <;> rfl

/-- **The action of moved modules.** The moved action is the composite of the action with the
degenerate cell on the value of the map of slices at the point; `exists_whiskerFst_twoCell` makes
it the action whiskered by the identity of that value. -/
theorem isDegenerateComposite_moduleMap :
    IsDegenerateComposite (n := 0) (X := B) (x := vertexValue (ρ := ρ) w 0)
      (y := targetObject h₂ ρ) (z := r)
      (arrowAt (baseValue ρ w (op ⦋0⦌)) (cellEnd_baseValue Q hQ hw hw₀)) (pointArrowHom Q hQ)
      (arrowAt (((moduleMap Q hQ).app (op actionIndex)).app (op ⦋0⦌) w)
        (cellEnd_moduleMap Q hQ hw hw₀)) := by
  obtain ⟨h, e₂, e₁, e₀⟩ := movedCell_spec Q hQ w hw hw₀
  exact isDegenerateComposite_witnessAt (movedCell Q w hw) h e₂ e₁ e₀ _ (cellEnd_pointArrow Q hQ) _

end BarResolution

end HigherFusion
