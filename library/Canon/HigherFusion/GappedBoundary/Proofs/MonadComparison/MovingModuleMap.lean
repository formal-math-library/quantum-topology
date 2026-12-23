import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.MovedCell
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovingCells
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ShapeTruncation

/-!
# The cells that move a right module along a map of slices

A right module and the module moved from it by a map of slices are compared at a witness and a
step by the bridges of the two cells: the witness, with the new vertex as a fourth one, and the
step, with it as a third one. The arrow along which the values move is the value of the map of
slices at the point.

## Main results

* `HigherFusion.nonempty_movingCells_moduleMap`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.Condensation HigherFusion.BarResolution
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- The value of the truncation of a strict module, read at the nested index. -/
theorem cubeValue_truncation (f : rightModuleShape ⟶ X) {a b : ℕ}
    (w : rightModuleCells₂.obj (op (biIndex a b))) :
    cubeValue (S := rightModuleCells₂) ((truncation 2 1).map f) w =
      (f.app (op (cubeIndex a b (zeroIndex 1)))).app (op ⦋0⦌)
        ((moduleCells {0}ᶜ).map (nestInv a b).op w) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (nestInv a b).op) (op ⦋0⦌))
    w).symm

variable (m : rightModuleShape ⟶ X) {r : (X.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
  (Q : slice X (targetObject (by simp) m) ⟶ slice X r)

/-- The bridge of a witness, with the new vertex as a fourth one in the first direction. -/
def movedTriple (W : (moduleCells {0}ᶜ).obj (op (cubeIndex 2 0 (zeroIndex 1))))
    (hW : W.1.obj (Fin.last _) = 2) : ((X.curry _⦋3⦌).obj (op (arrowIndex 0))) _⦋0⦌ :=
  act X (consShift 2 (op (arrowIndex 0))) (bridge Q W hW (op ⦋0⦌))

variable (hQ : Q ≫ sliceProj X r = sliceProj X _)
  (W : (moduleCells {0}ᶜ).obj (op (cubeIndex 2 0 (zeroIndex 1))))
  (hW : W.1.obj (Fin.last _) = 2)

include hQ in
/-- The last face of a moved witness is the witness. -/
theorem face_three_movedTriple :
    ((X.curry.δ (3 : Fin 4)).app (op (arrowIndex 0))).app (op ⦋0⦌) (movedTriple m Q W hW) =
      (m.app (op (cubeIndex 2 0 (zeroIndex 1)))).app (op ⦋0⦌) W := by
  refine (act_comp X _ _ _).trans ((congrArg (act X · _) (hom_shift_ext ?_ ?_)).trans
    (bridge_front Q hQ W hW))
  · intro i; fin_cases i <;> rfl
  · intro _; rfl

/-- The face of a moved witness against its old last vertex is the moved witness. -/
theorem face_two_movedTriple (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1) :
    ((X.curry.δ (2 : Fin 4)).app (op (arrowIndex 0))).app (op ⦋0⦌) (movedTriple m Q W hW) =
      ((moduleMap Q hQ).app (op (cubeIndex 2 0 (zeroIndex 1)))).app (op ⦋0⦌) W := by
  rw [moduleMap_app_of_last_eq Q hQ hW]
  refine (act_comp X _ _ _).trans (congrArg (act X · _) (hom_shift_ext ?_ ?_))
  · intro i
    change _ = (shiftTopPush (moduleCut W)).toOrderHom i.castSucc
    rw [shiftTopPush_castSucc]
    have h : ∀ i : Fin 3, W.1.obj i = 1 → (moduleCut W).toOrderHom i = 0 :=
      fun i hi => if_neg (by rw [hi]; decide)
    fin_cases i
    · refine Eq.trans ?_ (if_pos (h 0 hW₀)).symm
      rfl
    · refine Eq.trans ?_ (if_pos (h 1 hW₁)).symm
      rfl
    · have h₂ : (moduleCut W).toOrderHom (Fin.last 2) = 1 := if_pos hW
      refine Eq.trans ?_ (if_neg fun e => ?_).symm
      · rfl
      · exact absurd (h₂.symm.trans e) (by decide)
  · intro _; rfl

/-- A row of a moved step is the face of the moved witness at the matching vertex. -/
theorem rowEnd_movedCell (w : (moduleCells {0}ᶜ).obj (op actionIndex))
    (hw : w.1.obj (Fin.last _) = 2) (v : Fin 2)
    (e : w.1.restrict (a := ⦋1⦌) (b := ⦋1⦌) (a' := ⦋1⦌) (b' := ⦋0⦌) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) =
      W.1.restrict (a := ⦋2⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
        (SimplexCategory.δ (v.rev.castLE (by decide) : Fin 3)) (𝟙 ⦋0⦌)) :
    rowEnd (X.curry _⦋2⦌) v (movedCell Q w hw) =
      ((X.curry _⦋2⦌).map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌)
        (((X.curry.δ (v.rev.castLE (by decide) : Fin 4)).app (op (arrowIndex 0))).app (op ⦋0⦌)
          (movedTriple m Q W hW)) := by
  let g : consIndex 1 (op (zeroIndex 2)) ⟶ actionIndex :=
    indexHom (𝟙 ⦋1⦌) (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) fun _ => 𝟙 ⦋0⦌)
  let g' : consIndex 1 (op (zeroIndex 2)) ⟶ cubeIndex 2 0 (zeroIndex 1) :=
    indexHom (SimplexCategory.δ (v.rev.castLE (by decide) : Fin 3))
      (Fin.cases (𝟙 ⦋0⦌) fun _ => 𝟙 ⦋0⦌)
  have hg : ((moduleCells {0}ᶜ).map g.op w).1.obj (Fin.last _) = 2 := hw
  have hg' : ((moduleCells {0}ᶜ).map g'.op W).1.obj (Fin.last _) = 2 := by
    refine (congrArg W.1.obj ?_).trans hW
    fin_cases v <;> rfl
  have he : (moduleCells {0}ᶜ).map g.op w = (moduleCells {0}ᶜ).map g'.op W := Subtype.ext e
  have k : act X (shiftFirst.map g) (bridge Q w hw (op ⦋0⦌)) =
      act X (shiftFirst.map g') (bridge Q W hW (op ⦋0⦌)) :=
    (bridge_map Q w hw g hg).trans (Eq.trans (by congr) (bridge_map Q W hW g' hg').symm)
  refine (act_comp X _ _ _).trans (Eq.trans ?_
    ((congrArg _ (act_comp X _ _ _)).trans (act_comp X _ _ _)).symm)
  refine (congrArg (act X · _) (hom_shift_ext
      (g := consShift 1 (op (zeroIndex 2)) ≫ shiftFirst.map g) ?_ ?_)).trans
    ((act_comp X _ _ _).symm.trans ((congrArg (act X (consShift 1 (op (zeroIndex 2)))) k).trans ?_))
  · intro i; fin_cases i <;> rfl
  · intro j; fin_cases j <;> rfl
  refine (act_comp X _ _ _).trans (congrArg (act X · _) (hom_shift_ext ?_ ?_))
  · intro i; fin_cases v <;> fin_cases i <;> rfl
  · intro j; fin_cases j <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

omit W hW in
/-- **The cells that move a right module along a map of slices.** -/
theorem nonempty_movingCells_moduleMap
    (W : rightModuleCells₂.obj (op (biIndex 2 0))) (w : rightModuleCells₂.obj (op (biIndex 1 1)))
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (e₀ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W)
    (e₁ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W) :
    ∃ C : MovingCells ((truncation 2 1).map m) ((truncation 2 1).map (moduleMap Q hQ)) W w
        (targetObject (by simp) m) r,
      C.arrow = pointArrow Q := by
  let W' : (moduleCells {0}ᶜ).obj (op (cubeIndex 2 0 (zeroIndex 1))) :=
    (moduleCells {0}ᶜ).map (nestInv 2 0).op W
  let w' : (moduleCells {0}ᶜ).obj (op actionIndex) :=
    (moduleCells {0}ᶜ).map (nestInv 1 1).op w
  have hW' : W'.1.obj (Fin.last _) = 2 := hW₂
  have hw' : w'.1.obj (Fin.last _) = 2 :=
    (congrArg (fun u : rightModuleCells₂.obj (op (biIndex 1 0)) => u.1.obj (1 : Fin 2)) e₀).trans
      hW₂
  have hw₀ : w'.1.obj 0 ≠ 2 := fun h => by
    have h' := h.symm.trans
      (congrArg (fun u : rightModuleCells₂.obj (op (biIndex 1 0)) => u.1.obj (0 : Fin 2)) e₀)
    exact absurd (h'.trans hW₀) (by decide)
  obtain ⟨-, s₂, s₁, s₀⟩ := movedCell_spec Q hQ w' hw' hw₀
  refine ⟨{ triple := movedTriple m Q W' hW'
            square := movedCell Q w' hw'
            arrow := pointArrow Q
            cellEnd_arrow := cellEnd_pointArrow Q hQ
            triple₃ := (face_three_movedTriple m Q hQ W' hW').trans
              (cubeValue_truncation m W).symm
            triple₂ := (face_two_movedTriple m Q hQ W' hW' hW₀ hW₁).trans
              (cubeValue_truncation (moduleMap Q hQ) W).symm
            square₂ := s₂.trans (cubeValue_truncation m w).symm
            square₁ := s₁.trans (cubeValue_truncation (moduleMap Q hQ) w).symm
            square₀ := s₀
            row := fun v => rowEnd_movedCell m Q W' hW' w' hw' v ?_ }, rfl⟩
  fin_cases v
  · exact congrArg Subtype.val e₀
  · exact congrArg Subtype.val e₁

end HigherFusion

end
