import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismLow.DimensionOne.Proofs.Evaluation
import Canon.CobordismProgram.Powers.Proofs.CoherentTransfer
import Canon.CobordismProgram.Retract.Proofs.Formal.Rows
import Canon.CobordismProgram.Retract.Proofs.Minus.Path

/-!
# The negative side is the point

For targets with duals, maps out of the bordisms on the negative side of the wall are determined
by their value at the source of the crossing interval: this side is all framed bordisms, the
source of the crossing is in the component of a turned standard point, and framed theories are
objects.

## Main results

* `CobordismProgram.Retract.isEquivFor_minusPointMap`
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow CobordismLow.Local

noncomputable section

namespace CobordismProgram.Retract

variable {n : ℕ}

/-- The multi-index of an object in a row is that of an object. -/
theorem isIso_rowPointHom (n : ℕ) : IsIso (rowPointHom n) := by
  refine ⟨fun _ => SimplexCategory.const ⦋0⦌ _ 0, funext fun i => ?_, funext fun i => ?_⟩
  · induction i using Fin.cases with
    | zero => exact SimplexCategory.isTerminalZero.hom_ext _ _
    | succ j => exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- Restriction along the map of a vertex is an equivalence with that of one in its component. -/
theorem isEquivFor_elementMap_of_π₀_eq {F : Diagram (n + 1)} {d : Index (n + 1)}
    {x y : (F.obj d) _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (hy : IsEquivFor C (CobordismLow.Slices.elementMap y)) :
    IsEquivFor C (CobordismLow.Slices.elementMap x) := by
  have h' := (CobordismGeneral.Slices.isWeakEquivalence_evalAt_iff_precomp y).2
    ((CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_iff _ C).2 hy)
  exact (CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_iff _ C).1
    ((CobordismGeneral.Slices.isWeakEquivalence_evalAt_iff_precomp x).1
      (h'.of_homotopyClass_eq (CobordismLow.DimensionOne.evalAt_eq_of_π₀_mk_eq d h).symm))

/-- Maps out of the framed bordisms see the standard point as an equivalence. -/
theorem isEquivFor_pointElement (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C (CobordismLow.Slices.elementMap (F := frDiagram n)
      (d := Index.mk 1 (zeroIndex (n + 1))) (PBordFrGamma.point (n + 1))) := by
  have h : IsWeakEquivalence (PBordFrGamma.evalPoint (n + 1) C) :=
    ((cobordism_hypothesis_framed_proved (n + 1) C hC).2 hD).2
  obtain ⟨E, hE, hEeval⟩ := Powers.exists_coreToCoherentNat (A := PBordFrGamma (n + 1) (n + 1))
    (𝟙 (frDiagram n)) C (fun d => isWeakEquivalence_of_isIso _) hC
  have e : PBordFrGamma.evalPoint (n + 1) C = symmMonoidalFun.evalAt C
      (op (zeroIndex (n + 1))) (PBordFrGamma.point (n + 1)) := symmMonoidalFun.evalObj_eq C _
  have h' := h.of_homotopyClass_eq ((congrArg HomotopyClass.mk e).trans (hEeval _ _))
  exact (CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_iff _ C).1
    ((CobordismGeneral.Slices.isWeakEquivalence_evalAt_iff_precomp _).1
      (IsWeakEquivalence.of_comp_left hE h'))

/-- An isomorphism of indices gives an equivalence. -/
theorem isEquivFor_corepMap (hC : IsTarget C) {d d' : Index (n + 1)} (u : d ⟶ d') [IsIso u] :
    IsEquivFor C (corepMap u) := by
  refine .of_isLocal (isLocal_of_levelwise fun e => ?_) hC
  have : IsIso ((corepMap u).app e) :=
    inferInstanceAs (IsIso (discrete.map ((coyoneda.map u.op).app e)))
  exact isWeakEquivalence_of_isIso _

/-- **The negative side is the point**, for targets with duals. -/
theorem isEquivFor_minusPointMap (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C (minusPointMap n) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have := isIso_turnMap (crossingTurn n)
  have := isIso_rowPointHom n
  let d₀ : Index (n + 1) := Index.mk 1 (zeroIndex (n + 1))
  let p₁ : ((frDiagram n).obj d₀) _⦋0⦌ :=
    ((turnMap (crossingTurn n)).app d₀).app (op ⦋0⦌) (PBordFrGamma.point (n + 1))
  let u : d₀ ⟶ rowIndex n 1 ⦋0⦌ := vertexIndex 1 (rowPointHom n)
  have : IsIso u := by
    refine ⟨vertexIndex 1 (inv (rowPointHom n)), ?_, ?_⟩
    · rw [vertexIndex_comp]
      simp [vertexIndex]
      rfl
    · rw [vertexIndex_comp]
      simp [vertexIndex]
  have h₁ : IsEquivFor C (CobordismLow.Slices.elementMap p₁) := by
    rw [← CobordismGeneral.Slices.elementMap_comp]
    exact (isEquivFor_pointElement hC hD).comp (.of_isLocal (isLocal_of_isIso _) hT)
  have hu : corepMap u ≫ CobordismLow.Slices.elementMap p₁ =
      CobordismLow.Slices.elementMap (F := frDiagram n) (((frDiagram n).map u).app
        (op ⦋0⦌) p₁) := by
    ext e l f
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((frDiagram n).map_comp u f) l) _ |>.trans
      (congrArg (((frDiagram n).map f).app l) (NatTrans.naturality_apply ((frDiagram n).map u)
        (SimplexCategory.const l.unop ⦋0⦌ 0).op p₁))
  have h₂ : IsEquivFor C (CobordismLow.Slices.elementMap
      (((minusForget n).app (rowIndex n 1 ⦋0⦌)).app (op ⦋0⦌) (minusPoint n))) := by
    refine isEquivFor_elementMap_of_π₀_eq ?_ (hu ▸ (isEquivFor_corepMap hT u).comp h₁)
    exact SSet.π₀.sound
      { edge := pointPath n
        src_eq := pointPath_start
        tgt_eq := pointPath_finish }
  rw [← CobordismGeneral.Slices.elementMap_comp] at h₂
  exact IsEquivFor.of_comp_right
    (.of_isLocal (isLocal_of_levelwise isWeakEquivalence_minusForget_app) hT) h₂

end CobordismProgram.Retract
