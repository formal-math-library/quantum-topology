/-
Moving a strict adjunction to a given left arrow.
-/
import Canon.CobordismProgram.UnitSourceArrows
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.TwoModules
import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.HalfIntervalTarget
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.AdjunctionArrows
import Canon.Lemmas.HigherFusion.Condensation.CellsYoneda

/-!
# The left arrow on the nose

The walking arrow includes in the walking adjunction as the left adjoint. So a strict adjunction in
an injectively fibrant space, whose left arrow lies in the component of a given arrow, is homotopic
to one with that arrow as left arrow.

* `HigherFusion.exists_exact_leftArrow`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram

noncomputable section

namespace HigherFusion

open AdjunctionCells (one two)

/-- The walking arrow maps into the walking adjunction as the left adjoint. -/
theorem mono_desc_leftAdjoint :
    Mono (representable.desc (a := CobordismProgram.arrowIndex 2) (C := adjunctionShape)
      FreeAdjunctionCell.leftAdjoint) := by
  have hinj : ∀ {K : (Fin 3 → SimplexCategory)ᵒᵖ} (f g : K.unop ⟶ CobordismProgram.arrowIndex 2),
      adjunctionCells.map f.op FreeAdjunctionCell.leftAdjoint =
        adjunctionCells.map g.op FreeAdjunctionCell.leftAdjoint → f = g := by
    intro K f g e
    funext i
    fin_cases i
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      have hx : ∀ a b : Fin 2, (if a = 0 then (1 : Fin 3) else 2) = (if b = 0 then 1 else 2) →
          a = b := by decide
      exact hx _ _ (congrFun (congrArg FreeAdjunctionCell.obj e) x)
    all_goals exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
  have : ∀ K, Mono ((representable.desc (a := CobordismProgram.arrowIndex 2) (C := adjunctionShape)
      FreeAdjunctionCell.leftAdjoint).app K) := fun K => by
    have : ∀ m, Mono (((representable.desc (a := CobordismProgram.arrowIndex 2)
        (C := adjunctionShape) FreeAdjunctionCell.leftAdjoint).app K).app m) := fun m =>
      (mono_iff_injective _).2 fun f g e => ULift.ext _ _ (hinj f.down g.down e)
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- **A strict adjunction moves to any left arrow in the component of its own**, by a homotopy. -/
theorem exists_exact_leftArrow {X : NUpleSimplicialSpace.{0} 3}
    (fX : Canon.IsInjectivelyFibrant X) (a : adjunctionShape ⟶ X)
    (a₀ : (X.obj (op (CobordismProgram.arrowIndex 2))) _⦋0⦌)
    (h : SSet.π₀.mk ((a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
      FreeAdjunctionCell.leftAdjoint) = SSet.π₀.mk a₀) :
    ∃ a' : adjunctionShape ⟶ X,
      SSet.π₀.mk (coherentNat.ofNatTrans a') = SSet.π₀.mk (coherentNat.ofNatTrans a) ∧
      (a'.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint =
        a₀ ∧
      objMap a' one = (sourceMap X).app (op ⦋0⦌) a₀ ∧
      objMap a' two = (X.map (HalfInterval.targetHom 2).op).app (op ⦋0⦌) a₀ := by
  let K := CobordismProgram.arrowIndex 2
  let i : representable K ⟶ adjunctionShape :=
    representable.desc FreeAdjunctionCell.leftAdjoint
  have hgen : ∀ {C : NUpleSimplicialSpace.{0} 3} (c : (C.obj (op K)) _⦋0⦌),
      generatorValue (representable.desc c) = c := fun {C} c => by
    change (C.obj (op K)).map (⦋0⦌.const ⦋0⦌ 0).op ((C.map (𝟙 (op K))).app (op ⦋0⦌) c) = c
    rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id, (C.obj _).map_id, C.map_id]
    rfl
  have hi : ∀ b : adjunctionShape ⟶ X, generatorValue (i ≫ b) =
      (b.app (op K)).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint := fun b =>
    congrArg ((b.app (op K)).app (op ⦋0⦌)) (hgen (C := adjunctionShape) _)
  have hv : SSet.π₀.mk (coherentNat.ofNatTrans (i ≫ a)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (representable.desc a₀)) := by
    refine ((Condensation.representableUniversalElement K).isWeakEquivalence_evalAt
      X).bijective_mapπ₀.1 ?_
    refine ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
      (coherentNat.evalAt_ofNatTrans (i ≫ a) _ _))).trans (Eq.trans ?_ ((SSet.mapπ₀_mk _ _).trans
        (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans _ _ _))).symm)
    exact (congrArg SSet.π₀.mk (hi a)).trans (h.trans (congrArg SSet.π₀.mk (hgen a₀)).symm)
  have := mono_desc_leftAdjoint
  obtain ⟨a', ha', hh⟩ :=
    BarResolution.exists_extension_of_homotopic i fX a (representable.desc a₀) hv
  have hl : (a'.app (op K)).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint = a₀ :=
    (hi a').symm.trans ((congrArg generatorValue ha').trans (hgen a₀))
  refine ⟨a', hh, hl, ?_, ?_⟩
  · refine Eq.trans ?_ (congrArg ((sourceMap X).app (op ⦋0⦌)) hl)
    exact (congrArg (objMap a') (FreeAdjunctionCell.ext_of_forall (by decide) (by decide)
      (by decide) : one = adjunctionCells.map (sourceHom 2).op
        FreeAdjunctionCell.leftAdjoint)).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (a'.naturality (sourceHom 2).op) (op ⦋0⦌)) _)
  · refine Eq.trans ?_ (congrArg ((X.map (HalfInterval.targetHom 2).op).app (op ⦋0⦌)) hl)
    exact (congrArg (objMap a') (FreeAdjunctionCell.ext_of_forall (by decide) (by decide)
      (by decide) : two = adjunctionCells.map (HalfInterval.targetHom 2).op
        FreeAdjunctionCell.leftAdjoint)).trans
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (a'.naturality (HalfInterval.targetHom 2).op) (op ⦋0⦌)) _)

end HigherFusion

end
