import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.Vertices
import Canon.Lemmas.Supplements.HigherFusion.DiagonalFramings

/-!
# The diagonal rotations of rigid braided categories

The diagonal rotations are the identity and the half turns about the coordinate axes.  A diagonal
rotation takes a rigid braided category, given by its double delooping, to the one that is opposite
in the directions with sign `-1`.  So the action of the rotations on `Brd` has the feature (i) of
the action in Lurie's Remark 4.4.10.

## Main result

* `Supplements.Brd.exists_calculus_smul_diagonalRotation`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open FurtherTheory.RibbonTurns

noncomputable section

namespace Supplements

/-- Diagrams are equivalent when their restrictions along an equivalence of shapes are. -/
theorem AreEquivalent.of_isEquivalence {C D : Type} [SmallCategory C] [SmallCategory D]
    (Φ : C ⥤ D) [Φ.IsEquivalence] {F F' : D ⥤ SSet.{0}} (h : AreEquivalent (Φ ⋙ F) (Φ ⋙ F')) :
    AreEquivalent F F' := by
  obtain ⟨M, a, a', hM, ha, ha'⟩ := h.restrict Φ.inv
  let e (H : D ⥤ SSet.{0}) : H ≅ Φ.inv ⋙ Φ ⋙ H :=
    (Functor.leftUnitor H).symm ≪≫ Functor.isoWhiskerRight Φ.asEquivalence.counitIso.symm H
  exact ⟨M, (e F).hom ≫ a, (e F').hom ≫ a', hM,
    fun d => (isWeakEquivalence_of_isIso ((e F).hom.app d)).comp (ha d),
    fun d => (isWeakEquivalence_of_isIso ((e F').hom.app d)).comp (ha' d)⟩

/-- The cells framed by the identity are the framed boxes over the point. -/
theorem diagonalFramings.ofBox_comp_toSolid :
    ofBox ⋙ toSolid = BoxCell.toFramed.op ⋙ solidFramings.atVertex 0 1 :=
  elementsFunctor_ext (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ e => heq_of_eq
    (congrArg Quiver.Hom.op (SignedCell.toPicture_map_ofBox_map e.unop)))
    fun _ => heq_of_eq (Prod.ext (ContinuousMap.ext fun _ => map_one diagonalRotation) rfl)

variable {Y : NUpleSimplicialSpace.{0} 3} {x : Brd _⦋0⦌}

/-- On diagonally framed cells a calculus has the values of its category, read in the directions of
the framings. -/
theorem diagonalFramings.areEquivalent_values (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (Γ : FramedPictureKanExtension Y) (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) :
    AreEquivalent (toSolid ⋙ x.1) (index ⋙ Y) := by
  obtain ⟨M, a, a', hM, ha, ha'⟩ := Supplements.areEquivalent_values hY Γ
  have h : AreEquivalent (BoxCell.toFramed.op ⋙ solidFramings.atVertex 0 1 ⋙ x.1)
      (BoxCell.toIndex.op ⋙ Y) :=
    ⟨M, Functor.whiskerLeft BoxCell.toFramed.op e.inv ≫ a, a', hM,
      fun _ => (isWeakEquivalence_of_isIso _).comp (ha _), ha'⟩
  exact .of_isEquivalence ofBox ((congrArg (fun Φ => AreEquivalent (Φ ⋙ x.1)
    (BoxCell.toIndex.op ⋙ Y)) ofBox_comp_toSolid).mpr h)

/-- **The diagonal rotations act by opposites.**  If `x` is the vertex of `Brd` given by a rigid
braided category with the double delooping `Y`, then a diagonal rotation takes `x` to the vertex
given by the category whose double delooping is `Y` with the directions of the signs `-1`
reversed. -/
theorem Brd.exists_calculus_smul_diagonalRotation (δ : diagonalSigns)
    (hY : ∀ k, SSet.KanComplex (Y.obj k)) (Γ : FramedPictureKanExtension Y)
    (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) :
    ∃ Γ' : FramedPictureKanExtension ((reverse δ).op ⋙ Y), Nonempty (Γ'.G ≅
      solidFramings.atVertex 0 1 ⋙
        (smulApp rotations Brd (ULift.up (ContinuousMap.const _ (diagonalRotation δ))) x).1) := by
  set x' := smulApp rotations Brd (ULift.up (ContinuousMap.const _ (diagonalRotation δ))) x
  have h : AreEquivalent (diagonalFramings.toSolid ⋙ x'.1)
      (diagonalFramings.index ⋙ (reverse δ).op ⋙ Y) :=
    (congrArg₂ (fun Φ Ψ => AreEquivalent (Φ ⋙ x.1) (Ψ ⋙ Y))
      (diagonalFramings.map_turn_comp_toSolid δ) (diagonalFramings.map_turn_comp_index δ)).mp
        ((diagonalFramings.areEquivalent_values hY Γ e).restrict _)
  obtain ⟨M, a, a', hM, ha, ha'⟩ := (congrArg (fun Φ => AreEquivalent (Φ ⋙ x'.1) _)
    diagonalFramings.ofBox_comp_toSolid).mp (h.restrict diagonalFramings.ofBox)
  obtain ⟨_, Γ', -, -, ⟨e'⟩⟩ := x'.2.2.2 0 1
  obtain ⟨c, hc⟩ := (areEquivalent_iff_exists_component (F := BoxCell.toFramed.op ⋙ Γ'.G)
    (F' := BoxCell.toIndex.op ⋙ (reverse δ).op ⋙ Y) fun _ => hY _).1
      ⟨M, Functor.whiskerLeft BoxCell.toFramed.op e'.hom ≫ a, a', hM,
        fun _ => (isWeakEquivalence_of_isIso _).comp (ha _), ha'⟩
  exact ⟨{ Γ' with comparison := c, isWeakEquivalence_comparison := hc }, ⟨e'⟩⟩

end Supplements

end
