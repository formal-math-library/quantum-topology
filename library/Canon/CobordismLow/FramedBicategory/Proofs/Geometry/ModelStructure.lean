import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ModelReach
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Model

/-!
# Values of sentences in a model in framed bordisms

In the framed bordism bicategory the structure 1-morphisms are the arcs over the structural
bijections, so a model whose points are the standard points and whose evaluation is the elbow
reaches every framed bordism out of the unit as soon as it reaches the turned coevaluations.

## Main results

* `CobordismLow.FramedModel.exists_evalHom_iso`: 1-morphisms out of the unit are reached.
-/

open CategoryTheory Bicategory Canon SymmetricMonoidalComputad
open Canon.Bord2.Oriented (Point)

noncomputable section

namespace CobordismLow.FramedModel

open FramedPoints FramedPoints.Bijection in
/-- A model with the standard points and the evaluation, in which every turned coevaluation is a
value, reaches every 1-morphism out of the unit. -/
theorem exists_evalHom_iso (I : FreeFramed.computad.Interpretation FramedPoints)
    (hobj : ∀ p, I.obj p = standardPoint p)
    (hev : ∃ N : pairEnd ⟶ FramedPoints.empty,
      HEq (I.hom FreeFramed.Elbow.ev) N ∧ Nonempty (N ≅ ev))
    (hstate : ∀ n : ℤ, ∃ (s : Sentence FreeFramed.computad.Hom .unit
        (.tensor (.of .plus) (.of .minus))) (N : FramedPoints.empty ⟶ pairEnd),
      HEq (I.evalHom s) N ∧ Nonempty (N ≅ stateTurn n))
    {w : Word Point} (k : I.evalObj .unit ⟶ I.evalObj w) :
    ∃ g, Nonempty (I.evalHom g ≅ k) := by
  obtain ⟨N, hN, hi⟩ := hev
  refine FramedBordism.exists_sentence_iso (V := fun {a b} s ↦ I.evalHom s)
    (eval_eq_wordPoints rfl (fun _ _ ↦ rfl) hobj) (fun a ↦ ⟨Iso.refl _⟩)
    (fun f g ↦ ⟨Iso.refl _⟩) (fun f g ↦ HEq.rfl) (fun a b c ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_)
    (fun a b ↦ ?_) ⟨.of .ev, N, hN, hi⟩ hstate k
  · refine ⟨assoc _ _ _, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
    all_goals
      refine (toFun_assoc ?_).trans (by simp [assocPoint])
    · exact pointTag_zero_mem_iff.2 (pointTag_zero_mem_iff.2 hu)
    · exact pointTag_zero_mem_iff.2 (pointTag_one_mem_iff.2 hu)
    · exact pointTag_one_mem_iff.2 hu
  · exact ⟨Bijection.leftUnit _,
      fun u hu ↦ (Bijection.toFun_leftUnit (pointTag_one_mem_iff.2 hu)).trans
      (unshiftCoords_pointTag 1 u), ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  · refine ⟨(Bijection.rightUnit _).symm, fun u hu ↦ toFun_of_mem _ hu, ⟨Iso.refl _⟩, ?_⟩
    exact ⟨Iso.refl _⟩
  · exact ⟨braid _ _,
      fun u hu ↦ (toFun_braid (pointTag_zero_mem_iff.2 hu)).trans (splitPoint_left _ _ u),
      fun u hu ↦ (toFun_braid (pointTag_one_mem_iff.2 hu)).trans (splitPoint_right _ _ u),
      ⟨Iso.refl _⟩⟩

end CobordismLow.FramedModel
