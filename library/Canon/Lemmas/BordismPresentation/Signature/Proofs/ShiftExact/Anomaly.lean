/-
The shifts by the anomaly in a signature bordism model of the braided presentation are exact.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ShiftExact.AnomalyRealises
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ShiftExact.Assembly
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ShiftExact.GeneratorClasses
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ShiftExact.Injective
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ShiftExact.ModularWords

/-!
# The shifts of the anomaly are exact

Let a model of the braided presentation in a componentwise-signature bordism bicategory, where
signatures determine the classes, be forwarded to an input of the circle, and let its anomaly on
the cylinder shift the circle by a unit.  Then the loops of the anomaly realise the functions of
the circles and of the surfaces, the bordisms of the generating 2-cells are reached and the
shifts of the words are determined by their values; so the shifts of the anomaly are exact.

## Main results

* `BordismPresentation.Signature.isShiftExact_anomalyLoops`.
-/

open scoped CategoryTheory.Prod
open CategoryTheory Bicategory Set

noncomputable section

universe w v u₁

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismPresentation.Model Planar

variable {B : Bordism.ComponentwiseSignatureBordismBicategory}
  {N : SymMonBicat.{w, v, u₁}} {φ : braidedPresentation.{0}.Model N}
  {ψ : braidedPresentation.{0}.Model B.toSymMonBicat}

/-- **The shifts of the anomaly are exact** over lying in one class, for a model forwarded to an
input of the circle where the anomaly shifts the circle by a unit. -/
theorem isShiftExact_anomalyLoops (hdet : ∀ A A', WeightsDetermine A A')
    (hφ : IsParagraphFull φ) (π : ModelComparison φ ψ) {I : BuildInput} (hI : I.IsCircleInput)
    (ho : ∀ x, (B.obj (ψ.obj x)).manifold = I.data.obj)
    (hv : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (e : RibbonGen₁.{0} a b),
      B.cells.bord (B.cells.obj_evalWord ho a) (B.cells.obj_evalWord ho b) (ψ.hom e) ≅
        dataHom I.data e)
    (ht : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
      (x : RibbonGen₂ f g), B.cells.Forwards (B.cells.obj_evalWord ho a)
        (B.cells.obj_evalWord ho b) (B.cells.sentenceCmp ho hv f) (B.cells.sentenceCmp ho hv g)
        (ψ.hom₂ x) (dataHom₂ I.data x))
    {c : ConnectedComponents (B.obj (ψ.obj ⟨⟩)).manifold.carrier} {n : ℤ} (hn : IsUnit n)
    (hξ : IsSeamShift (B.hom₂ (ψ.paragraph anomalyCylinder))
      (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.obj ⟨⟩)))) (Finsupp.single c n))) :
    IsShiftExact π (anomalyLoops φ) (SameClass ψ) (TameClass ψ) := by
  have := connectedSpace_manifold ho ⟨⟩
  have hv₀ : componentSum (Finsupp.single c n) univ ≠ 0 := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [componentSum_single isClopen_univ, if_pos (mem_univ p)]
    exact hn.ne_zero
  have hobj := exists_anomalyLoop_isSeamShift hdet gluingLocality hasAllShifts π hφ hn hξ
  have hloops := realisesLoops_of_objects hdet gluingLocality horizontalGluingLocality
    hasAllShifts hφ hobj
  have hshifts := realisesShifts_of_objects hdet gluingLocality horizontalGluingLocality
    hasAllShifts hφ hobj fun a b e p => by
      obtain ⟨q, h⟩ | ⟨q, h⟩ := exists_inPoint_or_outPoint hI ho hv e p
      · exact .inl ⟨q, connectedComponent_eq h ▸ _root_.mem_connectedComponent⟩
      · exact .inr ⟨q, connectedComponent_eq h ▸ _root_.mem_connectedComponent⟩
  have hover := loopsOverId_anomalyLoops π hφ hdet gluingLocality hasAllShifts hv₀ hξ
  refine isShiftExact_sameClass hdet hφ hover hloops hshifts (fun a b f g e X hX => ?_) ?_
  · obtain ⟨X', hX', hr, -⟩ := exists_isReached_generator hI ho hv ht e
    exact (TwoBordism.Class.mk_eq_mk_iff.1 (hX'.trans hX.symm)).isReached hr
  · intro a b f g e v hv' v' hv'' h
    exact word_unique_anomalyLoops π hφ hdet gluingLocality hasAllShifts horizontalGluingLocality
      hv₀ hξ (injOn_sentenceShifts hφ hdet gluingLocality horizontalGluingLocality
        (isLoopFamily_anomalyLoops φ) hover hloops fun _ _ => injOn_shifts_word π hφ hdet
          gluingLocality hasAllShifts horizontalGluingLocality hv₀ hξ) e v hv' v' hv'' h

end BordismPresentation.Signature

end
