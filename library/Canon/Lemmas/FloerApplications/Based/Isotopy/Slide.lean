/-
Handleslides of based diagrams from isotopies, thin slides and the interchange of the families.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Reduction
import Canon.Lemmas.FloerAnalysis.Multi.CrossingTransfer

/-!
# Handleslides of based diagrams

A slide of an upper circle is an isotopy, a slide between positions of one's choice and an
isotopy.  A slide of a lower circle is one of an upper circle with the two families interchanged.
So a relation of based diagrams that can be traced through isotopies, holds for some position of
each slide and is kept by the interchange holds across every handleslide.

## Main definitions

* `FarFloer.Based.BasedDiagram.dual`: the interchanged diagram.
* `FarFloer.Based.Isotopy.IsSlideInvariant`: some position of each slide is related.

## Main results

* `FarFloer.Based.Isotopy.IsMoveRelation.of_upperSlide`: a slide of an upper circle.
* `FarFloer.Based.Isotopy.IsMoveRelation.of_lowerSlide`: a slide of a lower circle.
-/

noncomputable section

open Set Function HeegaardFloer Manifold3 FloerAnalysis
open scoped Manifold ContDiff

namespace FarFloer.Based

/-- The based diagram with the two families interchanged. -/
abbrev BasedDiagram.dual (D : BasedDiagram) : BasedDiagram :=
  { D with
    lower := D.upper
    upper := D.lower
    lower_isSmoothEmbedding := D.upper_isSmoothEmbedding
    upper_isSmoothEmbedding := D.lower_isSmoothEmbedding
    lower_disjoint := D.upper_disjoint
    upper_disjoint := D.lower_disjoint
    transverse := MOV.crosses_symm D.transverse
    w_notMem := fun m h => D.w_notMem m h.symm
    lower_component := D.upper_component
    upper_component := D.lower_component }

/-- The interchanged diagram is admissible. -/
theorem BasedDiagram.isAdmissible_dual {D : BasedDiagram} (h : D.IsAdmissible) :
    D.dual.IsAdmissible := fun φ hφ hpos y hy =>
  h φ (isPeriodicDomain_swap hφ) (fun p hp => hpos p ⟨hp.1, fun hm => hp.2 hm.symm⟩) y
    ⟨hy.1, fun hm => hy.2 hm.symm⟩

namespace Isotopy

open FloerAnalysis.Isotopy (crosses_swap)

/-- The points of circles depend only on the circles as point sets. -/
theorem circleSet_eq_of_range {X : Type*} {n m : ℕ} {a : Fin n → Circle → X}
    {b : Fin m → Circle → X} (h : range (range ∘ a) = range (range ∘ b)) :
    circleSet a = circleSet b := by
  simpa [circleSet, sUnion_range] using congrArg sUnion h

/-- `R` holds for some position of each slide of an upper circle: if the circles `b` slide to the
upper circles of an admissible diagram and make an admissible diagram with its lower circles,
then after isotopies off the basepoints of both families two related diagrams differ by it. -/
def IsSlideInvariant (R : BasedDiagram → BasedDiagram → Prop) : Prop :=
  ∀ (D : BasedDiagram) (b : Fin D.d → Circle → D.Surface) (hb : IsDiagramFamily D b)
    (hx : CurveFamily.Crosses D.lower b), D.IsAdmissible →
    (withCircles (isDiagramFamily_lower D) hb hx).IsAdmissible →
    IsSmoothHandleslide (range D.w) b D.upper →
    ∃ (a c : Fin D.d → Circle → D.Surface) (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c)
      (hac : CurveFamily.Crosses a c) (hab : CurveFamily.Crosses a b),
      IsSmoothCircleIsotopy (range D.w) D.lower a ∧ IsSmoothCircleIsotopy (range D.w) D.upper c ∧
        (withCircles ha hb hab).IsAdmissible ∧ (withCircles ha hc hac).IsAdmissible ∧
        R (withCircles ha hc hac) (withCircles ha hb hab)

variable {R : BasedDiagram → BasedDiagram → Prop} {D : BasedDiagram}
  {a b : Fin D.d → Circle → D.Surface}

/-- **A slide of an upper circle keeps a relation** that is traced through isotopies and holds
for some position of each slide. -/
theorem IsMoveRelation.of_upperSlide (hR : IsMoveRelation R) (htr : IsTranslateInvariant R)
    (hfi : IsFingerInvariant R) (hsl : IsSlideInvariant R) (hD : D.IsAdmissible)
    (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b) (hab : CurveFamily.Crosses a b)
    (hP : (withCircles ha hb hab).IsAdmissible)
    (hl : range (range ∘ a) = range (range ∘ D.lower))
    (hu : IsSmoothHandleslide (range D.w) b D.upper) : R (withCircles ha hb hab) D := by
  have hx : CurveFamily.Crosses D.lower b := crosses_swap fun j i s t hst => by
    obtain ⟨k, hk⟩ := hl.symm.le (mem_range_self i)
    exact HS.transverse_of_range_eq (hb.isSmoothEmbedding j) (ha.isSmoothEmbedding k)
      (D.lower_isSmoothEmbedding i) hk.symm (crosses_swap hab j k) hst
  have hlb : (withCircles (isDiagramFamily_lower D) hb hx).IsAdmissible := fun φ hφ hpos => by
    have e := circleSet_eq_of_range hl
    simp only [← e] at hφ hpos ⊢
    exact hP φ hφ hpos
  have h₀ : R (withCircles ha hb hab) (withCircles (isDiagramFamily_lower D) hb hx) :=
    hR.of_range_eq hl.symm rfl hP hlb
  obtain ⟨a', c, ha', hc, hac, hab', hia, hic, hab'_adm, hac_adm, hsame⟩ :=
    hsl D b hb hx hD hlb hu
  have h₁ : R D (withCircles ha' hc hac) :=
    hR.of_isotopic htr hfi hD ha' hc hac hac_adm hia hic
  have hbb : IsSmoothCircleIsotopy (range D.w) b b :=
    ⟨fun i p => b i p.2, fun i => (hb.isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl, rfl,
      fun _ _ => ⟨fun i => ⟨hb.isSmoothEmbedding i, disjoint_left.2 fun x hx ⟨k, hk⟩ =>
        hb.w_notMem k (mem_iUnion.2 ⟨i, hk ▸ hx⟩)⟩, hb.disjoint⟩⟩
  have h₂ : R (withCircles (isDiagramFamily_lower D) hb hx) (withCircles ha' hb hab') :=
    hR.of_isotopic (D := withCircles (isDiagramFamily_lower D) hb hx) htr hfi hlb
      ⟨ha'.isSmoothEmbedding, ha'.disjoint, ha'.w_notMem, ha'.component⟩
      ⟨hb.isSmoothEmbedding, hb.disjoint, hb.w_notMem, hb.component⟩ hab' hab'_adm hia hbb
  exact hR.trans (hR.trans h₀ h₂) (hR.trans (hR.symm hsame) (hR.symm h₁))

/-- **A slide of a lower circle keeps a relation** that is kept by the interchange of the
families as well. -/
theorem IsMoveRelation.of_lowerSlide (hR : IsMoveRelation R) (htr : IsTranslateInvariant R)
    (hfi : IsFingerInvariant R) (hsl : IsSlideInvariant R)
    (hdual : ∀ P Q : BasedDiagram, P.IsAdmissible → Q.IsAdmissible → R P.dual Q.dual → R P Q)
    (hD : D.IsAdmissible) (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b)
    (hab : CurveFamily.Crosses a b) (hP : (withCircles ha hb hab).IsAdmissible)
    (hu : range (range ∘ b) = range (range ∘ D.upper))
    (hl : IsSmoothHandleslide (range D.w) a D.lower) : R (withCircles ha hb hab) D :=
  hdual _ _ hP hD (hR.of_upperSlide (D := D.dual) htr hfi hsl (BasedDiagram.isAdmissible_dual hD)
    ⟨hb.isSmoothEmbedding, hb.disjoint, hb.w_notMem, hb.component⟩
    ⟨ha.isSmoothEmbedding, ha.disjoint, ha.w_notMem, ha.component⟩ (MOV.crosses_symm hab)
    (BasedDiagram.isAdmissible_dual hP) hu hl)

end Isotopy

end FarFloer.Based

end
