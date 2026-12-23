/-
Handleslides give equivalent link minus complexes, given comparisons for slides of upper circles.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.RankComparison
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Dual
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm

/-!
# Handleslides and the link minus complex

A slide of upper circles of a diagram with numbered pairs is compared with its reverse: a
quadruple for each gives a chain map of minus complexes between diagrams isotopic to the two ends,
an equivalence as soon as the ranks of the hat complexes, filtered by all further points, do not
grow backwards, and the quadruple of the reverse slide shows that they do not.  A slide of lower
circles is one of upper circles of the interchanged diagrams.  Isotopy, here a hypothesis, is kept
general in the property of diagrams that it needs.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.furtherPoints`: the set of the further points.
* `FloerAnalysis.Link.LinkPointed.HasSlideComparison`: what a quadruple gives for one direction.
* `FloerAnalysis.Link.LinkPointed.SlideInputs`: what the reduction takes from other theorems.

## Main results

* `FloerAnalysis.Link.LinkPointed.SlideInputs.areEquivalentForGoodPaths_of_isHandleslide`: the
  reduction.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ}

open Classical in
/-- The finite set of the further points. -/
def furtherPoints (P : LinkPointed k) : Finset P.D.Surface :=
  Finset.univ.image P.z

/-- The finite set of the further points is the range of the numbering. -/
theorem coe_furtherPoints (P : LinkPointed k) : (P.furtherPoints : Set P.D.Surface) = range P.z := by
  classical
  simp [furtherPoints]

/-- Further points of a valid diagram are off the circles. -/
theorem IsValid.furtherPoints_notMem {P : LinkPointed k} {comp : Fin k → Fin r}
    (h : P.IsValid comp) :
    ∀ p ∈ P.furtherPoints, ∀ i, p ∉ range (P.D.lower i) ∪ range (P.D.upper i) := by
  intro p hp i hi
  obtain ⟨a, rfl⟩ : p ∈ range P.z := P.coe_furtherPoints ▸ hp
  exact h.z_mem_offCurves a
    (hi.imp (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨i, h⟩)

/-- An isotopy of numbered diagrams is one of pointed diagrams. -/
theorem IsIsotopic.isIsotopic {P Q : LinkPointed k} (h : P.IsIsotopic Q) :
    P.D.IsIsotopic (P.furtherPoints : Set P.D.Surface) Q.D
      (Q.furtherPoints : Set Q.D.Surface) := by
  obtain ⟨e, hm, hl, hu⟩ := h
  rw [coe_furtherPoints, coe_furtherPoints]
  exact ⟨e, hm.image_range_w, hm.image_range_z, hl, hu⟩

variable (comp : Fin k → Fin r) (Valid : LinkPointed k → Prop)
  (Good : ∀ P : LinkPointed k, AnalyticData P.D → P.Path → Prop)

/-- The comparison for the slide from `P` to `Q`: valid diagrams isotopic to them, with data,
such that in any two generic sets of paths some two paths have hat complexes of non-decreasing
rank, with equivalent minus complexes if the ranks do not grow either. -/
def HasSlideComparison (P Q : LinkPointed k) : Prop :=
  ∃ (P₁ Q₁ : LinkPointed k) (A₁ : AnalyticData P₁.D) (B₁ : AnalyticData Q₁.D),
    (P.IsIsotopic P₁ ∧ Valid P₁) ∧ (Q.IsIsotopic Q₁ ∧ Valid Q₁) ∧
    ∀ G H, A₁.HoldsForGenericPath G → B₁.HoldsForGenericPath H →
      ∃ J J', G J ∧ H J' ∧ HS.RankLE P₁.D J P₁.furtherPoints Q₁.D J' Q₁.furtherPoints ∧
        (HS.RankLE Q₁.D J' Q₁.furtherPoints P₁.D J P₁.furtherPoints →
          Good P₁ A₁ J → Good Q₁ B₁ J' → AreRelativelyEquivalent comp P₁ J Q₁ J')

/-- What invariance under handleslides takes from other theorems, for a property `Valid` of
diagrams and a class `Good` of paths: good paths are generic, valid diagrams are valid for the
components, isotopies keep both complexes, the minus complexes pass to the interchanged
diagrams, and slides of upper circles have comparisons. -/
structure SlideInputs : Prop where
  /-- Good paths are generic. -/
  generic : ∀ P, Valid P → ∀ A : AnalyticData P.D, A.HoldsForGenericPath (Good P A)
  /-- Valid diagrams are valid for the components. -/
  isValid : ∀ P, Valid P → P.IsValid comp
  /-- Isotopies keep the minus complex. -/
  isotopy : ∀ P Q : LinkPointed k, Valid P → Valid Q → P.IsIsotopic Q →
    AreEquivalentForGoodPaths comp Good P Q
  /-- Isotopies keep the hat complex filtered by the further points. -/
  hatIsotopy : ∀ P Q : LinkPointed k, Valid P → Valid Q → P.IsIsotopic Q →
    ∀ (A : AnalyticData P.D) (A' : AnalyticData Q.D),
      AreHatEquivalentForGenericPaths A P.furtherPoints A' Q.furtherPoints
  /-- Validity passes to the interchanged diagram. -/
  valid_dual : ∀ P : LinkPointed k, Valid P → Valid P.dual
  /-- Equivalences for the interchanged diagrams give equivalences for the diagrams. -/
  dual : ∀ P Q : LinkPointed k, AreEquivalentForGoodPaths comp Good P.dual Q.dual →
    AreEquivalentForGoodPaths comp Good P Q
  /-- Slides of upper circles have comparisons. -/
  comparison : ∀ (P Q : LinkPointed k) (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface),
    Valid P → Valid Q → P.Matches Q e →
    range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower) →
    IsSmoothHandleslide (range Q.D.w ∪ range Q.z) (fun i => e ∘ P.D.upper i) Q.D.upper →
    HasSlideComparison comp Valid Good P Q

namespace SlideInputs

variable {comp Valid Good} (I : SlideInputs comp Valid Good) {P Q : LinkPointed k}
include I

/-- **Comparisons for both directions give equivalence.** -/
theorem areEquivalentForGoodPaths_of_hasSlideComparison (hP : Valid P) (hQ : Valid Q)
    (h : HasSlideComparison comp Valid Good P Q) (h' : HasSlideComparison comp Valid Good Q P) :
    AreEquivalentForGoodPaths comp Good P Q := by
  intro A A' J J' hJ hJ'
  obtain ⟨P₁, Q₁, A₁, B₁, ⟨iP, vP⟩, ⟨iQ, vQ⟩, hc⟩ := h
  obtain ⟨Q₂, P₂, B₂, A₂, ⟨iQ', vQ'⟩, ⟨iP', vP'⟩, hc'⟩ := h'
  obtain ⟨G₁, G₁', g₁, g₁', e₁⟩ := I.hatIsotopy P P₁ hP vP iP A A₁
  obtain ⟨H₁, H₁', k₁, k₁', f₁⟩ := I.hatIsotopy Q Q₁ hQ vQ iQ A' B₁
  obtain ⟨G₂, G₂', g₂, g₂', e₂⟩ := I.hatIsotopy P P₂ hP vP' iP' A A₂
  obtain ⟨H₂, H₂', k₂, k₂', f₂⟩ := I.hatIsotopy Q Q₂ hQ vQ' iQ' A' B₂
  obtain ⟨J₁, J₁', hp₁, hp₁', -, hequiv⟩ := hc _ _
    (A₁.holdsForGenericPath_forall (P := fun b : Bool => cond b G₁' (Good P₁ A₁))
      (Bool.forall_bool.2 ⟨I.generic P₁ vP A₁, g₁'⟩))
    (B₁.holdsForGenericPath_forall (P := fun b : Bool => cond b H₁' (Good Q₁ B₁))
      (Bool.forall_bool.2 ⟨I.generic Q₁ vQ B₁, k₁'⟩))
  obtain ⟨K₂, K₂', hK₂, hK₂', hle, -⟩ := hc' _ _ k₂' g₂'
  obtain ⟨L, hL₁, hL₂⟩ :=
    A.toNearlySymmetricData.exists_of_holdsForGenericPath g₁ g₂
  obtain ⟨L', hL₁', hL₂'⟩ :=
    A'.toNearlySymmetricData.exists_of_holdsForGenericPath k₁ k₂
  have hG₁ : G₁' J₁ := hp₁ true
  have hH₁ : H₁' J₁' := hp₁' true
  have hGood₁ : Good P₁ A₁ J₁ := hp₁ false
  have hGood₁' : Good Q₁ B₁ J₁' := hp₁' false
  have hrev : HS.RankLE Q₁.D J₁' Q₁.furtherPoints P₁.D J₁ P₁.furtherPoints :=
    ((((HS.rankLE_of_areEquivalent (f₁ L' J₁' hL₁' hH₁)).2.trans
      (HS.rankLE_of_areEquivalent (f₂ L' K₂ hL₂' hK₂)).1).trans hle).trans
        (HS.rankLE_of_areEquivalent (e₂ L K₂' hL₂ hK₂')).2).trans
          (HS.rankLE_of_areEquivalent (e₁ L J₁ hL₁ hG₁)).1
  exact ((I.isotopy P P₁ hP vP iP A A₁ J J₁ hJ hGood₁).trans (hequiv hrev hGood₁ hGood₁')
    (I.isValid P₁ vP).gradings).trans (I.isotopy Q Q₁ hQ vQ iQ A' B₁ J' J₁' hJ' hGood₁').symm
    (I.isValid Q₁ vQ).gradings

/-- A slide of upper circles keeps the minus complex: its reverse is one too. -/
theorem areEquivalentForGoodPaths_of_upperSlide (hP : Valid P) (hQ : Valid Q)
    (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface) (hm : P.Matches Q e)
    (hl : range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower))
    (hu : IsSmoothHandleslide (range Q.D.w ∪ range Q.z) (fun i => e ∘ P.D.upper i) Q.D.upper) :
    AreEquivalentForGoodPaths comp Good P Q := by
  have hm' : Q.Matches P e.symm := fun i => by
    simp [← (hm i).1, ← (hm i).2]
  refine I.areEquivalentForGoodPaths_of_hasSlideComparison hP hQ
    (I.comparison P Q e hP hQ hm hl hu) (I.comparison Q P e.symm hQ hP hm' ?_ ?_)
  · have := congrArg (fun s => image e.symm '' s) hl.symm
    simp only [← range_comp] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg range (funext fun i => range_comp _ _)
    · exact congrArg range (funext fun i => by simp [range_comp, image_image])
  · have := MOV.isSmoothHandleslide_pullback
      (MOV.d_eq_of_equiv e.toHomeomorph hm.image_range_w) (MOV.realDiffeomorph e) hu
    rwa [show ⇑(MOV.realDiffeomorph e).symm = ⇑e.symm from rfl, image_union,
      hm'.image_range_w, hm'.image_range_z] at this

/-- **The reduction.**  A handleslide between valid numbered diagrams gives equivalent minus
complexes for good paths. -/
theorem areEquivalentForGoodPaths_of_isHandleslide (hP : Valid P) (hQ : Valid Q)
    (h : P.IsHandleslide Q) : AreEquivalentForGoodPaths comp Good P Q := by
  obtain ⟨e, hm, ⟨hl, hu⟩ | ⟨hu, hl⟩⟩ := h
  · exact I.areEquivalentForGoodPaths_of_upperSlide hP hQ e hm hl hu
  · exact I.dual P Q (I.areEquivalentForGoodPaths_of_upperSlide (I.valid_dual P hP)
      (I.valid_dual Q hQ) e hm hu hl)

end SlideInputs

end FloerAnalysis.Link.LinkPointed

end
