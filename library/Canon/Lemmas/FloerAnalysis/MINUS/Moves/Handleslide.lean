/-
Handleslides give equivalent minus complexes, given comparisons for slides of upper circles.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.Reduction
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence

/-!
# Handleslides and the minus complex

A slide of upper circles is compared with its reverse: a quadruple for each gives a chain map of
minus complexes between diagrams isotopic to the two ends, an equivalence as soon as ranks of hat
homology do not grow backwards, and the quadruple of the reverse slide shows that they do not.
A slide of lower circles is one of upper circles of the interchanged diagrams.

## Main definitions

* `FloerAnalysis.DoublyPointed.HasSlideComparison`: what a quadruple gives for one direction.
* `FloerAnalysis.DoublyPointed.SlideInputs`: what the reduction takes from other theorems.

## Main results

* `FloerAnalysis.DoublyPointed.areRelativelyEquivalent_of_hasSlideComparison`: both directions.
* `FloerAnalysis.DoublyPointed.areRelativelyEquivalent_of_isHandleslide`: the reduction.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FloerAnalysis.DoublyPointed

variable {Valid : DoublyPointed → Prop}
  {Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop}

/-- Two generic sets of paths meet. -/
private theorem exists_path_of_generic {P : DoublyPointed} (A : AnalyticData P.D)
    {G H : P.Path → Prop} (hG : A.HoldsForGenericPath G) (hH : A.HoldsForGenericPath H) :
    ∃ J, G J ∧ H J := by
  obtain ⟨t, -, hd, ht⟩ := A.holdsForGenericPath_forall (P := fun b : Bool => cond b G H)
    (Bool.forall_bool.2 ⟨hH, hG⟩)
  obtain ⟨J, hJ⟩ := hd.nonempty_iff.2 (by
    obtain ⟨K, hK⟩ := A.toNearlySymmetricData.exists_isNearlySymmetric
    exact ⟨⟨fun _ => K, hK.2, fun _ _ => hK⟩⟩)
  exact ⟨J.1, ht J hJ true, ht J hJ false⟩

/-- The comparison for the slide from `P` to `Q`: valid doubly pointed diagrams isotopic to them,
with data, such that in any two generic sets of paths some two paths have hat complexes of
non-decreasing rank, with equivalent minus complexes if the ranks do not grow either. -/
def HasSlideComparison (Valid : DoublyPointed → Prop)
    (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop) (P Q : DoublyPointed) : Prop :=
  ∃ (P₁ Q₁ : DoublyPointed) (A₁ : AnalyticData P₁.D) (B₁ : AnalyticData Q₁.D),
    (P.D.IsIsotopic {P.z} P₁.D {P₁.z} ∧ Valid P₁) ∧
    (Q.D.IsIsotopic {Q.z} Q₁.D {Q₁.z} ∧ Valid Q₁) ∧
    ∀ G H, A₁.HoldsForGenericPath G → B₁.HoldsForGenericPath H →
      ∃ J J', G J ∧ H J' ∧ HS.RankLE P₁.D J {P₁.z} Q₁.D J' {Q₁.z} ∧
        (HS.RankLE Q₁.D J' {Q₁.z} P₁.D J {P₁.z} → Good P₁ A₁ J → Good Q₁ B₁ J' →
          P₁.AreRelativelyEquivalent J Q₁ J')

/-- What invariance under handleslides takes from other theorems, for a property `Valid` of
diagrams and a class `Good` of paths: good paths are generic, valid diagrams have relative
gradings, isotopies keep both complexes, the minus complexes pass to the interchanged diagrams,
and slides of upper circles have comparisons. -/
structure SlideInputs (Valid : DoublyPointed → Prop)
    (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop) : Prop where
  /-- Good paths are generic. -/
  generic : ∀ P, Valid P → ∀ A : AnalyticData P.D, A.HoldsForGenericPath (Good P A)
  /-- Valid diagrams have relative gradings. -/
  gradings : ∀ P, Valid P → ∃ M A, P.IsRelativeGrading M A
  /-- Isotopies keep the minus complex. -/
  isotopy : ∀ P Q : DoublyPointed, Valid P → Valid Q → P.D.IsIsotopic {P.z} Q.D {Q.z} →
    ∀ A A' J J', Good P A J → Good Q A' J' → P.AreRelativelyEquivalent J Q J'
  /-- Isotopies keep the hat complex. -/
  hatIsotopy : ∀ P Q : DoublyPointed, Valid P → Valid Q → P.D.IsIsotopic {P.z} Q.D {Q.z} →
    ∀ (A : AnalyticData P.D) (A' : AnalyticData Q.D),
      AreHatEquivalentForGenericPaths A {P.z} A' {Q.z}
  /-- Validity passes to the interchanged diagram. -/
  valid_dual : ∀ P : DoublyPointed, Valid P → Valid ⟨Duality.dual P.D, P.m, P.k_eq_one, P.z⟩
  /-- Equivalences for the interchanged diagrams give equivalences for the diagrams. -/
  dual : ∀ P Q : DoublyPointed, Valid P → Valid Q →
    (∀ A A' J J', Good ⟨Duality.dual P.D, P.m, P.k_eq_one, P.z⟩ A J →
      Good ⟨Duality.dual Q.D, Q.m, Q.k_eq_one, Q.z⟩ A' J' →
      DoublyPointed.AreRelativelyEquivalent ⟨Duality.dual P.D, P.m, P.k_eq_one, P.z⟩ J
        ⟨Duality.dual Q.D, Q.m, Q.k_eq_one, Q.z⟩ J') →
    ∀ A A' J J', Good P A J → Good Q A' J' → P.AreRelativelyEquivalent J Q J'
  /-- Slides of upper circles have comparisons. -/
  comparison : ∀ (P Q : DoublyPointed) (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface),
    Valid P → Valid Q → e '' range P.D.w = range Q.D.w → e '' {P.z} = {Q.z} →
    range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower) →
    IsSmoothHandleslide (range Q.D.w ∪ {Q.z}) (fun i => e ∘ P.D.upper i) Q.D.upper →
    HasSlideComparison Valid Good P Q

namespace SlideInputs

variable (I : SlideInputs Valid Good) {P Q : DoublyPointed}
include I

/-- **Comparisons for both directions give equivalence.** -/
theorem areRelativelyEquivalent_of_hasSlideComparison (hP : Valid P) (hQ : Valid Q)
    (h : HasSlideComparison Valid Good P Q) (h' : HasSlideComparison Valid Good Q P)
    {A : AnalyticData P.D} {A' : AnalyticData Q.D} {J : P.Path} {J' : Q.Path}
    (hJ : Good P A J) (hJ' : Good Q A' J') : P.AreRelativelyEquivalent J Q J' := by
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
  obtain ⟨L, hL₁, hL₂⟩ := exists_path_of_generic A g₁ g₂
  obtain ⟨L', hL₁', hL₂'⟩ := exists_path_of_generic A' k₁ k₂
  have hG₁ : G₁' J₁ := hp₁ true
  have hH₁ : H₁' J₁' := hp₁' true
  have hGood₁ : Good P₁ A₁ J₁ := hp₁ false
  have hGood₁' : Good Q₁ B₁ J₁' := hp₁' false
  have hrev : HS.RankLE Q₁.D J₁' {Q₁.z} P₁.D J₁ {P₁.z} :=
    ((((HS.rankLE_of_areEquivalent (f₁ L' J₁' hL₁' hH₁)).2.trans
      (HS.rankLE_of_areEquivalent (f₂ L' K₂ hL₂' hK₂)).1).trans hle).trans
        (HS.rankLE_of_areEquivalent (e₂ L K₂' hL₂ hK₂')).2).trans
          (HS.rankLE_of_areEquivalent (e₁ L J₁ hL₁ hG₁)).1
  exact ((I.isotopy P P₁ hP vP iP A A₁ J J₁ hJ hGood₁).trans (hequiv hrev hGood₁ hGood₁')
    (I.gradings P₁ vP)).trans (I.isotopy Q Q₁ hQ vQ iQ A' B₁ J' J₁' hJ' hGood₁').symm
    (I.gradings Q₁ vQ)

/-- A slide of upper circles keeps the minus complex: its reverse is one too. -/
theorem areRelativelyEquivalent_of_upperSlide (hP : Valid P) (hQ : Valid Q)
    (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface) (hw : e '' range P.D.w = range Q.D.w)
    (hez : e '' {P.z} = {Q.z})
    (hl : range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower))
    (hu : IsSmoothHandleslide (range Q.D.w ∪ {Q.z}) (fun i => e ∘ P.D.upper i) Q.D.upper)
    {A : AnalyticData P.D} {A' : AnalyticData Q.D} {J : P.Path} {J' : Q.Path}
    (hJ : Good P A J) (hJ' : Good Q A' J') : P.AreRelativelyEquivalent J Q J' := by
  have hw' : e.symm '' range Q.D.w = range P.D.w := by simp [← hw, image_image]
  have hez' : e.symm '' {Q.z} = {P.z} := by
    simp [← hez]
  refine I.areRelativelyEquivalent_of_hasSlideComparison hP hQ
    (I.comparison P Q e hP hQ hw hez hl hu)
    (I.comparison Q P e.symm hQ hP hw' hez' ?_ ?_) hJ hJ'
  · have := congrArg (fun s => image e.symm '' s) hl.symm
    simp only [← range_comp] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg range (funext fun i => range_comp _ _)
    · exact congrArg range (funext fun i => by simp [range_comp, image_image])
  · have := MOV.isSmoothHandleslide_pullback (MOV.d_eq_of_equiv e.toHomeomorph hw)
      (MOV.realDiffeomorph e) hu
    rwa [show ⇑(MOV.realDiffeomorph e).symm = ⇑e.symm from rfl, image_union, hw', hez'] at this

/-- **The reduction.**  A handleslide between valid doubly pointed diagrams gives equivalent
minus complexes for good paths. -/
theorem areRelativelyEquivalent_of_isHandleslide (hP : Valid P) (hQ : Valid Q)
    (h : P.D.IsHandleslide {P.z} Q.D {Q.z}) {A : AnalyticData P.D} {A' : AnalyticData Q.D}
    {J : P.Path} {J' : Q.Path} (hJ : Good P A J) (hJ' : Good Q A' J') :
    P.AreRelativelyEquivalent J Q J' := by
  obtain ⟨e, hw, hez, ⟨hl, hu⟩ | ⟨hu, hl⟩⟩ := h
  · exact I.areRelativelyEquivalent_of_upperSlide hP hQ e hw hez hl hu hJ hJ'
  · exact I.dual P Q hP hQ
      (fun B B' K K' hK hK' => I.areRelativelyEquivalent_of_upperSlide (I.valid_dual P hP)
        (I.valid_dual Q hQ) e hw hez hu hl hK hK') A A' J J' hJ hJ'

end SlideInputs

end FloerAnalysis.DoublyPointed
