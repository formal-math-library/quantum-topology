/-
Objects labelled by finite conformal nets are fully dualizable.
-/
import Canon.Lemmas.StatementNotions.ConformalNets.DefectAdjunctions
import Canon.Lemmas.StatementNotions.ConformalNets.NetPairing
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.ExactPairing
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.MonoidalClasses
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.SegalAdjunctions

/-!
# Objects labelled by finite conformal nets are fully dualizable

Along a monoidal equivalence from a symmetric monoidal 3-fold Segal space to a dicategory object of
conformal nets, an object labelled by a finite net has a dual, with evaluation and coevaluation that
have adjoints of all orders.

## Main results

* `FieldTheoryResults.isFullyDualizable_of_net`
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open FieldTheoryResults.ConformalNets StatementNotions StatementNotions.ConformalNets HigherCat.SegalDiagram

noncomputable section

namespace FieldTheoryResults

open HomotopyOneCategory HomotopyTwoCategory

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hT : IsSymmetricMonoidalComplete T)
  {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}

variable {hT} in
/-- A larger set of members. -/
theorem IsClassIn.mono {S S' : ∀ {a b : OneBicat hT}, (a ⟶ b) → Prop}
    (h : ∀ {a b : OneBicat hT} (f : a ⟶ b), S f → S' f) {p q : hoCat (T.obj (1 : ℕ))} {φ : p ⟶ q}
    (hφ : IsClassIn S φ) : IsClassIn S' φ := by
  obtain ⟨a, b, f, i, j, hf, e⟩ := hφ
  exact ⟨a, b, f, i, j, h f hf, e⟩

/-- **An object has a dual when its image has one.** -/
theorem exists_exactPairing_of_homotopyTwoCategory
    {F : Bicat.of (OneBicat hT) ⥤ᵖ HomotopyTwoCategory C} (hF : F.IsBiequivalence)
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (delooping C) F) {a b : HoCat C}
    (p : ExactPairing a b) {x : (T.obj (1 : ℕ)).Obj}
    (i : (classFunctor hT F).obj ⟨⟨x⟩⟩ ≅ (HoCat.toDelooping C).obj b) :
    letI : MonoidalCategory (hoCat (T.obj (1 : ℕ))) :=
      (FusionFieldTheory.segalDiagram_hoDiagram hT).monoidalCategory
    ∃ (y : (T.obj (1 : ℕ)).Obj) (q : ExactPairing (hoCat.mk y) (hoCat.mk x)),
      IsClassIn (hA := hT) (fun f => Nonempty (Arrow.mk ((classFunctor hT F).map (homMk f)) ≅
        Arrow.mk ((HoCat.toDelooping C).map p.coevaluation'))) q.coevaluation' ∧
      IsClassIn (hA := hT) (fun f => Nonempty (Arrow.mk ((classFunctor hT F).map (homMk f)) ≅
        Arrow.mk ((HoCat.toDelooping C).map p.evaluation'))) q.evaluation' := by
  obtain ⟨_⟩ := HoCat.nonempty_monoidal_toDelooping C
  obtain ⟨p₁, ⟨hp₁⟩, ⟨hp₁'⟩⟩ := exists_exactPairing_obj (HoCat.toDelooping C) p
  have h : (classFunctor hT F).IsEquivalence := isEquivalence_map F hF
  obtain ⟨⟨⟨y⟩⟩, ⟨j⟩⟩ := h.essSurj.mem_essImage ((HoCat.toDelooping C).obj a)
  obtain ⟨q, hq, hq'⟩ := exists_exactPairing_of_classes hT (classFunctor hT F)
    (nonempty_monoidal_classFunctor hT hM) p₁ j i
  exact ⟨y, q, hq.mono fun _ k => k.map (· ≪≫ hp₁), hq'.mono fun _ k => k.map (· ≪≫ hp₁')⟩

/-- **An object labelled by a finite net is fully dualizable.** -/
theorem isFullyDualizable_of_net {F : Bicat.of (OneBicat hT) ⥤ᵖ HomotopyTwoCategory C}
    (hF : F.IsBiequivalence)
    (hF' : ∀ {a b : OneBicat hT} {f g : a ⟶ b} {η : f ⟶ g},
      IsAmbidextrous (F.map₂ η) → IsAmbidextrousCell (n := 0) η)
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (delooping C) F) {S : SpatialTensor}
    {O : Operations} (hS : HasNetTensorCells S C.toCells)
    (hO : IsNetsDicategory O C.toTransformations) (A : FiniteNet) {x : (T.obj (1 : ℕ)).Obj}
    (i : (classFunctor hT F).obj ⟨⟨x⟩⟩ ≅ (HoCat.toDelooping C).obj (netObject hO A)) :
    IsFullyDualizable T x := by
  obtain ⟨B, τ, r, s, ⟨hr, hs⟩, hrs, hsr⟩ := exists_adjoint_defects hO A
  obtain ⟨p, ⟨hp⟩, ⟨hp'⟩⟩ := ConformalNets.exists_exactPairing hO hS A hr hs
  obtain ⟨y, q, hq, hq'⟩ := exists_exactPairing_of_homotopyTwoCategory hT hF hM p i
  let S {a b : OneBicat hT} (f : a ⟶ b) : Prop :=
    Nonempty (Arrow.mk (homMk (F.map f)) ≅ Arrow.mk (homMk ((defectReading hO).one r))) ∨
      Nonempty (Arrow.mk (homMk (F.map f)) ≅ Arrow.mk (homMk ((defectReading hO).one s)))
  have hcoev : IsClassIn S q.coevaluation' := hq.mono fun _ k =>
    Or.inr (k.map (· ≪≫ (HoCat.classes C).mapArrow.mapIso hp))
  have hev : IsClassIn S q.evaluation' := hq'.mono fun _ k =>
    Or.inl (k.map (· ≪≫ (HoCat.classes C).mapArrow.mapIso hp'))
  have hE := hF.2
  let hP := FusionFieldTheory.segalDiagram_hoDiagram hT
  let m : MonoidalCategory (hoCat (T.obj (1 : ℕ))) := hP.monoidalCategory
  let _ : @SymmetricCategory (hoCat (T.obj (1 : ℕ))) _ m := hP.symmetricCategory
  refine isFullyDualizable_of_exactPairing (nonempty_inducedComparisons_fold hT.1 hP) S ?_
    (BraidedCategory.exactPairing_swap (hoCat.mk y) (hoCat.mk x))
    (hcoev.comp_right (β_ (hoCat.mk x) (hoCat.mk y)).symm)
    (hev.comp_left (β_ (hoCat.mk y) (hoCat.mk x)))
  rintro a b f (⟨⟨j⟩⟩ | ⟨⟨j⟩⟩)
  · obtain ⟨g, hg, k⟩ := exists_hasCellAdjunction_right hE hF' hrs j
    obtain ⟨g', hg', k'⟩ := exists_hasCellAdjunction_left hE hF' hsr j
    exact ⟨⟨g, Or.inr hg, k⟩, g', Or.inr hg', k'⟩
  · obtain ⟨g, hg, k⟩ := exists_hasCellAdjunction_right hE hF' hsr j
    obtain ⟨g', hg', k'⟩ := exists_hasCellAdjunction_left hE hF' hrs j
    exact ⟨⟨g, Or.inl hg, k⟩, g', Or.inl hg', k'⟩

end FieldTheoryResults
