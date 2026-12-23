/-
The square of two edges side by side.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HandleSquare
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.ParallelLoops
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquarePatterns
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareTubes

/-!
# Two edges side by side

Two components joined and a handle inserted at the neck and turned to one tube of its torus, and
the same with the other tube, are a square over two edges between the first two components: the
neck becomes in each the other tube.

## Main results

* `BordismPresentation.StandardPiece.IsHandleValue.exists_turned`: a handle followed by a
  diffeomorphism.
* `BordismPresentation.StandardPiece.hasLeadingSquares_parallel`: the squares.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation MappingClass Surgery Model
open Lyubashenko.MappingClass
open StandardAction (IsComponentAction componentMod)
open StandardHandle (closed)

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {J : BuildInput}

section Turned

variable {hI : J.IsCircleInput} {hA : J.data.IsAnomalyFree} {ι : J.mul.carrier → ℂ}
  {hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι}
  {ρ : ∀ h, componentMod (builtModel hA) h →* Aut (φ.sentence (closedComponentSentence h))}
  {H : IsComponentAction (builtModel hA) φ ρ}

/-- A handle followed by a diffeomorphism of its target. -/
theorem IsHandleValue.comp_diffeo {hs hs' hs₁ : List ℕ}
    {x : standardSurface (builtModel hA) hs ⟶ standardSurface (builtModel hA) hs'}
    {γ : C(Circle, (standardSurface (builtModel hA) hs').carrier)}
    {z : closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs'}
    {z' : closed (dataOfModel φ) hs' ⟶ closed (dataOfModel φ) hs}
    (h : IsHandleValue hI hι H x γ z z')
    {g : (standardSurface (builtModel hA) hs').carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hA) hs₁).carrier}
    {hg : (standardSurface (builtModel hA) hs').orientation.Preserves
      (standardSurface (builtModel hA) hs₁).orientation g}
    {n : closed (dataOfModel φ) hs' ⟶ closed (dataOfModel φ) hs₁}
    {n' : closed (dataOfModel φ) hs₁ ⟶ closed (dataOfModel φ) hs'}
    (hn : mapValue H g hg = ofClosed φ n)
    (hn' : mapValue H g.symm (preserves_symm g hg) = ofClosed φ n') :
    IsHandleValue hI hι H (x ≫ Hom.ofDiffeo g hg)
      ((g.toHomeomorph : C((standardSurface (builtModel hA) hs').carrier,
        (standardSurface (builtModel hA) hs₁).carrier)).comp γ) (z ≫ n) (n' ≫ z') := by
  have e := (mapValue_surfaceDiffeo_refl H hs).trans (ofClosed_id φ _).symm
  have cast : ∀ {y y' : standardSurface (builtModel hA) hs ⟶ standardSurface (builtModel hA) hs₁}
      {δ z₁ z₂ w₁ w₂}, IsHandleValue hI hι H y δ z₁ w₁ → y = y' → z₁ = z₂ → w₁ = w₂ →
      IsHandleValue hI hι H y' δ z₂ w₂ := by
    rintro _ _ _ _ _ _ _ h rfl rfl rfl
    exact h
  have h' := IsHandleValue.move h e (mapValue_symm_eq H e (Category.id_comp _)) hn hn'
  refine cast h' (IsModelValue.eq H h'.isModelValue ?_) (Category.id_comp _)
    (congrArg (CategoryStruct.comp n') (Category.comp_id _))
  rw [Category.id_comp, ofClosed_comp, ← hn]
  exact h.isModelValue.comp (isModelValue_ofDiffeo H g hg)

end Turned

variable {hI : J.IsCircleInput} {ι : J.mul.carrier → ℂ}
  {hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι}
  {ρ : ∀ g, componentMod (builtModel hI.isAnomalyFree_data) g →*
    Aut (φ.sentence (closedComponentSentence g))}
  {H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ}
  {cover exists_translate natural}
  {b : Aut (torus (dataOfModel φ))}
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
  (V : ∀ g, ℕ → Set (componentValue (builtModel hI.isAnomalyFree_data) g).carrier)
  (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
    g).toHandleData.IsClosedHandleTwists g)
  (hcurves : ∀ g, 1 ≤ g → IsHandleCurves g (componentMeridian (I := J) (collarWidth / 2) g)
    (componentLongitude (I := J) ι g) (V g))
  (htwist : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ q,
    Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
      (humphriesChain (componentMeridian (I := J) (collarWidth / 2) g)
        (componentLongitude (I := J) ι g) (V g) i)
      (if Action.twistSign then QuotientGroup.mk (toMember q)
        else (QuotientGroup.mk (toMember q))⁻¹))
  (hval : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∀ q,
    Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
      (humphriesChain (componentMeridian (I := J) (collarWidth / 2) g)
        (componentLongitude (I := J) ι g) (V g) i)
      (if Action.twistSign then QuotientGroup.mk (toMember q)
        else (QuotientGroup.mk (toMember q))⁻¹) →
    HEq (ρ g (QuotientGroup.mk (toMember q))).hom
      ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
        g).toHandleData.chainTwist i).hom)
  (hb : b.hom = (dataOfModel φ).dehnTwistA)

include hT hcurves htwist hval hb in
/-- **Squares over two edges side by side.** -/
theorem hasLeadingSquares_parallel :
    HasLeadingSquares (builtModel hI.isAnomalyFree_data)
      (builtPieces hI hι H cover exists_translate natural) 2
      (fun i => if i then 1 else 0) fun i => if i then 1 else 0 := by
  intro hs hl P Q hP hQ
  obtain ⟨a, hs, rfl⟩ : ∃ a l, hs = a :: l := by
    cases hs with
    | nil => simp at hl
    | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨c, hs, rfl⟩ : ∃ c l, hs = c :: l := by
    cases hs with
    | nil => simp at hl
    | cons c l => exact ⟨c, l, rfl⟩
  have hD : (dataOfModel φ).IsModular := (isAnomalyFree_dataOfModel φ).1
  obtain rfl : b = Position.loopTwist hD := Iso.ext (hb.trans (Position.loopTwist_hom hD).symm)
  obtain ⟨x, γ, hx, hxc, hγ⟩ := exists_isHandleValue_insert hI hι V H hT hcurves htwist hval hb
    (c + a) ⟨a, by omega⟩ hs
  obtain ⟨f, hf, hfv, hfc⟩ := exists_turnRight hI hι V H hT hcurves htwist hval
    (⟨a, by omega⟩ : Fin (c + a + 1)) hs
  obtain ⟨f', hf', hfv', hfc'⟩ := exists_turnLeft hI hι V H hT hcurves htwist hval
    (⟨a, by omega⟩ : Fin (c + a + 1)) hs
  obtain ⟨hR, cR⟩ := hfc x hxc γ hx.isBelt hγ
  obtain ⟨hM, cM⟩ := hfc' x hxc γ hx.isBelt hγ
  have turned : ∀ {y : Aut (torus (dataOfModel φ))}
      {u : (standardSurface (builtModel hI.isAnomalyFree_data) ((c + a + 1) :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface (builtModel hI.isAnomalyFree_data) ((c + a + 1) :: hs)).carrier}
      {hu : (standardSurface (builtModel hI.isAnomalyFree_data)
          ((c + a + 1) :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) ((c + a + 1) :: hs)).orientation u},
      mapValue H u hu = ofClosed φ (hs := (c + a + 1) :: hs) (hs' := (c + a + 1) :: hs)
        ((StandardSquare.tubeTurn (dataOfModel φ) (c + a) a y).hom ▷
          closed (dataOfModel φ) hs) →
      IsHandleValue hI hι H (x ≫ Hom.ofDiffeo u hu)
        ((u.toHomeomorph : C(_, _)).comp γ)
        (StandardSquare.tubeInsert a c hs y) (StandardSquare.tubeRemove a c hs y) :=
    fun {y} u hu e => hx.comp_diffeo e (mapValue_symm_eq H (hs := (c + a + 1) :: hs)
      (hs' := (c + a + 1) :: hs) e
      ((comp_whiskerRight _ _ _).symm.trans
        ((congrArg (· ▷ _) (Iso.hom_inv_id _)).trans (id_whiskerRight _ _))))
  have hstand : ∀ R : Bool →
      (closedValue (builtModel hI.isAnomalyFree_data) (a :: c :: hs)).carrier,
      (∀ i, InPlace (builtModel hI.isAnomalyFree_data) (if i then 1 else 0) (a :: c :: hs) (R i)) →
      StandsOn (Cell.cls (builtModel hI.isAnomalyFree_data) (.join a c hs))
        (joinBelt hI hI.isAnomalyFree_data a c hs)
        fun i => surfaceEquiv (closedValue _ (a :: c :: hs)) (R i) := fun R hR z => by
    obtain ⟨w, hw⟩ := hR false
    obtain ⟨r, ⟨w', hw'⟩, hr⟩ := hR true
    subst hw'
    refine (standsOn_joinBelt _ hs hI a c w w' z).trans (exists_congr fun i => ?_)
    cases i
    · show z ∈ connectedComponent _ ↔ z ∈ connectedComponent (surfaceEquiv _ (R false))
      rw [← hw]
      rfl
    · show z ∈ connectedComponent _ ↔ z ∈ connectedComponent (surfaceEquiv _ (R true))
      rw [← hr]
      rfl
  refine hasSquareOver_of_cells (.join a c hs) (turned hfv) (.join a c hs) (turned hfv')
    (StandardSquare.joinFirst_tubes hD a c hs) (StandardSquare.tubes_splitFirst hD a c hs)
    (StandardSquare.tubes_pass hD a c hs).1 (StandardSquare.tubes_pass hD a c hs).2
    hR.symm hM.symm ?_ ?_
    (apart_meridianLoop_rightLevelLoop _ _ _ hs).symm (hstand P hP) (hstand Q hQ)
  · exact cR.congr (sameCircle_joinBelt _ hs hI a c).symm (.refl _)
  · exact cM.congr (sameCircle_joinBelt _ hs hI a c).symm (.refl _)

end BordismPresentation.StandardPiece
