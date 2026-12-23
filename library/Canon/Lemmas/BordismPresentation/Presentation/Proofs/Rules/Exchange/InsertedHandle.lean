/-
A handle inserted at a place of the first component, with its two values.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.RemovalPosition
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HandleShift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HandleValues
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.InsertTracks

/-!
# A handle inserted at a place

A handle inserted after the first `i` of the first component is the first handle moved by the
shifts to the next places, each the value of a word of twists, so its cells are the insertion and
the removal at that place and its belt is the longitude there.  Its class is that of the paragraph
which inserts it, so it carries the loops as that paragraph does.

## Main definitions

* `BordismPresentation.StandardSquare.removeHandle`: a handle removed at a place of a component.

## Main results

* `BordismPresentation.StandardSquare.insertHandle_succ`, `removeHandle_succ`: neighbouring places.
* `BordismPresentation.StandardPiece.exists_isHandleValue_insert`: the handle inserted at a place.
-/

open CategoryTheory Bicategory

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardSquare

open MappingClass MappingClass.Position
open StandardHandle (genus lower)

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A handle removed after the first `i` tori of a component. -/
abbrev removeHandle (g i : ℕ) : surface D (g + 1) ⟶ surface D g :=
  D.unit ◁ removeAt D g i ▷ D.counit

variable {D} (h : D.IsModular)

/-- The word of twists by which neighbouring places differ. -/
abbrev placeShift (g i : ℕ) : Aut (surface D (g + 2)) :=
  surfaceHom D (g + 2) ((joinAt D (g + 2) (i + 1) (joinTube D h.1))⁻¹ *
    (torusAt D (g + 2) (i + 2) (loopTwist h))⁻¹ * torusAt D (g + 2) (i + 1) (loopTwist h) *
      joinAt D (g + 2) (i + 1) (joinTube D h.1))

/-- A handle inserted one place further. -/
theorem insertHandle_succ {g i : ℕ} (hi : i ≤ g) :
    insertHandle D (g + 1) (i + 1) = insertHandle D (g + 1) i ≫ (placeShift h g i).hom :=
  StandardHandle.genusAt_succ h hi

/-- A handle removed one place further. -/
theorem removeHandle_succ {g i : ℕ} (hi : i ≤ g) :
    removeHandle D (g + 1) (i + 1) = (placeShift h g i).inv ≫ removeHandle D (g + 1) i := by
  rw [removeHandle, removeHandle, removeAt_succ_eq h hi, comp_whiskerRight, whiskerLeft_comp]
  rfl

end BordismPresentation.StandardSquare

namespace BordismPresentation.StandardPiece

open scoped Manifold ContDiff
open BordismB Generation MappingClass Surgery Model
open Lyubashenko.MappingClass
open StandardAction (IsComponentAction componentMod)
open StandardHandle (closed)
open StandardSquare (insertHandle removeHandle placeShift)

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {J : BuildInput} (hI : J.IsCircleInput)
  {b : Aut (torus (dataOfModel φ))}
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
  {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)
  (V : ∀ g, ℕ → Set (componentValue (builtModel hI.isAnomalyFree_data) g).carrier)
  {ρ : ∀ g, componentMod (builtModel hI.isAnomalyFree_data) g →*
    Aut (φ.sentence (closedComponentSentence g))}
  (H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ)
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

include hI hι H hT hcurves htwist hval hb in
/-- **The handle inserted at a place**: its cells are the insertion and the removal there, its
class is that of the paragraph and its belt the longitude there. -/
theorem exists_isHandleValue_insert (g : ℕ) (i : Fin (g + 1)) (hs : List ℕ) :
    ∃ (x : standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs) ⟶
        standardSurface (builtModel hI.isAnomalyFree_data) ((g + 1) :: hs))
      (γ : C(Circle, (standardSurface (builtModel hI.isAnomalyFree_data) ((g + 1) :: hs)).carrier)),
      IsHandleValue hI hι H (hs := g :: hs) (hs' := (g + 1) :: hs) x γ
        (insertHandle (dataOfModel φ) g i ▷ closed (dataOfModel φ) hs)
        (removeHandle (dataOfModel φ) g i ▷ closed (dataOfModel φ) hs) ∧
      toClass x = (builtModel hI.isAnomalyFree_data).paragraph (insertPara g i hs) ∧
      SameCircle γ
        (inHead hI.isAnomalyFree_data hs (handleLoop hI.isAnomalyFree_data hι (g + 1) i)) := by
  have toPara : ∀ {g : ℕ} {i : ℕ}, i ≤ g → ∀ {x γ},
      IsHandleValue hI hι H (hs := g :: hs) (hs' := (g + 1) :: hs) x γ
        (insertHandle (dataOfModel φ) g i ▷ closed (dataOfModel φ) hs)
        (removeHandle (dataOfModel φ) g i ▷ closed (dataOfModel φ) hs) →
      toClass x = (builtModel hI.isAnomalyFree_data).paragraph (insertPara g i hs) := by
    intro g i hi x γ h
    obtain ⟨p, hp, e⟩ := h.isModelValue
    refine hp.trans (H.le p _ ?_)
    exact e.trans (eq_ofClosed_of_heq ((paragraph_heq_dataValue φ _).trans
      (dataValue_insertPara_heq _ hi hs))).symm
  obtain ⟨i, hi⟩ := i
  induction i generalizing g with
  | zero =>
    have h := IsHandleValue.genus (hI := hI) (hι := hι) (H := H) g hs
    exact ⟨_, _, h, toPara (Nat.zero_le g) h, sameCircle_genusBelt _ hι hs hI g⟩
  | succ i ih =>
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    obtain ⟨x, γ, h, -, hγ⟩ := ih (g + 1) (by omega)
    obtain ⟨f, hf, hm, hcarry, -⟩ := exists_shiftLongitude hI V H hT hcurves htwist hval
      (g := g + 2) (i := i) (by omega) hs
    have hD : (dataOfModel φ).IsModular := (isAnomalyFree_dataOfModel φ).1
    obtain rfl : b = Position.loopTwist hD := Iso.ext (hb.trans (Position.loopTwist_hom hD).symm)
    replace hm : mapValue H f hf = ofClosed φ (hs := (g + 2) :: hs) (hs' := (g + 2) :: hs)
        ((placeShift hD g i).hom ▷ closed (dataOfModel φ) hs) := hm
    have hm' := mapValue_symm_eq H (hs := (g + 2) :: hs) (hs' := (g + 2) :: hs) hm
      (z' := (placeShift hD g i).inv ▷ closed (dataOfModel φ) hs)
      ((comp_whiskerRight _ _ _).symm.trans
        ((congrArg (· ▷ _) (Iso.hom_inv_id _)).trans (id_whiskerRight _ _)))
    have e := (mapValue_surfaceDiffeo_refl H ((g + 1) :: hs)).trans (ofClosed_id φ _).symm
    have cast : ∀ {x γ z z' z₁ z₁'}, IsHandleValue hI hι H (hs := (g + 1) :: hs)
        (hs' := (g + 2) :: hs) x γ z z' → z = z₁ → z' = z₁' →
        IsHandleValue hI hι H (hs := (g + 1) :: hs) (hs' := (g + 2) :: hs) x γ z₁ z₁' := by
      rintro _ _ _ _ _ _ h rfl rfl
      exact h
    have h' := cast (z₁ := insertHandle (dataOfModel φ) (g + 1) (i + 1) ▷ closed (dataOfModel φ) hs)
      (z₁' := removeHandle (dataOfModel φ) (g + 1) (i + 1) ▷ closed (dataOfModel φ) hs)
      (IsHandleValue.move h e (mapValue_symm_eq H e (Category.id_comp _)) hm hm')
      ((Category.id_comp _).trans ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ _)
        (StandardSquare.insertHandle_succ hD (by omega : i ≤ g)).symm)))
      (((congrArg (CategoryStruct.comp ((placeShift hD g i).inv ▷ closed (dataOfModel φ) hs))
        (Category.comp_id _)).trans ((comp_whiskerRight _ _ _).symm.trans
        (congrArg (· ▷ _) (StandardSquare.removeHandle_succ hD (by omega : i ≤ g)).symm))))
    refine ⟨_, _, h', toPara (by omega) h', (hγ.map _).trans ?_⟩
    exact hcarry _ _ (isEmbedding_handleLoop _ hι _ _) (isEmbedding_handleLoop _ hι _ _)
      (range_handleLoop _ hι _ _) (range_handleLoop _ hι _ _)

end BordismPresentation.StandardPiece
