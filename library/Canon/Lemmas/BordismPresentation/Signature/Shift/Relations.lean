/-
Relations whose sides have the same shifts.
-/
import Canon.Lemmas.Bicategory.WhiskerCancel
import Canon.Lemmas.BordismPresentation.Signature.Shift.Functional

/-!
# Relations whose sides have the same shifts

Two paragraphs with one value have the same shifts if one of them has an invertible image, as has
every paragraph made of symbols and of generators with invertible images.  A paragraph whose
value is a shift of the identity has the shifts of the identity.

* `BordismPresentation.Signature.usesOnly`, `isIso_paragraph`: invertible paragraphs.
* `BordismPresentation.Signature.IsShiftExact.paragraphShifts_eq_of_isIso`: the first criterion.
* `BordismPresentation.Signature.IsShiftExact.paragraphShifts_eq_idCell`: the second.
-/

universe w v u₁ w' v' u₁' u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

open Planar Set

variable {P : SymmetricMonoidalPresentation.{u}}

/-- Every generator in the paragraph has the value `true`. -/
def usesOnly (S : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b},
      P.gen₂ f g → Bool)
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ f g) : Bool :=
  Paragraph.rec (motive_1 := fun _ _ _ => Bool) (motive_2 := fun _ _ _ => Bool)
    (fun e => BinaryWord₂.rec (fun e => S e) (fun _ => true) (fun _ => true) e)
    (fun _ _ h h' => h && h') (fun _ _ h h' => h && h') (fun _ h => h)
    (fun _ _ h h' => h && h') p

variable {B : SymMonBicat.{w', v', u₁'}} (ψ : P.Model B)

/-- A paragraph made of symbols and of generators with invertible values has an invertible
value. -/
theorem isIso_paragraph {S : ∀ {a b : FreeMonoidalCategory P.gen₀}
      {f g : BinarySentence P.gen₁ a b}, P.gen₂ f g → Bool}
    (hS : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (e : P.gen₂ f g), S e = true → IsIso (ψ.hom₂ e))
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ f g) (hp : usesOnly S p = true) : IsIso (ψ.paragraph p) :=
  Paragraph.rec
    (motive_1 := fun _ _ x => usesOnly S (.single x) = true → IsIso (ψ.paragraph (.single x)))
    (motive_2 := fun _ _ p => usesOnly S p = true → IsIso (ψ.paragraph p))
    (fun e he => by
      cases e with
      | gen e => exact hS e he
      | sym x => exact inferInstanceAs (IsIso (B.evalSymbol₂ ψ.obj ψ.hom x).hom)
      | symInv x => exact inferInstanceAs (IsIso (B.evalSymbol₂ ψ.obj ψ.hom x).inv))
    (fun p p' ihp ihp' h => by
      obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true_iff).1 h
      have := ihp h₁
      have := ihp' h₂
      exact IsIso.comp_isIso' (whiskerRight_isIso _ _) (whiskerLeft_isIso _ _))
    (fun p p' ihp ihp' h => by
      obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true_iff).1 h
      have := ihp h₁
      have := ihp' h₂
      exact isIso_tensorMap₂ _ _ _)
    (fun x ih h => ih h)
    (fun x p ihx ihp h => by
      obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true_iff).1 h
      have := ihx h₁
      have := ihp h₂
      exact IsIso.comp_isIso' this (ihx h₁)) p hp

variable {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N} {ψ}

namespace IsShiftExact

variable {π : ModelComparison φ ψ} {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))}
  {Over : CellRel ψ} {Tame : CellPred ψ} (hX : IsShiftExact π L Over Tame)

include hX

/-- The value of a word spans its class. -/
theorem isSpanned_word {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (e : BinaryWord₂ P.gen₂ f g) :
    IsSpanned π L Over (φ.paragraph (.single (.word e))) := by
  intro γ hγ
  rw [π.map_paragraph] at hγ
  obtain ⟨_, ⟨l, hl, m, hm, rfl⟩, h⟩ := hX.word_fibre e γ hγ
  exact ⟨l, hl, m, hm, h⟩

variable (hL : IsLoopFamily φ L) (hφ : IsParagraphFull φ)
include hL hφ

/-- Two paragraphs with one value, the second invertible in `B`, have the same shifts. -/
theorem paragraphShifts_eq_of_isIso {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} {p q : Paragraph P.gen₂ f g}
    (h : φ.paragraph p = φ.paragraph q) (hq : IsIso (ψ.paragraph q)) :
    paragraphShifts φ L p = paragraphShifts φ L q :=
  (hX.paragraphShifts_eq hL hφ h.symm (hX.tame_iso _ hq) (hX.isSpanned_of_isIso hL hφ q)).symm

/-- A paragraph whose value is an invertible shift of the identity has the shifts of the
identity. -/
theorem paragraphShifts_eq_idCell {a b : FreeMonoidalCategory P.gen₀}
    {f : BinarySentence P.gen₁ a b} {p : Paragraph P.gen₂ f f} {m m' : φ.sentence f ⟶ φ.sentence f}
    (h : φ.paragraph p = m) (hm : m ∈ sentenceShifts φ L f) (hm' : m' ∈ sentenceShifts φ L f)
    (hmm' : m' ≫ m = 𝟙 _) :
    paragraphShifts φ L p = paragraphShifts φ L (.idCell f) := by
  have hid : ψ.paragraph (.idCell f) = 𝟙 _ := rfl
  have hidS : ∀ v, v ∈ paragraphShifts φ L (.idCell f) ↔ v ∈ sentenceShifts φ L f := by
    intro v
    rw [Paragraph.idCell, paragraphShifts, atomShifts]
    constructor
    · rintro ⟨l, hl, l', hl', rfl⟩
      dsimp only
      erw [Category.id_comp]
      exact comp_mem_sentenceShifts hL f l hl l' hl'
    · exact fun hv => ⟨v, hv, _, id_mem_sentenceShifts hL f,
        (congrArg (v ≫ ·) (Category.id_comp _)).trans (Category.comp_id v)⟩
  have hsub : ∀ v ∈ sentenceShifts φ L f, v ≫ φ.paragraph p ∈ paragraphShifts φ L p := fun v hv =>
    comp_mem_paragraphShifts_left hL p v hv _ (paragraph_mem_paragraphShifts hL p)
  have hT : Tame (ψ.paragraph p) := by
    refine hX.tame_over (hX.over_equivalence.symm ?_) (hX.tame_iso (𝟙 _) inferInstance)
    rw [← π.map_paragraph, h]
    exact hX.over_shift f m hm
  ext v
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have ho := hX.over_equivalence.symm (hX.over_map hφ p v hv)
    rw [← π.map_paragraph, h] at ho
    obtain ⟨w, hw, e⟩ := hX.exists_map_eq hφ (.idCell f) (π.map v)
      (hid ▸ hX.over_equivalence.trans (hX.over_equivalence.symm (hX.over_shift f m hm)) ho)
    rw [hidS] at hw ⊢
    have hw' : w ∈ paragraphShifts φ L p := by
      have := hsub _ (comp_mem_sentenceShifts hL f w hw m' hm')
      rwa [h, Category.assoc, hmm', Category.comp_id] at this
    exact hX.map_injOn hL hφ p hT hv hw' e.symm ▸ hw
  · rw [hidS] at hv
    have := hsub _ (comp_mem_sentenceShifts hL f v hv m' hm')
    rwa [h, Category.assoc, hmm', Category.comp_id] at this

end IsShiftExact

end BordismPresentation.Signature
