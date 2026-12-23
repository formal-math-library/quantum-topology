/-
Exact shifts: totality, and functionality over tame classes.
-/
import Canon.Lemmas.BordismPresentation.Signature.Shift.Exact

/-!
# Shifts over a class

Let the shifts of a comparison `π : φ → ψ` be exact and let every 2-cell between values of `φ` be
the value of a paragraph.  Then the shifts of a paragraph map onto the cells over its class, and
one-to-one if the class is tame.  So two paragraphs with one value whose class is spanned by the
shifts of the ends have the same shifts.

* `BordismPresentation.Signature.IsShiftExact.over_map`, `exists_map_eq`: totality.
* `BordismPresentation.Signature.IsShiftExact.map_injOn`: functionality over tame classes.
* `BordismPresentation.Signature.IsShiftExact.paragraphShifts_eq`: the criterion.
-/

universe w v u₁ w' v' u₁' u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar Set

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}}
  {B : SymMonBicat.{w', v', u₁'}} {φ : P.Model N} {ψ : P.Model B}

/-- Every 2-cell between values of sentences is the value of a paragraph. -/
def IsParagraphFull (φ : P.Model N) : Prop :=
  ∀ {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b),
    Function.Surjective fun p : Paragraph P.gen₂ f g => φ.paragraph p

namespace ModelComparison

variable (π : ModelComparison φ ψ) (hφ : IsParagraphFull φ)
include hφ

theorem map_comp {a b : FreeMonoidalCategory P.gen₀} {f g h : BinarySentence P.gen₁ a b}
    (α : φ.sentence f ⟶ φ.sentence g) (β : φ.sentence g ⟶ φ.sentence h) :
    π.map (α ≫ β) = π.map α ≫ π.map β := by
  obtain ⟨p, rfl⟩ := hφ f g α
  obtain ⟨q, rfl⟩ := hφ g h β
  dsimp only
  rw [π.map_paragraph, π.map_paragraph, ← B.evalParagraph_append]
  exact (congrArg π.map (N.evalParagraph_append φ.obj φ.hom φ.hom₂ q p).symm).trans
    (π.map_paragraph (q.append p))

theorem map_hcomp {a b c : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ b c}
    {f' g' : BinarySentence P.gen₁ a b} (β : φ.sentence f ⟶ φ.sentence g)
    (α : φ.sentence f' ⟶ φ.sentence g') :
    π.map (f := f.comp f') (g := g.comp g') (α ▷ φ.sentence f ≫ φ.sentence g' ◁ β) =
      π.map α ▷ ψ.sentence f ≫ ψ.sentence g' ◁ π.map β := by
  obtain ⟨p, rfl⟩ := hφ f' g' α
  obtain ⟨q, rfl⟩ := hφ f g β
  dsimp only
  rw [π.map_paragraph, π.map_paragraph]
  exact π.map_paragraph (.single (.hcomp q p))

theorem map_tensor {a b a' b' : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {f' g' : BinarySentence P.gen₁ a' b'} (α : φ.sentence f ⟶ φ.sentence g)
    (β : φ.sentence f' ⟶ φ.sentence g') :
    π.map (f := f.tensor f') (g := g.tensor g') (tensorMap₂ N.monoidal.tensor α β) =
      tensorMap₂ B.monoidal.tensor (π.map α) (π.map β) := by
  obtain ⟨p, rfl⟩ := hφ f g α
  obtain ⟨q, rfl⟩ := hφ f' g' β
  dsimp only
  rw [π.map_paragraph, π.map_paragraph]
  exact π.map_paragraph (.single (.tensor p q))

end ModelComparison

namespace IsShiftExact

variable {π : ModelComparison φ ψ} {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))}
  {Over : CellRel ψ} {Tame : CellPred ψ} (hX : IsShiftExact π L Over Tame)
  (hL : IsLoopFamily φ L) (hφ : IsParagraphFull φ)

include hX hφ

mutual

/-- A shift of a paragraph lies over its class. -/
theorem over_map : {a b : FreeMonoidalCategory P.gen₀} → {f g : BinarySentence P.gen₁ a b} →
    (p : Paragraph P.gen₂ f g) → ∀ v ∈ paragraphShifts φ L p, Over (π.map v) (ψ.paragraph p)
  | _, _, _, _, .single x => by
    rw [paragraphShifts]
    exact over_map_atom x
  | _, _, _, _, .cons x p => by
    rw [paragraphShifts]
    rintro _ ⟨v, hv, w, hw, rfl⟩
    exact π.map_comp hφ v w ▸ hX.over_comp (over_map p v hv) (over_map_atom x w hw)

theorem over_map_atom : {a b : FreeMonoidalCategory P.gen₀} →
    {f g : BinarySentence P.gen₁ a b} → (x : Paragraph.Atom P.gen₂ f g) →
    ∀ v ∈ atomShifts φ L x, Over (π.map v) (ψ.paragraph (.single x))
  | _, _, f, g, .word e => by
    rw [atomShifts]
    rintro _ ⟨l, hl, m, hm, rfl⟩
    have h := hX.over_comp (hX.over_comp (hX.over_shift f l hl)
      (hX.over_equivalence.refl (ψ.paragraph (.single (.word e))))) (hX.over_shift g m hm)
    rw [Category.id_comp, Category.comp_id] at h
    dsimp only
    rwa [π.map_comp hφ, π.map_comp hφ, π.map_paragraph, ← Category.assoc]
  | _, _, _, _, .hcomp p p' => by
    rw [atomShifts]
    rintro _ ⟨v, hv, v', hv', rfl⟩
    exact π.map_hcomp hφ v v' ▸ hX.over_hcomp (over_map p' v' hv') (over_map p v hv)
  | _, _, _, _, .tensor p p' => by
    rw [atomShifts]
    rintro _ ⟨v, hv, v', hv', rfl⟩
    exact π.map_tensor hφ v v' ▸ hX.over_tensor (over_map p v hv) (over_map p' v' hv')

end

mutual

/-- Every cell over the class of a paragraph is the image of a shift. -/
theorem exists_map_eq : {a b : FreeMonoidalCategory P.gen₀} →
    {f g : BinarySentence P.gen₁ a b} → (p : Paragraph P.gen₂ f g) →
    ∀ γ, Over (ψ.paragraph p) γ → ∃ v ∈ paragraphShifts φ L p, π.map v = γ
  | _, _, _, _, .single x => by
    rw [paragraphShifts]
    exact exists_map_eq_atom x
  | _, _, _, _, .cons x p => fun γ hγ => by
    obtain ⟨α, β, hα, hβ, rfl⟩ := hX.comp_split (ψ.paragraph p) (ψ.paragraph (.single x)) γ hγ
    obtain ⟨v, hv, rfl⟩ := exists_map_eq p α hα
    obtain ⟨w, hw, rfl⟩ := exists_map_eq_atom x β hβ
    rw [paragraphShifts]
    exact ⟨_, ⟨v, hv, w, hw, rfl⟩, π.map_comp hφ v w⟩

theorem exists_map_eq_atom : {a b : FreeMonoidalCategory P.gen₀} →
    {f g : BinarySentence P.gen₁ a b} → (x : Paragraph.Atom P.gen₂ f g) →
    ∀ γ, Over (ψ.paragraph (.single x)) γ → ∃ v ∈ atomShifts φ L x, π.map v = γ
  | _, _, _, _, .word e => hX.word_fibre e
  | _, _, _, _, .hcomp p p' => fun γ hγ => by
    obtain ⟨α, β, hα, hβ, rfl⟩ := hX.hcomp_split (ψ.paragraph p') (ψ.paragraph p) γ hγ
    obtain ⟨v', hv', rfl⟩ := exists_map_eq p' α hα
    obtain ⟨v, hv, rfl⟩ := exists_map_eq p β hβ
    rw [atomShifts]
    exact ⟨_, ⟨v, hv, v', hv', rfl⟩, π.map_hcomp hφ v v'⟩
  | _, _, _, _, .tensor p p' => fun γ hγ => by
    obtain ⟨α, β, hα, hβ, rfl⟩ := hX.tensor_split (ψ.paragraph p) (ψ.paragraph p') γ hγ
    obtain ⟨v, hv, rfl⟩ := exists_map_eq p α hα
    obtain ⟨v', hv', rfl⟩ := exists_map_eq p' β hβ
    rw [atomShifts]
    exact ⟨_, ⟨v, hv, v', hv', rfl⟩, π.map_tensor hφ v v'⟩

end

include hL

mutual

/-- Over a tame class the shifts of a paragraph are determined by their images. -/
theorem map_injOn : {a b : FreeMonoidalCategory P.gen₀} → {f g : BinarySentence P.gen₁ a b} →
    (p : Paragraph P.gen₂ f g) → Tame (ψ.paragraph p) → InjOn π.map (paragraphShifts φ L p)
  | _, _, _, _, .single x => by
    rw [paragraphShifts]
    exact map_injOn_atom x
  | _, _, _, _, .cons x p => fun hT => by
    obtain ⟨hp, hx⟩ := hX.tame_of_comp (ψ.paragraph p) (ψ.paragraph (.single x)) hT
    rw [paragraphShifts]
    rintro _ ⟨v, hv, w, hw, rfl⟩ _ ⟨v', hv', w', hw', rfl⟩ h
    dsimp only at h ⊢
    rw [π.map_comp hφ, π.map_comp hφ] at h
    have ov := over_map hX hφ p v hv
    have ow := over_map_atom hX hφ x w hw
    obtain ⟨K, hK, hv₁, hw₁⟩ := hX.comp_unique _ _ _ _
      (hX.tame_over (hX.over_equivalence.symm (hX.over_comp ov ow)) hT)
      (hX.over_equivalence.trans ov (hX.over_equivalence.symm (over_map hX hφ p v' hv')))
      (hX.over_equivalence.trans ow (hX.over_equivalence.symm (over_map_atom hX hφ x w' hw'))) h
    rw [← π.map_comp hφ] at hv₁ hw₁
    rw [map_injOn p hp hv' (comp_mem_paragraphShifts_right hL p v hv K hK) hv₁,
      map_injOn_atom x hx hw (comp_mem_atomShifts_left hL x K hK w' hw') hw₁, Category.assoc]

theorem map_injOn_atom : {a b : FreeMonoidalCategory P.gen₀} →
    {f g : BinarySentence P.gen₁ a b} → (x : Paragraph.Atom P.gen₂ f g) →
    Tame (ψ.paragraph (.single x)) → InjOn π.map (atomShifts φ L x)
  | _, _, _, _, .word e => fun _ v hv v' hv' h => hX.word_unique e v hv v' hv' h
  | _, _, _, _, .hcomp p p' => fun hT => by
    obtain ⟨hp', hp⟩ := hX.tame_of_hcomp (ψ.paragraph p') (ψ.paragraph p) hT
    rw [atomShifts]
    rintro _ ⟨v, hv, x, hx, rfl⟩ _ ⟨v', hv', x', hx', rfl⟩ h
    dsimp only at h ⊢
    rw [π.map_hcomp hφ, π.map_hcomp hφ] at h
    have ox := over_map hX hφ p' x hx
    have ov := over_map hX hφ p v hv
    obtain ⟨z, hz, hx₁, hv₁⟩ := hX.hcomp_unique _ _ _ _
      (hX.tame_over (hX.over_equivalence.symm (hX.over_hcomp ox ov)) hT)
      (hX.over_equivalence.trans ox (hX.over_equivalence.symm (over_map hX hφ p' x' hx')))
      (hX.over_equivalence.trans ov (hX.over_equivalence.symm (over_map hX hφ p v' hv'))) h
    rw [← π.map_comp hφ] at hx₁ hv₁
    rw [map_injOn p' hp' hx' (comp_mem_paragraphShifts_right hL p' x hx _
        (outLoop_mem hL _ z hz)) hx₁,
      map_injOn p hp hv (comp_mem_paragraphShifts_left hL p _ (inLoop_mem hL _ z hz) v' hv') hv₁]
    simp [outLoop_whiskerRight]
    exact (Category.assoc _ _ _).symm
  | _, _, _, _, .tensor p p' => fun hT => by
    obtain ⟨hp, hp'⟩ := hX.tame_of_tensor (ψ.paragraph p) (ψ.paragraph p') hT
    rw [atomShifts]
    rintro _ ⟨v, hv, x, hx, rfl⟩ _ ⟨v', hv', x', hx', rfl⟩ h
    dsimp only at h ⊢
    rw [π.map_tensor hφ, π.map_tensor hφ] at h
    have ov := over_map hX hφ p v hv
    have ox := over_map hX hφ p' x hx
    obtain ⟨hv₁, hx₁⟩ := hX.tensor_unique _ _ _ _
      (hX.tame_over (hX.over_equivalence.symm (hX.over_tensor ov ox)) hT)
      (hX.over_equivalence.trans ov (hX.over_equivalence.symm (over_map hX hφ p v' hv')))
      (hX.over_equivalence.trans ox (hX.over_equivalence.symm (over_map hX hφ p' x' hx'))) h
    rw [map_injOn p hp hv hv' hv₁, map_injOn p' hp' hx hx' hx₁]

end

omit hL hφ hX

variable (π L Over) in
/-- Every cell over the class is a shift of the ends of the value. -/
def IsSpanned {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (α : φ.sentence f ⟶ φ.sentence g) : Prop :=
  ∀ γ, Over (π.map α) γ →
    ∃ l ∈ sentenceShifts φ L f, ∃ m ∈ sentenceShifts φ L g, π.map (l ≫ α ≫ m) = γ

include hX hL hφ

/-- An invertible value spans its class. -/
theorem isSpanned_of_isIso {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ f g) [IsIso (ψ.paragraph p)] :
    IsSpanned π L Over (φ.paragraph p) := by
  intro γ hγ
  rw [π.map_paragraph] at hγ
  have h := hX.over_comp hγ (hX.over_equivalence.refl (inv (ψ.paragraph p)))
  rw [IsIso.hom_inv_id] at h
  obtain ⟨v, hv, hv₁⟩ := hX.exists_map_eq hφ (Paragraph.idCell f) _ h
  rw [paragraphShifts, atomShifts] at hv
  obtain ⟨l, hl, m, hm, rfl⟩ := hv
  refine ⟨_, comp_mem_sentenceShifts hL f l hl m hm, _, id_mem_sentenceShifts hL g, ?_⟩
  have h₁ : π.map (l ≫ m) = γ ≫ inv (ψ.paragraph p) := by
    rw [← hv₁]
    exact congrArg π.map (congrArg (l ≫ ·) (Category.id_comp m).symm)
  rw [Category.comp_id, π.map_comp hφ, h₁, π.map_paragraph, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-- A composite is spanned if the first factor is spanned and carries every shift of the seam. -/
theorem isSpanned_comp {a b : FreeMonoidalCategory P.gen₀} {f g h : BinarySentence P.gen₁ a b}
    {p : Paragraph P.gen₂ f g} {q : Paragraph P.gen₂ g h}
    (hp : IsSpanned π L Over (φ.paragraph p)) (hq : IsSpanned π L Over (φ.paragraph q))
    (hseam : ∀ K ∈ sentenceShifts φ L g, ∃ l ∈ sentenceShifts φ L f,
      π.map (φ.paragraph p ≫ K) = π.map (l ≫ φ.paragraph p)) :
    IsSpanned π L Over (φ.paragraph p ≫ φ.paragraph q) := by
  intro γ hγ
  rw [π.map_comp hφ] at hγ
  obtain ⟨α, β, hα, hβ, rfl⟩ := hX.comp_split _ _ γ hγ
  obtain ⟨l, hl, m, hm, rfl⟩ := hp α hα
  obtain ⟨l', hl', m', hm', rfl⟩ := hq β hβ
  obtain ⟨l'', hl'', e⟩ := hseam _ (comp_mem_sentenceShifts hL g m hm l' hl')
  refine ⟨_, comp_mem_sentenceShifts hL f l hl l'' hl'', m', hm', ?_⟩
  simp only [π.map_comp hφ, Category.assoc] at e ⊢
  rw [reassoc_of% e]

/-- Two paragraphs with one value over a spanned tame class have the same shifts. -/
theorem paragraphShifts_eq {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} {p q : Paragraph P.gen₂ f g}
    (h : φ.paragraph p = φ.paragraph q) (hT : Tame (ψ.paragraph p))
    (hs : IsSpanned π L Over (φ.paragraph p)) :
    paragraphShifts φ L p = paragraphShifts φ L q := by
  suffices key : ∀ p q : Paragraph P.gen₂ f g, φ.paragraph p = φ.paragraph q →
      Tame (ψ.paragraph p) → IsSpanned π L Over (φ.paragraph p) →
        paragraphShifts φ L p ⊆ paragraphShifts φ L q by
    refine (key p q h hT hs).antisymm (key q p h.symm ?_ (h ▸ hs))
    rwa [← π.map_paragraph, ← h, π.map_paragraph]
  intro p q h hT hs v hv
  have ho := hX.over_equivalence.symm (hX.over_map hφ p v hv)
  rw [← π.map_paragraph] at ho
  obtain ⟨l, hl, m, hm, e⟩ := hs _ ho
  have hmem : ∀ r : Paragraph P.gen₂ f g, l ≫ φ.paragraph r ≫ m ∈ paragraphShifts φ L r :=
    fun r => comp_mem_paragraphShifts_left hL r l hl _
      (comp_mem_paragraphShifts_right hL r _ (paragraph_mem_paragraphShifts hL r) m hm)
  rw [hX.map_injOn hL hφ p hT hv (hmem p) e.symm, h]
  exact hmem q

end IsShiftExact

end BordismPresentation.Signature
