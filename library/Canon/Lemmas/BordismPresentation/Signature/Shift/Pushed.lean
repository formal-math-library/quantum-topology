/-
Shifts of composite paragraphs, pushed to their targets.
-/
import Canon.Lemmas.BordismPresentation.Signature.Shift.Common

/-!
# Pushing shifts to targets

Shifts slide through the structure cells, so the shifts of a paragraph are made of cells with
shifts inside its variable parts alone, followed by the shifts of its target.

* `BordismPresentation.Signature.isCongruence_sameShifts`: having the same shifts is a congruence.
* `BordismPresentation.Signature.IsPushed`: the shifts of a paragraph are those of a set of cells
  followed by shifts of its target, with rules for each way of composing paragraphs.
* `BordismPresentation.Signature.IsRigid`: the set is that of the value of the paragraph.
* `BordismPresentation.Signature.sound_of_rigid`: rigid paragraphs with one value have the same
  shifts.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar Set SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)
  (L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x)))

theorem isCongruence_sameShifts : IsCongruence (sameShifts φ L) :=
  ⟨fun _ _ _ _ => ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩,
    fun _ _ _ _ _ p p' q q' hp hq => by
      simp only [sameShifts, paragraphShifts_append] at hp hq ⊢
      rw [hp, hq],
    fun _ _ _ _ _ _ _ _ _ _ _ hp hq => by
      simp only [sameShifts, paragraphShifts, atomShifts] at hp hq ⊢
      rw [hp, hq],
    fun _ _ _ _ _ _ _ _ _ _ _ _ hp hq => by
      simp only [sameShifts, paragraphShifts, atomShifts] at hp hq ⊢
      rw [hp, hq]⟩

/-- The shifts of the paragraph are the given cells followed by shifts of its target. -/
structure IsPushed {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ f g) (S : Set (φ.sentence f ⟶ φ.sentence g)) : Prop where
  shifts_eq : paragraphShifts φ L p = image2 (fun v m => v ≫ m) S (sentenceShifts φ L g)

/-- The shifts of the paragraph are its value followed by shifts of its target. -/
structure IsRigid {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ f g) : Prop where
  isPushed : IsPushed φ L p {φ.paragraph p}

variable {φ L}

/-- Composites of a set of cells between two given cells. -/
theorem image2_between {B : Type*} [Category B] {w x y z : B} (e : w ⟶ x) (e' : y ⟶ z)
    (S : Set (x ⟶ y)) :
    image2 (fun v v' => v ≫ v') {e} (image2 (fun v v' => v ≫ v') S {e'}) =
      (fun v => e ≫ v ≫ e') '' S := by
  simp [image_image]

/-- Paragraphs pushed to the same cells have the same shifts. -/
theorem sameShifts_of_isPushed {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} {p q : Paragraph P.gen₂ f g}
    {S T : Set (φ.sentence f ⟶ φ.sentence g)} (hp : IsPushed φ L p S) (hq : IsPushed φ L q T)
    (h : S = T) : sameShifts φ L p q :=
  hp.shifts_eq.trans (h ▸ hq.shifts_eq.symm)

/-- Rigid paragraphs of one class under the kernel have the same shifts. -/
theorem sound_of_rigid {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {p q : Paragraph P.gen₂ f g} (h : (Quot.mk _ p : Hom₂ φ.ker f g) = Quot.mk _ q)
    (hp : IsRigid φ L p) (hq : IsRigid φ L q) :
    (Quot.mk _ p : Hom₂ (sameShifts φ L) f g) = Quot.mk _ q :=
  Quot.sound (sameShifts_of_isPushed hp.isPushed hq.isPushed
    (congrArg singleton (Hom₂.exact φ.isCongruence_ker h : φ.ker p q)))

variable {a b c a' b' : FreeMonoidalCategory P.gen₀} (hL : IsLoopFamily φ L)
include hL

/-- Every paragraph is pushed to its own shifts. -/
theorem isPushed_self {f g : BinarySentence P.gen₁ a b} (p : Paragraph P.gen₂ f g) :
    IsPushed φ L p (paragraphShifts φ L p) :=
  .mk <| Subset.antisymm (fun v hv => ⟨v, hv, _, id_mem_sentenceShifts hL g, Category.comp_id v⟩)
    (image2_subset_iff.2 (comp_mem_paragraphShifts_right hL p))

/-- A word whose value slides shifts is pushed to its value. -/
theorem isRigid_word {f g : BinarySentence P.gen₁ a b} (e : BinaryWord₂ P.gen₂ f g)
    (i : φ.sentence f ≅ φ.sentence g) (hi : φ.paragraph (.single (.word e)) = i.hom)
    (h : SlidesTo φ L f g i) : IsRigid φ L (.single (.word e)) := by
  refine ⟨⟨Subset.antisymm ?_ ?_⟩⟩
  · rw [paragraphShifts, atomShifts, hi]
    rintro _ ⟨l, hl, m, hm, rfl⟩
    exact ⟨_, rfl, _, comp_mem_sentenceShifts hL g _ (h l hl) m hm, by simp⟩
  · rintro _ ⟨_, rfl, m, hm, rfl⟩
    exact comp_mem_paragraphShifts_right hL _ _ (paragraph_mem_paragraphShifts hL _) m hm

/-- The structure symbols are rigid. -/
theorem isRigid_sym {f g : BinarySentence P.gen₁ a b} (x : BinaryWord₂.Symbol P.gen₁ f g) :
    IsRigid φ L (.single (.word (.sym x))) :=
  isRigid_word hL _ (N.evalSymbol₂ φ.obj φ.hom x) rfl (slidesTo_symbol hL x).1

/-- The formal inverses of the structure symbols are rigid. -/
theorem isRigid_symInv {f g : BinarySentence P.gen₁ a b} (x : BinaryWord₂.Symbol P.gen₁ f g) :
    IsRigid φ L (.single (.word (.symInv x))) :=
  isRigid_word hL _ (N.evalSymbol₂ φ.obj φ.hom x).symm rfl (slidesTo_symbol hL x).2

theorem IsPushed.append {f g h : BinarySentence P.gen₁ a b} {p : Paragraph P.gen₂ g h}
    {q : Paragraph P.gen₂ f g} {S : Set (φ.sentence g ⟶ φ.sentence h)}
    {T : Set (φ.sentence f ⟶ φ.sentence g)} (hp : IsPushed φ L p S) (hq : IsPushed φ L q T) :
    IsPushed φ L (p.append q) (image2 (fun v w => v ≫ w) T S) := by
  constructor
  rw [paragraphShifts_append, hq.shifts_eq]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, ht, m, hm, rfl⟩, w, hw, rfl⟩
    have hmw := comp_mem_paragraphShifts_left hL p m hm w hw
    rw [hp.shifts_eq] at hmw
    obtain ⟨s, hs, m', hm', e⟩ := hmw
    exact ⟨_, ⟨t, ht, s, hs, rfl⟩, m', hm', by simp [Category.assoc, e]⟩
  · rintro _ ⟨_, ⟨t, ht, s, hs, rfl⟩, m, hm, rfl⟩
    refine ⟨_, ⟨t, ht, _, id_mem_sentenceShifts hL g, rfl⟩, s ≫ m, ?_, by simp⟩
    rw [hp.shifts_eq]
    exact mem_image2_of_mem hs hm

omit hL in
theorem IsPushed.hcomp {f g : BinarySentence P.gen₁ b c} {f' g' : BinarySentence P.gen₁ a b}
    {p : Paragraph P.gen₂ f g} {q : Paragraph P.gen₂ f' g'}
    {S : Set (φ.sentence f ⟶ φ.sentence g)} {T : Set (φ.sentence f' ⟶ φ.sentence g')}
    (hp : IsPushed φ L p S) (hq : IsPushed φ L q T) :
    IsPushed φ L (.single (.hcomp p q))
      (image2 (fun v v' => v' ▷ φ.sentence f ≫ φ.sentence g' ◁ v) S T) := by
  constructor
  rw [paragraphShifts, atomShifts, hp.shifts_eq, hq.shifts_eq, sentenceShifts]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨s, hs, m, hm, rfl⟩, _, ⟨t, ht, m', hm', rfl⟩, rfl⟩
    exact ⟨_, mem_image2_of_mem hs ht, _, mem_image2_of_mem hm hm', (hcomp_comp t m' s m).symm⟩
  · rintro _ ⟨_, ⟨s, hs, t, ht, rfl⟩, _, ⟨m, hm, m', hm', rfl⟩, rfl⟩
    exact ⟨_, mem_image2_of_mem hs hm, _, mem_image2_of_mem ht hm', hcomp_comp t m' s m⟩

omit hL in
theorem IsPushed.tensor {f g : BinarySentence P.gen₁ a b} {f' g' : BinarySentence P.gen₁ a' b'}
    {p : Paragraph P.gen₂ f g} {q : Paragraph P.gen₂ f' g'}
    {S : Set (φ.sentence f ⟶ φ.sentence g)} {T : Set (φ.sentence f' ⟶ φ.sentence g')}
    (hp : IsPushed φ L p S) (hq : IsPushed φ L q T) :
    IsPushed φ L (.single (.tensor p q))
      (image2 (fun v v' => tensorMap₂ N.monoidal.tensor v v') S T) := by
  constructor
  rw [paragraphShifts, atomShifts, hp.shifts_eq, hq.shifts_eq, sentenceShifts]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨s, hs, m, hm, rfl⟩, _, ⟨t, ht, m', hm', rfl⟩, rfl⟩
    exact ⟨_, mem_image2_of_mem hs ht, _, mem_image2_of_mem hm hm',
      (tensorMap₂_comp _ _ _ _ _).symm⟩
  · rintro _ ⟨_, ⟨s, hs, t, ht, rfl⟩, _, ⟨m, hm, m', hm', rfl⟩, rfl⟩
    exact ⟨_, mem_image2_of_mem hs hm, _, mem_image2_of_mem ht hm',
      tensorMap₂_comp _ _ _ _ _⟩

/-- A paragraph whiskered on the left by the identity of a sentence. -/
theorem IsPushed.whiskerLeft {f g : BinarySentence P.gen₁ b c} (h : BinarySentence P.gen₁ a b)
    {p : Paragraph P.gen₂ f g} {S : Set (φ.sentence f ⟶ φ.sentence g)} (hp : IsPushed φ L p S) :
    IsPushed φ L (.single (.hcomp p (.single (.word (.sym (.id h))))))
      ((fun v => φ.sentence h ◁ v) '' S) := by
  refine (congrArg (IsPushed φ L _) ?_).mp (IsPushed.hcomp hp (isRigid_sym hL (.id h)).isPushed)
  refine image2_singleton_right.trans (image_congr' fun v => ?_)
  change 𝟙 (φ.sentence h) ▷ φ.sentence f ≫ φ.sentence h ◁ v = _
  simp

/-- A paragraph whiskered on the right by the identity of a sentence. -/
theorem IsPushed.whiskerRight {f g : BinarySentence P.gen₁ a b} (h : BinarySentence P.gen₁ b c)
    {p : Paragraph P.gen₂ f g} {S : Set (φ.sentence f ⟶ φ.sentence g)} (hp : IsPushed φ L p S) :
    IsPushed φ L (.single (.hcomp (.single (.word (.sym (.id h)))) p))
      ((fun v => v ▷ φ.sentence h) '' S) := by
  refine (congrArg (IsPushed φ L _) ?_).mp (IsPushed.hcomp (isRigid_sym hL (.id h)).isPushed hp)
  refine image2_singleton_left.trans (image_congr' fun v => ?_)
  change v ▷ φ.sentence h ≫ φ.sentence g ◁ 𝟙 (φ.sentence h) = _
  simp

theorem IsRigid.append {f g h : BinarySentence P.gen₁ a b} {p : Paragraph P.gen₂ g h}
    {q : Paragraph P.gen₂ f g} (hp : IsRigid φ L p) (hq : IsRigid φ L q) :
    IsRigid φ L (p.append q) := by
  refine ⟨(congrArg (IsPushed φ L _) ?_).mp (IsPushed.append hL hp.isPushed hq.isPushed)⟩
  simp [SymMonBicat.evalParagraph_append]

omit hL in
theorem IsRigid.hcomp {f g : BinarySentence P.gen₁ b c} {f' g' : BinarySentence P.gen₁ a b}
    {p : Paragraph P.gen₂ f g} {q : Paragraph P.gen₂ f' g'} (hp : IsRigid φ L p)
    (hq : IsRigid φ L q) : IsRigid φ L (.single (.hcomp p q)) := by
  refine ⟨(congrArg (IsPushed φ L _) ?_).mp (IsPushed.hcomp hp.isPushed hq.isPushed)⟩
  exact image2_singleton

omit hL in
theorem IsRigid.tensor {f g : BinarySentence P.gen₁ a b} {f' g' : BinarySentence P.gen₁ a' b'}
    {p : Paragraph P.gen₂ f g} {q : Paragraph P.gen₂ f' g'} (hp : IsRigid φ L p)
    (hq : IsRigid φ L q) : IsRigid φ L (.single (.tensor p q)) := by
  refine ⟨(congrArg (IsPushed φ L _) ?_).mp (IsPushed.tensor hp.isPushed hq.isPushed)⟩
  exact image2_singleton

end BordismPresentation.Signature
