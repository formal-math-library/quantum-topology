/-
Sentences of the free fully dual pair up to cusps.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.PairContexts
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.PastingConjugate

/-!
# Sentences of the free fully dual pair up to cusps

Among the pastings of coherence cells and cusps the two adjoints of the evaluation are insertions
without relations. Still every sentence is a composite of elbows, exchanges and endomorphisms of
single letters, so a sentence out of the unit inserts one or two pairs, and a sentence from two
pairs to the unit removes them separately or crossed.

## Main definitions

* `CobordismLow.FreeFramed.cusps`: the class of the cusps.
* `CobordismLow.FreeFramed.crossedWith`: two pairs removed crossed, with two endomorphisms.

## Main results

* `CobordismLow.FreeFramed.exists_iso_coev_comp`, `exists_iso_doubleCoev`,
  `exists_iso_contexts`.
-/

namespace CobordismLow.FreeFramed

open CategoryTheory Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 (ElbowCells.foldRight)
open Canon.Bord2.Oriented (Point plusWord minusWord)

/-- The cusp generators. -/
inductive IsCusp : ∀ ⦃a b : Word Point⦄ ⦃f g : Sentence Elbow a b⦄, Cell f g → Prop
  /-- A zigzag of the positive point dies. -/
  | plusDeath : IsCusp .cuspPlusDeath
  /-- A zigzag of the positive point is born. -/
  | plusBirth : IsCusp .cuspPlusBirth
  /-- A zigzag of the negative point dies. -/
  | minusDeath : IsCusp .cuspMinusDeath
  /-- A zigzag of the negative point is born. -/
  | minusBirth : IsCusp .cuspMinusBirth

/-- The cusps as a class of generators. -/
abbrev cusps : GeneratorClass presentation := IsCusp

/-- The free pair on coherence cells and cusps alone. -/
abbrev CuspFree : Type := (restrict cusps).Free

/-- The positive point. -/
abbrev posPt : presentation.Free := ⟨plusWord⟩

/-- The negative point. -/
abbrev negPt : presentation.Free := ⟨minusWord⟩

/-- The pair of points. -/
abbrev pairPt : presentation.Free := ⟨.tensor plusWord minusWord⟩

/-- The evaluation. -/
abbrev evHom : pairPt ⟶ unit := Free.ofHom (P := presentation) Elbow.ev

/-- The coevaluation. -/
abbrev coevHom : (unit : presentation.Free) ⟶ pairPt := Free.ofHom (P := presentation) Elbow.coev

/-- The right adjoint of the evaluation. -/
abbrev evRightHom : (unit : presentation.Free) ⟶ pairPt :=
  Free.ofHom (P := presentation) Elbow.evRight

/-- The left adjoint of the evaluation. -/
abbrev evLeftHom : (unit : presentation.Free) ⟶ pairPt :=
  Free.ofHom (P := presentation) Elbow.evLeft

/-- The cusp of the positive point, among the cusps alone. -/
def cuspPlusIso : (Sentence.eval (fun x => Free.mk (P := restrict cusps) (.of x))
    (fun g => ClassWords.homCast (Sentence.of g)) zigzagPlus) ≅
      𝟙 (Free.mk (P := restrict cusps) plusWord) where
  hom := Free.ofHom₂ (P := restrict cusps) ⟨Cell.cuspPlusDeath, .plusDeath⟩
  inv := Free.ofHom₂ (P := restrict cusps) ⟨Cell.cuspPlusBirth, .plusBirth⟩
  hom_inv_id := Free.cellMk_eq_of_rel (P := restrict cusps)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.cuspPlus)
  inv_hom_id := Free.cellMk_eq_of_rel (P := restrict cusps)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.cuspPlus')

/-- The cusp of the negative point, among the cusps alone. -/
def cuspMinusIso : (Sentence.eval (fun x => Free.mk (P := restrict cusps) (.of x))
    (fun g => ClassWords.homCast (Sentence.of g)) zigzagMinus) ≅
      𝟙 (Free.mk (P := restrict cusps) minusWord) where
  hom := Free.ofHom₂ (P := restrict cusps) ⟨Cell.cuspMinusDeath, .minusDeath⟩
  inv := Free.ofHom₂ (P := restrict cusps) ⟨Cell.cuspMinusBirth, .minusBirth⟩
  hom_inv_id := Free.cellMk_eq_of_rel (P := restrict cusps)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.cuspMinus)
  inv_hom_id := Free.cellMk_eq_of_rel (P := restrict cusps)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.cuspMinus')

/-- The universal model among the cusps alone. -/
abbrev cuspValues : (restrict cusps).toSymmetricMonoidalComputad.Interpretation CuspFree :=
  (Free.universalModel (P := restrict cusps)).toInterpretation

/-- The letters among the classes of sentences up to cusps. -/
abbrev cuspLetter : Point → ClassCategory CuspFree := letterClass cuspValues.obj

open MonoidalCategory in
/-- The class of the evaluation. -/
abbrev evClass : cuspLetter .plus ⊗ cuspLetter .minus ⟶ 𝟙_ (ClassCategory CuspFree) :=
  classOf cusps evHom

open MonoidalCategory in
/-- The class of the coevaluation. -/
abbrev coevClass : 𝟙_ (ClassCategory CuspFree) ⟶ cuspLetter .plus ⊗ cuspLetter .minus :=
  classOf cusps coevHom

/-- The elbows satisfy the zigzag equations up to cusps. -/
theorem isZigzag_cusps : MonoidalElbows.IsZigzag evClass coevClass :=
  isZigzag_cls (B := CuspFree) ⟨cuspPlusIso⟩ ⟨cuspMinusIso⟩

open MonoidalCategory TwistedComposites in
/-- Every sentence is a composite of elbows, exchanges and endomorphisms of letters. -/
theorem isRead_sentence {v w : Word Point} (f : Sentence Elbow v w) :
    IsRead cuspValues.obj (fun _ _ ↦ True) evClass coevClass (v := v) (w := w)
      (cls (cuspValues.evalHom f)) := by
  have state : ∀ (ψ : 𝟙_ (ClassCategory CuspFree) ⟶ cuspLetter .plus ⊗ cuspLetter .minus)
      (L : List Point), IsComposite cuspLetter (fun _ _ ↦ True) evClass coevClass
        (L := L) (L' := Point.plus :: Point.minus :: L)
        ((chart cuspValues.obj .unit L).inv ≫ ψ ▷ MonoidalElbows.nest cuspLetter L ≫
          (chart cuspValues.obj (.tensor plusWord minusWord) L).hom) := by
    intro ψ L
    obtain ⟨g, rfl⟩ := exists_eq_coev_first isZigzag_cusps ψ
    refine isComposite_of_eq ?_ ((IsComposite.coev L).comp (.twist (.front
      (S := fun _ _ ↦ True) (x := Point.plus) (h := g) trivial (Point.minus :: L))))
    change (λ_ _).inv ≫ (coevClass ≫ g ▷ cuspLetter .minus) ▷ _ ≫
      ((α_ (cuspLetter .plus) (cuspLetter .minus) _) ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫
        Iso.refl _).hom = MonoidalElbows.coevFirst coevClass _ ≫ g ▷ _
    simp [MonoidalElbows.coevFirst]
  refine isRead_evalHom (I := cuspValues) (fun g L ↦ ?_) f
  match g with
  | .ev =>
    refine isComposite_of_eq ?_ (.ev L)
    change ((α_ (cuspLetter .plus) (cuspLetter .minus) _) ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫
        Iso.refl _).inv ≫ evClass ▷ _ ≫ (λ_ _).hom = MonoidalElbows.evFirst evClass _
    simp [MonoidalElbows.evFirst]
  | .coev => exact state _ L
  | .evRight => exact state _ L
  | .evLeft => exact state _ L

/-- A sentence names the class of its value. -/
theorem classOf_heq_evalHom {v w : Word Point} (f : Sentence Elbow v w) :
    HEq (cls (cuspValues.evalHom f))
      (cls (B := CuspFree) (a := Free.mk v) (b := Free.mk w) f) := by
  have key : ∀ {a a' b b' : CuspFree} {x : a ⟶ b} {y : a' ⟶ b'}, a = a' → b = b' → HEq x y →
      HEq (cls x) (cls y) := by
    intro a a' b b' x y ha hb hxy
    subst ha hb; cases hxy; rfl
  exact (key (ClassWords.eval_word (P := restrict cusps) v)
    (ClassWords.eval_word (P := restrict cusps) w)
      (ClassWords.eval_sentence (P := restrict cusps) f)).trans
    (heq_of_eq (cls_eq (normaliseIso (P := restrict cusps) f)))

/-- Two inserted pairs, the second turned and inside the first. -/
abbrev doubleCoevHom : (unit : presentation.Free) ⟶ tensorObj pairPt pairPt :=
  coevHom ≫
    (tensorHom ((SymmetricMonoidalBicategoryData.rightUnitor posPt).hom ≫
        tensorHom (𝟙 posPt) (coevHom ≫ braiding posPt negPt) ≫
        (SymmetricMonoidalBicategoryData.associator _ _ _).inv) (𝟙 negPt) ≫
      (SymmetricMonoidalBicategoryData.associator _ _ _).hom)

/-- The turned evaluation of the last two of three points. -/
abbrev foldPlus : tensorObj pairPt posPt ⟶ posPt :=
  ElbowCells.foldRight (b := negPt) (braiding negPt posPt ≫ evHom)

/-- Two pairs removed crossed, with an endomorphism on each positive point. -/
abbrev crossedWith (f₁ f₂ : posPt ⟶ posPt) : tensorObj pairPt pairPt ⟶ unit :=
  (SymmetricMonoidalBicategoryData.associator pairPt posPt negPt).inv ≫
    tensorHom (tensorHom (𝟙 pairPt) f₂ ≫ foldPlus ≫ f₁) (𝟙 negPt) ≫ evHom

/-- A sentence out of the unit into a product with the positive point inserts a pair. -/
theorem exists_iso_coev_comp {w : presentation.Free} (h : unit ⟶ tensorObj posPt w) :
    ∃ (m : negPt ⟶ w) (i : h ≅ coevHom ≫ tensorHom (𝟙 posPt) m), IsPastingIso cusps i := by
  obtain ⟨m, hm⟩ := TwistedComposites.exists_eq_coev isZigzag_cusps
    (W := (⟨Free.mk w.word⟩ : ClassCategory CuspFree)) (classOf cusps h)
  obtain ⟨m, rfl⟩ := Quotient.exists_rep m
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls (p := cusps) (f := h)
    (g := coevHom ≫ tensorHom (𝟙 posPt) m) hm
  exact ⟨m, i, hi⟩

/-- A sentence out of the unit into a product with the pair inserts two pairs. -/
theorem exists_iso_doubleCoev {w : presentation.Free} (h : unit ⟶ tensorObj pairPt w) :
    ∃ (m : pairPt ⟶ w) (i : h ≅ doubleCoevHom ≫ tensorHom (𝟙 pairPt) m),
      IsPastingIso cusps i := by
  obtain ⟨m, hm⟩ := isZigzag_cusps.exists_eq_doubleCoev
    (W := (⟨Free.mk w.word⟩ : ClassCategory CuspFree)) (classOf cusps h)
  obtain ⟨m, rfl⟩ := Quotient.exists_rep m
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls (p := cusps) (f := h)
    (g := doubleCoevHom ≫ tensorHom (𝟙 pairPt) m) hm
  exact ⟨m, i, hi⟩

open MonoidalCategory in
/-- A sentence from two pairs to the unit removes them separately or crossed. -/
theorem exists_iso_contexts (q : tensorObj pairPt pairPt ⟶ (unit : presentation.Free)) :
    (∃ (Y Y' : pairPt ⟶ unit)
        (i : q ≅ tensorHom Y Y' ≫ (SymmetricMonoidalBicategoryData.leftUnitor unit).hom),
          IsPastingIso cusps i) ∨
      ∃ (f₁ f₂ : posPt ⟶ posPt) (i : q ≅ crossedWith f₁ f₂), IsPastingIso cusps i := by
  let A := cuspLetter .plus
  let B := cuspLetter .minus
  have hread := (isRead_sentence (v := .tensor (.tensor plusWord minusWord)
    (.tensor plusWord minusWord)) (w := .unit) q) []
  have hm := hread.isMatching isZigzag_cusps (nofun : Point.plus ≠ Point.minus)
    (fun _ _ ↦ trivial)
    (fun {f} _ ↦ by
      obtain ⟨g, hg⟩ := TwistedComposites.exists_eq_coev isZigzag_cusps
        (coevClass ≫ f ▷ cuspLetter .minus)
      exact ⟨g, trivial, hg⟩)
    (fun {g} _ ↦ by
      obtain ⟨f, hf⟩ := TwistedComposites.exists_eq_coev_first isZigzag_cusps
        (coevClass ≫ cuspLetter .plus ◁ g)
      exact ⟨f, trivial, hf⟩) trivial .nil
  obtain ⟨E, E', hE⟩ := hm.eq_separate_or_crossed (nofun : Point.plus ≠ Point.minus)
  have hq := eq_of_heq (classOf_heq_evalHom (v := .tensor (.tensor plusWord minusWord)
    (.tensor plusWord minusWord)) (w := .unit) q)
  rcases hE with hE | hE
  · obtain ⟨Y, rfl⟩ := Quotient.exists_rep E
    obtain ⟨Y', rfl⟩ := Quotient.exists_rep E'
    refine .inl ⟨Y, Y', exists_isPastingIso_of_cls ?_⟩
    exact hq.symm.trans (TwistedComposites.eq_separate_of_reading (A := A) (B := B) _ _ _ hE)
  · obtain ⟨f₁, rfl⟩ := TwistedComposites.exists_eq_ev isZigzag_cusps E
    obtain ⟨f₂, rfl⟩ := TwistedComposites.exists_eq_ev isZigzag_cusps E'
    obtain ⟨f₁, rfl⟩ := Quotient.exists_rep f₁
    obtain ⟨f₂, rfl⟩ := Quotient.exists_rep f₂
    refine .inr ⟨f₁, f₂, exists_isPastingIso_of_cls ?_⟩
    refine hq.symm.trans ((TwistedComposites.eq_crossed_of_reading (A := A) (B := B) _ evClass _ _
        hE).trans ?_)
    let F : A ⟶ A := classOf cusps f₁
    let F' : A ⟶ A := classOf cusps f₂
    change _ = (α_ (A ⊗ B) A B).inv ≫ (((𝟙 (A ⊗ B) ⊗ₘ F') ≫
      ((α_ A B A).hom ≫ (𝟙 A ⊗ₘ ((β_ B A).hom ≫ evClass)) ≫ (ρ_ A).hom) ≫ F) ⊗ₘ 𝟙 B) ≫ evClass
    simp only [id_tensorHom, tensorHom_id]
    rfl

end CobordismLow.FreeFramed
