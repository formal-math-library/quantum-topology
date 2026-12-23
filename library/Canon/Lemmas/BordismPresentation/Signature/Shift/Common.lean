/-
The model which identifies what two models identify, compared with either.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.FreeModel
import Canon.Lemmas.BordismPresentation.Signature.Shift.Functional

/-!
# The common model of two models

For models `ψ` and `φ` of a presentation, the free bicategory on the pairs of paragraphs which both
identify has a model which is full and identifies no more.  It compares with `ψ`; a relation whose
two sides have the same shifts in it can be added, and then the shifts of related paragraphs agree.

* `BordismPresentation.Signature.commonModel`, `comparison`: the model and the comparison.
* `BordismPresentation.Signature.paragraphShifts_eq_of_freeRel`: related paragraphs have one set
  of shifts.
* `BordismPresentation.Signature.paragraph_eq_of_sameShifts`: one value in `ψ` and a common set of
  shifts on which the comparison is one-to-one give one value in `φ`.
-/

universe w v u₁ w' v' u₁' u

open CategoryTheory Bicategory SymmetricMonoidalComputad

noncomputable section

namespace BordismPresentation.Signature

variable {P : SymmetricMonoidalPresentation.{u}} {B : SymMonBicat.{w', v', u₁'}}
  {N : SymMonBicat.{w, v, u₁}} (ψ : P.Model B) (φ : P.Model N)

/-- The generators with the pairs of paragraphs which both models identify. -/
abbrev commonRelations : SymmetricMonoidalPresentation.{u} where
  toSymmetricMonoidalComputad := P.toSymmetricMonoidalComputad
  rel p q := ψ.paragraph p = ψ.paragraph q ∧ φ.paragraph p = φ.paragraph q

/-- The common model. -/
def commonModel : P.Model (commonRelations ψ φ).freeQuotient where
  obj := (commonRelations ψ φ).freeModel.obj
  hom := (commonRelations ψ φ).freeModel.hom
  hom₂ := (commonRelations ψ φ).freeModel.hom₂
  rel_eq p q h := (commonRelations ψ φ).freeModel.rel_eq p q
    ⟨ψ.rel_eq p q h, φ.rel_eq p q h⟩

/-- The common model identifies what both models identify and no more. -/
theorem commonModel_paragraph_eq_iff {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (p q : Paragraph P.gen₂ f g) :
    (commonModel ψ φ).paragraph p = (commonModel ψ φ).paragraph q ↔
      ψ.paragraph p = ψ.paragraph q ∧ φ.paragraph p = φ.paragraph q := by
  refine ⟨fun h => ?_, fun h => (commonRelations ψ φ).freeModel.rel_eq p q h⟩
  have hr : (commonRelations ψ φ).freeRel p q :=
    ((commonRelations ψ φ).tautModel_paragraph_eq_iff (commonRelations ψ φ).isAdmissible_freeRel
      (fun _ _ _ _ _ _ => (commonRelations ψ φ).freeRel_of_rel) p q).1 h
  let ψ' : (commonRelations ψ φ).Model B :=
    { obj := ψ.obj, hom := ψ.hom, hom₂ := ψ.hom₂, rel_eq := fun _ _ e => e.1 }
  let φ' : (commonRelations ψ φ).Model N :=
    { obj := φ.obj, hom := φ.hom, hom₂ := φ.hom₂, rel_eq := fun _ _ e => e.2 }
  exact ⟨ψ'.eq_of_freeRel hr, φ'.eq_of_freeRel hr⟩

/-- Every 2-cell of the common model is the value of a paragraph. -/
theorem isParagraphFull_commonModel : IsParagraphFull (commonModel ψ φ) := by
  intro a b f g η
  let Q := commonRelations ψ φ
  let c := fun s => Q.freeQuotient.idInvComparison Q.freeModel.obj
    (tautIdInv Q.isAdmissible_freeRel) (tautIdInvIso Q.isAdmissible_freeRel) Q.freeModel.hom
      (a := a) (b := b) s
  obtain ⟨p, hp⟩ :=
    Classification.exists_conj_paragraph Q f g ((c f).hom ≫ η ≫ (c g).inv)
  refine ⟨p, ?_⟩
  have h : (c f).hom ≫ Q.freeModel.paragraph p ≫ (c g).inv = (c f).hom ≫ η ≫ (c g).inv := hp
  exact (cancel_mono (c g).inv).1 ((cancel_epi (c f).hom).1 h)

/-- The comparison of the common model with the first model. -/
def comparison : ModelComparison (commonModel ψ φ) ψ where
  map η := ψ.paragraph (isParagraphFull_commonModel ψ φ _ _ η).choose
  map_paragraph p := ((commonModel_paragraph_eq_iff ψ φ _ p).1
    (isParagraphFull_commonModel ψ φ _ _ ((commonModel ψ φ).paragraph p)).choose_spec).1

variable {ψ φ}

/-- Two paragraphs have the same shifts. -/
abbrev sameShifts {E : SymMonBicat.{w, v, u₁}} (κ : P.Model E)
    (L : ∀ x : P.gen₀, Set (𝟙 (κ.obj x) ⟶ 𝟙 (κ.obj x))) :
    ParRel P.toSymmetricMonoidalComputad :=
  fun _ _ _ _ p q => paragraphShifts κ L p = paragraphShifts κ L q

/-- Relations whose sides have the same shifts generate relations with this property, if having
the same shifts is admissible. -/
theorem paragraphShifts_eq_of_freeRel {E : SymMonBicat.{w, v, u₁}} {κ : P.Model E}
    {L : ∀ x : P.gen₀, Set (𝟙 (κ.obj x) ⟶ 𝟙 (κ.obj x))} (hadm : IsAdmissible (sameShifts κ L))
    {R : ParRel P.toSymmetricMonoidalComputad}
    (hR : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
      (p q : Paragraph P.gen₂ f g), R p q → paragraphShifts κ L p = paragraphShifts κ L q)
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {p q : Paragraph P.gen₂ f g}
    (h : SymmetricMonoidalPresentation.freeRel
      { toSymmetricMonoidalComputad := P.toSymmetricMonoidalComputad, rel := fun s t => R s t }
      p q) :
    paragraphShifts κ L p = paragraphShifts κ L q :=
  (SymmetricMonoidalPresentation.freeRel_iff
    { toSymmetricMonoidalComputad := P.toSymmetricMonoidalComputad, rel := fun s t => R s t }
    p q).1 h _ hadm hR

/-- If the comparison is one-to-one on a common set of shifts of two paragraphs with one value in
`ψ`, they have one value in `φ`. -/
theorem paragraph_eq_of_sameShifts
    {L : ∀ x : P.gen₀, Set (𝟙 ((commonModel ψ φ).obj x) ⟶ 𝟙 ((commonModel ψ φ).obj x))}
    (hL : IsLoopFamily (commonModel ψ φ) L) {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} {p p' q : Paragraph P.gen₂ f g}
    (hp : paragraphShifts (commonModel ψ φ) L p = paragraphShifts (commonModel ψ φ) L q)
    (hp' : paragraphShifts (commonModel ψ φ) L p' = paragraphShifts (commonModel ψ φ) L q)
    (hq : Set.InjOn (comparison ψ φ).map (paragraphShifts (commonModel ψ φ) L q))
    (h : ψ.paragraph p = ψ.paragraph p') : φ.paragraph p = φ.paragraph p' :=
  ((commonModel_paragraph_eq_iff ψ φ p p').1 <| hq
    (hp ▸ paragraph_mem_paragraphShifts hL p) (hp' ▸ paragraph_mem_paragraphShifts hL p')
    (by rw [(comparison ψ φ).map_paragraph, (comparison ψ φ).map_paragraph, h])).2

end BordismPresentation.Signature
