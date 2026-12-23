/-
The adjoints of the evaluation as twisted coevaluations.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.StrandTwists
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Cusps
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation

/-!
# The adjoints of the evaluation as twisted coevaluations

In the free fully dual pair each adjoint of the evaluation is the coevaluation with a twist of the
positive point, by a pasting of coherence cells and cusps. The values of these pastings in fully
dual data compare the adjoints with the twisted coevaluation; in the free pair they are the
pastings themselves.

## Main definitions

* `CobordismLow.FullyDualData.stateTwistLeft`, `stateTwistRight`: the comparisons.

## Main results

* `CobordismLow.FreeFramed.isPastingIso_stateTwistLeft`, `isPastingIso_stateTwistRight`: in the
  free pair the comparisons are pastings of cusps.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

open Canon Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalComputad
  Canon.SymmetricMonoidalPresentation Canon.SymmetricMonoidalPresentation.Free

namespace FreeFramed

open MonoidalCategory in
/-- A state is the coevaluation followed by its zigzag on the first letter, and the zigzag of the
turned state is the same endomorphism. -/
theorem coev_whiskerRight_zigzag {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] {A B : C} {e : A ⊗ B ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ B}
    (h : MonoidalElbows.IsZigzag e c) (σ : 𝟙_ C ⟶ A ⊗ B) :
    σ = c ≫ ((((ρ_ A).inv ≫ (𝟙 A ⊗ₘ (σ ≫ (β_ A B).hom))) ≫ (α_ A B A).inv) ≫
          ((e ⊗ₘ 𝟙 A) ≫ (λ_ A).hom) ⊗ₘ 𝟙 B) ∧
      σ = c ≫ ((((λ_ A).inv ≫ (σ ⊗ₘ 𝟙 A)) ≫
          ((α_ A B A).hom ≫ (𝟙 A ⊗ₘ ((β_ B A).hom ≫ e)) ≫ (ρ_ A).hom)) ⊗ₘ 𝟙 B) := by
  simp only [id_tensorHom, tensorHom_id, Category.assoc]
  have k := coev_comp_zigzag (a := A) (b := B) e (c ≫ (β_ A B).hom) (σ ≫ (β_ A B).hom) h.2
  have h₁ : σ = c ≫ ((ρ_ A).inv ≫ A ◁ (σ ≫ (β_ A B).hom) ≫ (α_ A B A).inv ≫ e ▷ A ≫
      (λ_ A).hom) ▷ B := by
    rw [Category.assoc, ← BraidedCategory.braiding_naturality_left] at k
    exact ((cancel_mono (β_ A B).hom).1 ((Category.assoc _ _ _).trans k)).symm
  refine ⟨h₁, h₁.trans ?_⟩
  rw [← zigzag_turn e (σ ≫ (β_ A B).hom), Category.assoc σ, SymmetricCategory.symmetry,
    Category.comp_id]

/-- The left adjoint is a twisted coevaluation by a pasting of cusps. -/
theorem exists_stateTwistLeft : ∃ i : evLeftHom ≅ coevHom ≫ tensorHom
      ((((SymmetricMonoidalBicategoryData.rightUnitor posPt).hom ≫
        tensorHom (𝟙 posPt) (evLeftHom ≫ braiding posPt negPt)) ≫
          (SymmetricMonoidalBicategoryData.associator posPt negPt posPt).inv) ≫
        Canon.Bord2.ElbowCells.foldLeft evHom) (𝟙 negPt), IsPastingIso cusps i :=
  exists_isPastingIso_of_cls
    (coev_whiskerRight_zigzag (A := cuspLetter .plus) (B := cuspLetter .minus) isZigzag_cusps
      (classOf cusps evLeftHom)).1

/-- The right adjoint is a twisted coevaluation by a pasting of cusps. -/
theorem exists_stateTwistRight : ∃ i : evRightHom ≅ coevHom ≫ tensorHom
      (((SymmetricMonoidalBicategoryData.leftUnitor posPt).inv ≫
        tensorHom evRightHom (𝟙 posPt)) ≫ foldPlus) (𝟙 negPt), IsPastingIso cusps i :=
  exists_isPastingIso_of_cls
    (coev_whiskerRight_zigzag (A := cuspLetter .plus) (B := cuspLetter .minus) isZigzag_cusps
      (classOf cusps evRightHom)).2

end FreeFramed

open FreeFramed

namespace FullyDualData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (D : FullyDualData M)

/-- The left adjoint of the evaluation as the coevaluation twisted by it. -/
def stateTwistLeft : D.evLeft ≅ D.coev ≫ tensorHom D.strandLeft (𝟙 D.minus) :=
  (evalPseudofunctor D.toModel).map₂Iso exists_stateTwistLeft.choose

/-- The right adjoint of the evaluation as the coevaluation twisted by it. -/
def stateTwistRight : D.evRight ≅ D.coev ≫ tensorHom D.strandRight (𝟙 D.minus) :=
  (evalPseudofunctor D.toModel).map₂Iso exists_stateTwistRight.choose

end FullyDualData

namespace FreeFramed

open Canon.Bord2.Oriented (Point)

/-- Two models with equal values of the generators are equal. -/
theorem model_ext {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    {I J : presentation.Model M} (ho : I.obj = J.obj)
    (hh : ∀ {a b : Word Point} (f : Elbow a b), HEq (I.hom f) (J.hom f))
    (h₂ : ∀ {a b : Word Point} {f g : Sentence Elbow a b} (η : Cell f g),
      HEq (I.hom₂ η) (J.hom₂ η)) : I = J := by
  obtain ⟨⟨obj, hom, hom₂⟩, rel⟩ := I
  obtain ⟨⟨obj', hom', hom₂'⟩, rel'⟩ := J
  obtain rfl : obj = obj' := ho
  obtain rfl : @hom = @hom' := funext₂ fun a b => funext fun f => eq_of_heq (hh f)
  obtain rfl : @hom₂ = @hom₂' := by
    funext a b f g η
    exact eq_of_heq (h₂ η)
  rfl

/-- The universal data give back the universal model. -/
theorem toModel_universalData :
    universalData.toModel = Free.universalModel (P := presentation) := by
  refine model_ext ?_ ?_ ?_
  · funext x; cases x <;> rfl
  · intro a b f; cases f <;> rfl
  · intro a b f g η; cases η <;> rfl

/-- A 2-morphism of the free pair whose value in each model is that of a paragraph is the class of
the paragraph. -/
theorem heq_cellMk_of_evalMember {a a' b b' : presentation.Free} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g') (x : f ⟶ g)
    (θ : presentation.toSymmetricMonoidalComputad.Paragraph f' g')
    (h : ∀ k, HEq (ClassWords.evalMember (F := SmallModel.model (P := presentation)) k x)
      ((SmallModel.model (P := presentation) k).toInterpretation.eval₂ θ)) :
    HEq x (Free.cellMk θ) := by
  subst ha hb; cases hf; cases hg
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  exact heq_of_eq (ClassWords.cell_eq fun k => eq_of_heq (h k))

/-- In the universal data a 2-morphism between sentences without formal inverses has itself as its
value. -/
theorem evalCell_universalData {a b : presentation.Free} {f g : a ⟶ b} (η : f ⟶ g)
    (hf : normalise (P := presentation) f = f) (hg : normalise (P := presentation) g = g) :
    HEq (evalCell universalData.toModel η) η := by
  rw [toModel_universalData]
  obtain ⟨θ, rfl⟩ := Quotient.exists_rep η
  exact heq_cellMk_of_evalMember (ClassWords.eval_word a.word) (ClassWords.eval_word b.word)
    ((ClassWords.eval_sentence f).trans (heq_of_eq hf))
    ((ClassWords.eval_sentence g).trans (heq_of_eq hg)) _ θ
    fun k => ClassWords.evalMember_paragraph k θ

/-- In the free pair the comparison of the left adjoint with the twisted coevaluation is a pasting
of cusps. -/
theorem isPastingIso_stateTwistLeft :
    IsPastingIso cusps (universalData.stateTwistLeft :
      evLeftHom ≅ coevHom ≫ tensorHom universalData.strandLeft (𝟙 negPt)) := by
  rw [show (universalData.stateTwistLeft : evLeftHom ≅ coevHom ≫
      tensorHom universalData.strandLeft (𝟙 negPt)) = exists_stateTwistLeft.choose from
    Iso.ext (eq_of_heq (evalCell_universalData exists_stateTwistLeft.choose.hom rfl rfl))]
  exact exists_stateTwistLeft.choose_spec

/-- In the free pair the comparison of the right adjoint with the twisted coevaluation is a pasting
of cusps. -/
theorem isPastingIso_stateTwistRight :
    IsPastingIso cusps (universalData.stateTwistRight :
      evRightHom ≅ coevHom ≫ tensorHom universalData.strandRight (𝟙 negPt)) := by
  rw [show (universalData.stateTwistRight : evRightHom ≅ coevHom ≫
      tensorHom universalData.strandRight (𝟙 negPt)) = exists_stateTwistRight.choose from
    Iso.ext (eq_of_heq (evalCell_universalData exists_stateTwistRight.choose.hom rfl rfl))]
  exact exists_stateTwistRight.choose_spec

end FreeFramed

end CobordismLow
