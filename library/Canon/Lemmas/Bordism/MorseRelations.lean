import Canon.Geometry.Manifold.Bordism.OrientedPresentation
import Canon.Lemmas.Bicategory.ParagraphWeight

/-!
# The Morse relations of oriented surfaces

The presentation of the oriented bordism bicategory has two elbows between the empty set and the two
points.  A birth and a saddle compare their composites with identities in the one direction, a
cosaddle and a death in the other.  The two-dimensional Morse relations say that the elbows are
adjoint to each other on both sides.

## Main results

* `Bordism.forall_isOrientedMorseRelation_iff`: what the relations say of values of the generators.
-/

open CategoryTheory CategoryTheory.Bicategory

namespace Bordism

/-- The two composites that the Morse relations draw are identities for the unit and the counit of
an adjunction. -/
private theorem pasting_eq_id {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (A : Adjunction f g) :
    ((((λ_ f).inv ≫ A.unit ▷ f ≫ (f ≫ g) ◁ 𝟙 f) ≫ (α_ f g f).hom) ≫
      𝟙 f ▷ (g ≫ f) ≫ f ◁ A.counit) ≫ (ρ_ f).hom = 𝟙 f ∧
    ((((ρ_ g).inv ≫ 𝟙 g ▷ 𝟙 a ≫ g ◁ A.unit) ≫ (α_ g f g).inv) ≫
      A.counit ▷ g ≫ 𝟙 b ◁ 𝟙 g) ≫ (λ_ g).hom = 𝟙 g := by
  have h : A.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ A.counit = (λ_ f).hom ≫ (ρ_ f).inv := by
    simpa [leftZigzag, bicategoricalComp] using A.left_triangle
  have h' : g ◁ A.unit ≫ (α_ g f g).inv ≫ A.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv := by
    simpa [rightZigzag, bicategoricalComp] using A.right_triangle
  constructor
  · simp [reassoc_of% h]
  · simp [reassoc_of% h']

/-- **The two-dimensional Morse relations** hold for values of the generators in a symmetric
monoidal bicategory exactly if the values of the birth and of the saddle are the unit and the counit
of an adjunction between the values of the two elbows, and those of the cosaddle and of the death
are the unit and the counit of an adjunction in the other direction. -/
theorem forall_isOrientedMorseRelation_iff {N : SymMonBicat}
    (o : ULift.{1} Bool → N.carrier)
    (m : ∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}, BordTwoOrientedGen₁ a b →
      (N.evalWord o a ⟶ N.evalWord o b))
    (t : ∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}
      {f g : BinarySentence BordTwoOrientedGen₁ a b}, BordTwoOrientedGen₂ f g →
      (N.evalSentence o m f ⟶ N.evalSentence o m g)) :
    (∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}
      {f g : BinarySentence BordTwoOrientedGen₁ a b} {p q : Paragraph @BordTwoOrientedGen₂ f g},
      IsOrientedMorseRelation p q → N.evalParagraph o m t p = N.evalParagraph o m t q) ↔
    (∃ A : Adjunction (m .coev) (m .ev), A.unit = t .birth ∧ A.counit = t .saddle) ∧
      ∃ A : Adjunction (m .ev) (m .coev), A.unit = t .cosaddle ∧ A.counit = t .death := by
  refine ⟨fun h => ⟨⟨⟨t .birth, t .saddle, leftZigzag_eq_of_pasting _ _ (h .birthSaddle),
      rightZigzag_eq_of_pasting _ _ (h .saddleBirth)⟩, rfl, rfl⟩,
    ⟨t .cosaddle, t .death, leftZigzag_eq_of_pasting _ _ (h .cosaddleDeath),
      rightZigzag_eq_of_pasting _ _ (h .deathCosaddle)⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨⟨A, hA, hA'⟩, C, hC, hC'⟩ a b f g p q hpq
  have h := pasting_eq_id A
  have h' := pasting_eq_id C
  rw [hA, hA'] at h
  rw [hC, hC'] at h'
  exact match hpq with
    | .birthSaddle => h.1
    | .saddleBirth => h.2
    | .cosaddleDeath => h'.1
    | .deathCosaddle => h'.2

end Bordism
