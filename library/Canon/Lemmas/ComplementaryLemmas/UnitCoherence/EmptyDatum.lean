/-
The symmetric monoidal bicategories presented by a datum without generators.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Biequivalence
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Paragraphs
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence

/-!
# The datum without generators

The free symmetric monoidal bicategory on a datum without generators is a point, whatever the
relations: any two words are joined by a sentence, any two parallel sentences by a paragraph, and
parallel paragraphs are equal in every model. So a symmetric monoidal bicategory is presented by
such a datum exactly when it is equivalent to the point.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace ComplementaryLemmas.UnitCoherence

open Pointed (point)
open Marked (mark)

section Marked

variable {B : Type u₁} [Bicategory.{w, v} B]

/-- Parallel marked 1-cells are isomorphic. -/
theorem nonempty_iso_of_marked (I : B) {X Y : B} [Pointed I X] [Pointed I Y] (f g : X ⟶ Y)
    [Marked I f] [Marked I g] : Nonempty (f ≅ g) := by
  obtain ⟨t, ⟨η⟩, ⟨ε⟩⟩ := Pointed.isEquivalence I Y
  exact ⟨((Bicategory.Equivalence.mkOfAdjointifyCounit η ε).postcompEquivalence
    X).fullyFaithfulFunctor.preimageIso (mark I f ≪≫ (mark I g).symm)⟩

/-- Pointed objects are equivalent. -/
theorem nonempty_equivalence_of_pointed (I X Y : B) [Pointed I X] [Pointed I Y] :
    Nonempty (Bicategory.Equivalence X Y) := by
  obtain ⟨t, ⟨η⟩, ⟨ε⟩⟩ := Pointed.isEquivalence I Y
  obtain ⟨s, ⟨η'⟩, ⟨ε'⟩⟩ := (Pointed.isEquivalence I X).comp
    (show Bicategory.IsEquivalence t from ⟨point I Y, ⟨ε.symm⟩, ⟨η.symm⟩⟩)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η' ε'⟩

end Marked

variable {P : SymmetricMonoidalPresentation.{u}} [IsEmpty P.gen₀]
  [∀ a b : FreeMonoidalCategory P.gen₀, IsEmpty (P.gen₁ a b)] {M : SymMonBicat.{w, v, u₁}}
  (φ : P.Model M) {a b : FreeMonoidalCategory P.gen₀}

/-- The values of parallel sentences in no generators are isomorphic. -/
theorem nonempty_sentence_iso (f g : BinarySentence P.gen₁ a b) :
    Nonempty (φ.sentence f ≅ φ.sentence g) := by
  obtain ⟨_⟩ := nonempty_unitorMark M.monoidal.twoUnitors
  let _ := assocMark M.monoidal.twoUnitors
  obtain ⟨_⟩ := nonempty_braidMark M.monoidal.twoUnitors M.symmetric.hexagonators
  exact nonempty_iso_of_marked M.monoidal.tensorUnit.unit _ _

omit [∀ a b : FreeMonoidalCategory P.gen₀, IsEmpty (P.gen₁ a b)] in
/-- Any two words in no generating objects are joined by a sentence. -/
theorem nonempty_sentence (a b : FreeMonoidalCategory P.gen₀) :
    Nonempty (BinarySentence P.gen₁ a b) := by
  obtain ⟨κ, -, h, -⟩ := P.isFree_freeQuotient.exists_model
  obtain ⟨e⟩ := nonempty_equivalence_of_pointed P.freeQuotient.monoidal.tensorUnit.unit
    (κ.word a) (κ.word b)
  exact ⟨(h a b e.hom).choose⟩

/-- Any two parallel sentences in no generators are joined by a paragraph. -/
theorem nonempty_paragraph (f g : BinarySentence P.gen₁ a b) : Nonempty (Paragraph P.gen₂ f g) := by
  obtain ⟨κ, -, -, h, -⟩ := P.isFree_freeQuotient.exists_model
  obtain ⟨i⟩ := nonempty_sentence_iso κ f g
  exact ⟨(h f g i.hom).choose⟩

variable [∀ (a b : FreeMonoidalCategory P.gen₀) (f g : BinarySentence P.gen₁ a b),
  IsEmpty (P.gen₂ f g)]

/-- A datum without generators presents a symmetric monoidal bicategory exactly when this is
equivalent to the point: every object is equivalent to the unit, every endomorphism of the unit is
isomorphic to the identity and the identity has no other endomorphism than its identity. -/
theorem isBiequivalence_iff : φ.IsBiequivalence ↔
    (∀ c : M.carrier, Nonempty (Bicategory.Equivalence M.monoidal.tensorUnit.unit c)) ∧
    (∀ h : M.monoidal.tensorUnit.unit ⟶ M.monoidal.tensorUnit.unit, Nonempty (𝟙 _ ≅ h)) ∧
    ∀ α : 𝟙 M.monoidal.tensorUnit.unit ⟶ 𝟙 M.monoidal.tensorUnit.unit, α = 𝟙 _ := by
  constructor
  · rintro ⟨h₀, h₁, h₂, -⟩
    refine ⟨fun c => ?_, fun h => ?_, fun α => ?_⟩
    · obtain ⟨a, ⟨e⟩⟩ := h₀ c
      obtain ⟨s, ⟨η⟩, ⟨ε⟩⟩ := (show Bicategory.IsEquivalence (point M.monoidal.tensorUnit.unit
        (φ.word a)) from Pointed.isEquivalence _ _)
      obtain ⟨t, ⟨η'⟩, ⟨ε'⟩⟩ := (show Bicategory.IsEquivalence s from ⟨_, ⟨ε.symm⟩, ⟨η.symm⟩⟩).comp
        (show Bicategory.IsEquivalence e.hom from ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩)
      exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η' ε'⟩
    · obtain ⟨f, ⟨i⟩⟩ := h₁ .unit .unit h
      obtain ⟨j⟩ := nonempty_sentence_iso φ (.word (.sym (.id .unit))) f
      exact ⟨j ≪≫ i⟩
    · obtain ⟨p, hp⟩ := h₂ (.word (.sym (.id .unit))) (.word (.sym (.id .unit))) α
      obtain ⟨q, hq⟩ := h₂ (.word (.sym (.id .unit))) (.word (.sym (.id .unit))) (𝟙 _)
      exact hp.symm.trans ((evalParagraph_eq_of_isEmpty M φ.obj φ.hom φ.hom₂ p q).trans hq)
  · rintro ⟨h₀, h₁, h₂⟩
    obtain ⟨_⟩ := nonempty_unitorMark M.monoidal.twoUnitors
    let _ := assocMark M.monoidal.twoUnitors
    obtain ⟨_⟩ := nonempty_braidMark M.monoidal.twoUnitors M.symmetric.hexagonators
    have hs (a b : Scalar M.monoidal.tensorUnit.unit) : a = b :=
      Scalar.ext ((h₂ a.cell).trans (h₂ b.cell).symm)
    refine ⟨fun c => ⟨.unit, h₀ c⟩, fun a b h => ?_, fun f g α => ?_, fun p q =>
      ⟨fun _ N ψ => evalParagraph_eq_of_isEmpty N ψ.obj ψ.hom ψ.hom₂ p q,
        fun _ => evalParagraph_eq_of_isEmpty M φ.obj φ.hom φ.hom₂ p q⟩⟩
    · obtain ⟨f⟩ := nonempty_sentence (P := P) a b
      obtain ⟨s, ⟨η⟩, ⟨ε⟩⟩ := Pointed.isEquivalence M.monoidal.tensorUnit.unit (φ.word a)
      obtain ⟨i⟩ := h₁ (s ≫ h ≫ point M.monoidal.tensorUnit.unit (φ.word b))
      let _ : Marked M.monoidal.tensorUnit.unit h := ⟨(λ_ _).symm ≪≫ whiskerRightIso η _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ i.symm ≪≫ ρ_ _⟩
      exact ⟨f, nonempty_iso_of_marked M.monoidal.tensorUnit.unit _ _⟩
    · obtain ⟨p⟩ := nonempty_paragraph f g
      exact ⟨p, eq_of_deg_eq (I := M.monoidal.tensorUnit.unit) (hs _ _)⟩

/-- A datum without generators presents every symmetric monoidal bicategory with one object, one
1-cell and one 2-cell. -/
theorem isBiequivalence_of_subsingleton [Subsingleton M.carrier]
    [∀ A B : M.carrier, Subsingleton (A ⟶ B)]
    [∀ (A B : M.carrier) (f g : A ⟶ B), Subsingleton (f ⟶ g)] : φ.IsBiequivalence := by
  refine (isBiequivalence_iff φ).2 ⟨fun c => ?_, fun h => ?_, fun α => Subsingleton.elim _ _⟩
  · cases Subsingleton.elim M.monoidal.tensorUnit.unit c
    exact ⟨Bicategory.Equivalence.id _⟩
  · cases Subsingleton.elim (𝟙 M.monoidal.tensorUnit.unit) h
    exact ⟨Iso.refl _⟩

end ComplementaryLemmas.UnitCoherence
