/-
Tests for the biequivalence criterion for the comparison homomorphism of a presentation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Biequivalence
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free
import Canon.Lemmas.Bicategory.FreeSymmetric.CellPresentation
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence

namespace CategoryTheory.Bicategory.FreeSymmetricBiequivalenceSanity

open CategoryTheory Bicategory SymmetricMonoidalPresentation SymmetricMonoidalComputad
  IntegerModel

universe w v u₁ u

/-- Every symmetric monoidal bicategory is presented by its own cells: the model of the
presentation by all objects, all 1-cells and all 2-cells, with the equations that hold for
relations, satisfies the biequivalence criterion. -/
theorem fullModel_isBiequivalence (M : SymMonBicat.{u, u, u}) :
    (M.fullModel id).IsBiequivalence :=
  ⟨fun c => ⟨.of c, ⟨Bicategory.Equivalence.id c⟩⟩,
    fun _ _ h => ⟨.word (.gen h), ⟨Iso.refl _⟩⟩,
    fun _ _ θ => ⟨.single (.word (.gen θ)), rfl⟩,
    fun p q => M.cellModel_paragraph_eq_iff _ _ _ p q⟩

/-- A model that names the objects by the binary words and the 1-morphisms by the binary
sentences, one to one, satisfies the first two conditions of the criterion. -/
theorem isBiequivalence_of_bijective {P : SymmetricMonoidalPresentation.{u}}
    {M : SymMonBicat.{w, v, u₁}} (κ : P.Model M) (h₀ : Function.Bijective κ.word)
    (h₁ : ∀ a b : FreeMonoidalCategory P.gen₀,
      Function.Bijective fun f : BinarySentence P.gen₁ a b => κ.sentence f)
    (h₂ : ∀ {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b),
      Function.Surjective fun p : Paragraph P.gen₂ f g => κ.paragraph p)
    (h₃ : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (p q : Paragraph P.gen₂ f g), κ.paragraph p = κ.paragraph q ↔
        ∀ (N : SymMonBicat.{u, u, u}) (ψ : P.Model N), ψ.paragraph p = ψ.paragraph q) :
    κ.IsBiequivalence := by
  refine ⟨fun c => ?_, fun a b h => ?_, h₂, h₃⟩
  · obtain ⟨a, rfl⟩ := h₀.2 c
    exact ⟨a, ⟨Bicategory.Equivalence.id _⟩⟩
  · obtain ⟨f, rfl⟩ := (h₁ a b).2 h
    exact ⟨f, ⟨Iso.refl _⟩⟩

/-- The comparison of a free symmetric monoidal bicategory `F(G, R)` with itself: it has a
model of the presentation that names the objects by the binary words and satisfies the
biequivalence criterion. -/
theorem exists_isBiequivalence_of_isFree {P : SymmetricMonoidalPresentation.{u}}
    {F : SymMonBicat.{u, u, u}} (h : P.IsFree F) :
    ∃ κ : P.Model F, Function.Bijective κ.word ∧ κ.IsBiequivalence := by
  obtain ⟨κ, h₀, h₁, h₂, h₃⟩ := h.exists_model
  refine ⟨κ, h₀, fun c => ?_, h₁, h₂, h₃⟩
  obtain ⟨a, rfl⟩ := h₀.2 c
  exact ⟨a, ⟨Bicategory.Equivalence.id _⟩⟩

/-- Every generating datum has a symmetric monoidal bicategory presented by it. -/
theorem exists_model_isBiequivalence (P : SymmetricMonoidalPresentation.{u}) :
    ∃ (F : SymMonBicat.{u, u, u}) (κ : P.Model F), κ.IsBiequivalence :=
  (exists_isBiequivalence_of_isFree P.isFree_freeQuotient).elim fun κ h =>
    ⟨P.freeQuotient, κ, h.2⟩

/-- Essential surjectivity on objects is part of the criterion: the presentation of the integers
by all cells over no generating object does not satisfy it, since every binary word has value
`0` and the object `1` is equivalent to no such value. -/
theorem not_isBiequivalence_fullModel_of_isEmpty :
    ¬ (intSym.{u}.fullModel (PEmpty.elim : PEmpty.{u + 1} → GModel.{u})).IsBiequivalence := by
  intro h
  obtain ⟨a, ⟨e⟩⟩ := h.1 ⟨1⟩
  have h₁ := n_eq_of_equivalence e
  have h₀ := evalWord_n_of_isEmpty (PEmpty.elim : PEmpty.{u + 1} → GModel.{u}) a
  exact absurd (h₀.symm.trans h₁) (by decide)

/-- Essential fullness on 1-morphisms is part of the criterion: the presentation of the integers
by all objects and all 2-cells without generating 1-morphisms does not satisfy it, since the
values of its binary sentences have degree `0` and a 1-cell of degree `1` is isomorphic to no
such value. -/
theorem not_isBiequivalence_noHomModel :
    ¬ (intSym.{u}.noHomModel (id : GModel.{u} → GModel.{u})).IsBiequivalence := by
  intro h
  obtain ⟨f, ⟨e⟩⟩ := h.2.1 (.of ⟨0⟩) (.of ⟨0⟩) (oneCell ⟨0⟩ 1)
  have h₁ := deg_eq_of_iso e
  have h₀ := deg_noHomModel_sentence (id : GModel.{u} → GModel.{u}) f
  exact absurd (h₀.symm.trans h₁) (by decide)

/-- Local surjectivity on 2-morphisms is part of the criterion: the presentation of the integers
by all objects and all 1-cells without generating 2-morphisms does not satisfy it, since the
values of its paragraphs are `0` and the 2-cell of value `1` on the identity of the unit is no
such value. -/
theorem not_isBiequivalence_noHom₂Model :
    ¬ (intSym.{u}.noHom₂Model (id : GModel.{u} → GModel.{u})).IsBiequivalence := by
  intro h
  obtain ⟨p, hp⟩ := h.2.2.1 (.word (.sym (.id .unit))) (.word (.sym (.id .unit))) (cell rfl 1)
  have h₀ := val_noHom₂Model_paragraph (id : GModel.{u} → GModel.{u}) p
  exact absurd (h₀.symm.trans (congrArg val hp)) (by decide)

/-- Local injectivity on the classes of paragraphs is part of the criterion: the generators of
the integers by all cells, with no relation, do not satisfy it, since the generating 2-morphism
given by an identity 2-cell and the identity paragraph have the same value and are told apart
by another model. -/
theorem not_isBiequivalence_looseModel :
    ¬ (intSym.{u}.looseModel (id : GModel.{u} → GModel.{u})).IsBiequivalence := by
  intro h
  have h₀ := looseModel_paragraph_gen_id (id : GModel.{u} → GModel.{u})
    (.word (.sym (.id .unit)))
  exact h₀.2 ((h.2.2.2 _ _).1 h₀.1 intSym.{u} (looseShiftModel id))

/-- Paragraphs related by the closure of the generating relations have the same value under
every model. -/
theorem Model.paragraph_eq_of_freeRel {P : SymmetricMonoidalPresentation.{u}}
    {M : SymMonBicat.{w, v, u₁}} (φ : P.Model M) {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} {p q : Paragraph P.gen₂ f g} (h : P.freeRel p q) :
    φ.paragraph p = φ.paragraph q :=
  (P.freeRel_iff p q).1 h φ.ker φ.isAdmissible_ker fun _ _ _ _ _ _ => φ.ker_of_rel

/-- Under a model satisfying the criterion two paragraphs have the same value exactly when the
closure of the generating relations, the finest admissible congruence containing them, relates
them. -/
theorem IsBiequivalence.paragraph_eq_iff_freeRel {P : SymmetricMonoidalPresentation.{u}}
    {M : SymMonBicat.{w, v, u₁}} {φ : P.Model M} (h : φ.IsBiequivalence)
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p q : Paragraph P.gen₂ f g) : φ.paragraph p = φ.paragraph q ↔ P.freeRel p q :=
  ⟨fun e => (P.tautModel_paragraph_eq_iff _ _ p q).1 ((h.2.2.2 p q).1 e P.freeQuotient P.freeModel),
    fun e => Model.paragraph_eq_of_freeRel φ e⟩

/-- Under a model satisfying the criterion the 2-morphisms of `F(G, R)` between two binary
sentences, the classes of paragraphs under the closure of the relations, correspond one to one
to the 2-morphisms between the values of the sentences. -/
theorem IsBiequivalence.bijective_class {P : SymmetricMonoidalPresentation.{u}}
    {M : SymMonBicat.{w, v, u₁}} {φ : P.Model M} (h : φ.IsBiequivalence)
    {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b) :
    Function.Bijective (Quot.lift (fun p : Paragraph P.gen₂ f g => φ.paragraph p)
      (fun _ _ e => Model.paragraph_eq_of_freeRel φ e) : Hom₂ P.freeRel f g → _) := by
  refine ⟨?_, fun θ => ?_⟩
  · rintro ⟨p⟩ ⟨q⟩ e
    exact Quot.sound ((IsBiequivalence.paragraph_eq_iff_freeRel h p q).1 e)
  · obtain ⟨p, hp⟩ := h.2.2.1 f g θ
    exact ⟨Quot.mk _ p, hp⟩

end CategoryTheory.Bicategory.FreeSymmetricBiequivalenceSanity
