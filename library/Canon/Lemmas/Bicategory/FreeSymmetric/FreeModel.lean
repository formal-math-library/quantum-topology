/-
Free symmetric monoidal bicategories as bicategories of classes of paragraphs, and the model of
a presentation in a bicategory free on it.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free
import Canon.Lemmas.Bicategory.FreeSymmetric.KernelAdmissible
import Canon.Lemmas.Bicategory.FreeSymmetric.Syntactic
import Canon.Lemmas.Bicategory.FreeSymmetric.Tautological

/-!
# Models in free symmetric monoidal bicategories

* `SymmetricMonoidalPresentation.isSyntactic_quotient`,
  `SymmetricMonoidalPresentation.isFree_quotient`: when a bicategory of classes of paragraphs
  satisfies the relations, and when it is free.
* `SymmetricMonoidalPresentation.IsFree.exists_values_model`,
  `SymmetricMonoidalPresentation.IsFree.exists_values`,
  `SymmetricMonoidalPresentation.IsFree.exists_model`: a bicategory free on `P` has a model of `P`
  under which the words, the sentences and the classes of paragraphs are its cells, and which
  equates no more paragraphs than all models do.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymmetricMonoidalPresentation

open SymmetricMonoidalComputad

/-- Paragraphs with the same class in `F(G)/R` have the same value under every model of the
presentation, in symmetric monoidal bicategories of any size. -/
theorem Model.eq_of_freeRel {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}}
    (φ : P.Model N) {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {p q : Paragraph P.gen₂ f g} (h : P.freeRel p q) : φ.paragraph p = φ.paragraph q :=
  (P.freeRel_iff p q).1 h φ.ker φ.isAdmissible_ker fun _ _ _ _ _ _ => φ.ker_of_rel

variable (P : SymmetricMonoidalPresentation.{u}) {r : ParRel P.toSymmetricMonoidalComputad}

/-- The classes of paragraphs under an admissible congruence containing the relations form a
symmetric monoidal bicategory in which the relations hold. -/
theorem isSyntactic_quotient (h : IsAdmissible r)
    (hrel : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
      (p q : Paragraph P.gen₂ f g), P.rel p q → r p q) : P.IsSyntactic (quotient r h) r :=
  ⟨P.tautModel h hrel, tautIdInv h, tautIdInvIso h, evalWord_taut_bijective h,
    evalSentence_taut_bijective h, fun f g η =>
      (evalParagraph_taut_surjective h f g η).imp fun p hp =>
        ((quotient r h).evalParagraphWith_eq_conj (tautObj h) (tautIdInv h) (tautIdInvIso h)
          (tautHom h) (tautHom₂ h) p).symm.trans hp,
    fun p q => ((cancel_epi _).trans (cancel_mono _)).trans
      (P.tautModel_paragraph_eq_iff h hrel p q)⟩

/-- A bicategory of classes of paragraphs under an admissible congruence containing the
relations is free on the presentation as soon as related paragraphs have equal values in all
models. -/
theorem isFree_quotient (h : IsAdmissible r)
    (hrel : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
      (p q : Paragraph P.gen₂ f g), P.rel p q → r p q)
    (hr : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (p q : Paragraph P.gen₂ f g), r p q →
        ∀ (N : SymMonBicat.{u, u, u}) (φ : P.Model N), φ.paragraph p = φ.paragraph q) :
    P.IsFree (quotient r h) :=
  ⟨r, P.isSyntactic_quotient h hrel, fun N _ ⟨φ, _, _, _, _, _, e⟩ _ _ _ _ p q hpq =>
    (e p q).1 (congrArg (fun x => _ ≫ x ≫ _) (hr p q hpq N φ))⟩

variable {P} {F : SymMonBicat.{u, u, u}}

/-- A symmetric monoidal bicategory free on `P` has a model `κ` of `P` and, as values of the formal
inverses of the identity symbols, 1-cells `j u` isomorphic to the identities, under which its
objects are the words, its 1-morphisms the sentences and its 2-morphisms the classes of
paragraphs, two of which are equal exactly when they have the same value in every model. -/
theorem IsFree.exists_values_model (h : P.IsFree F) :
    ∃ (κ : P.Model F) (j : ∀ a : FreeMonoidalCategory P.gen₀, κ.word a ⟶ κ.word a)
      (θ : ∀ a : FreeMonoidalCategory P.gen₀, 𝟙 (κ.word a) ≅ j a),
      Function.Bijective κ.word ∧
      (∀ a b : FreeMonoidalCategory P.gen₀,
        Function.Bijective fun f : BinarySentence P.gen₁ a b =>
          F.evalSentenceWith κ.obj j κ.hom f) ∧
      (∀ {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b),
        Function.Surjective fun p : Paragraph P.gen₂ f g => κ.paragraphWith j θ p) ∧
      ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
        (p q : Paragraph P.gen₂ f g), κ.paragraph p = κ.paragraph q ↔
          ∀ (N : SymMonBicat.{u, u, u}) (φ : P.Model N), φ.paragraph p = φ.paragraph q := by
  obtain ⟨r, ⟨κ, j, θ, h₀, h₁, h₂, h₃⟩, hr⟩ := h
  exact ⟨κ, j, θ, h₀, h₁, h₂, fun p q => ⟨fun e N φ => φ.eq_of_freeRel (hr _ _
    (P.isSyntactic_quotient P.isAdmissible_freeRel fun _ _ _ _ _ _ => P.freeRel_of_rel) p q
      ((h₃ p q).1 (congrArg (fun x => _ ≫ x ≫ _) e))), fun e => e F κ⟩⟩

/-- A symmetric monoidal bicategory free on `P` has a model of `P` under which the objects are
the binary words, every 1-morphism is isomorphic to the value of a binary sentence, every
2-morphism is the value of a paragraph and two paragraphs have the same value exactly when they
have the same value in every model. -/
theorem IsFree.exists_model (h : P.IsFree F) :
    ∃ κ : P.Model F,
      Function.Bijective κ.word ∧
      (∀ (a b : FreeMonoidalCategory P.gen₀) (g : κ.word a ⟶ κ.word b),
        ∃ f : BinarySentence P.gen₁ a b, Nonempty (κ.sentence f ≅ g)) ∧
      (∀ {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b),
        Function.Surjective fun p : Paragraph P.gen₂ f g => κ.paragraph p) ∧
      ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
        (p q : Paragraph P.gen₂ f g),
        κ.paragraph p = κ.paragraph q ↔
          ∀ (N : SymMonBicat.{u, u, u}) (φ : P.Model N), φ.paragraph p = φ.paragraph q := by
  obtain ⟨κ, j, θ, h₀, h₁, h₂, h₃⟩ := h.exists_values_model
  refine ⟨κ, h₀, fun a b g => ?_, fun {a b} f g η => ?_, h₃⟩
  · obtain ⟨f, rfl⟩ := (h₁ a b).2 g
    exact ⟨f, ⟨(F.idInvComparison κ.obj j θ κ.hom f).symm⟩⟩
  · exact (h₂ f g ((F.idInvComparison κ.obj j θ κ.hom f).hom ≫ η ≫
      (F.idInvComparison κ.obj j θ κ.hom g).inv)).imp
        fun p hp => (cancel_mono _).1 ((cancel_epi _).1 hp)

/-- A symmetric monoidal bicategory free on `P` has values of the generators and of the formal
inverses of the identity symbols under which the objects are the binary words, the 1-morphisms
the binary sentences and the 2-morphisms the classes of paragraphs, evaluated step by step. -/
theorem IsFree.exists_values (h : P.IsFree F) :
    ∃ (o : P.gen₀ → F.carrier)
      (j : ∀ a : FreeMonoidalCategory P.gen₀, F.evalWord o a ⟶ F.evalWord o a)
      (θ : ∀ a : FreeMonoidalCategory P.gen₀, 𝟙 (F.evalWord o a) ≅ j a)
      (m : ∀ {a b : FreeMonoidalCategory P.gen₀},
        P.gen₁ a b → (F.evalWord o a ⟶ F.evalWord o b))
      (t : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}, P.gen₂ f g →
        (F.evalSentenceWith o j m f ⟶ F.evalSentenceWith o j m g)),
      Function.Bijective (F.evalWord o) ∧
      (∀ a b : FreeMonoidalCategory P.gen₀,
        Function.Bijective fun f : BinarySentence P.gen₁ a b => F.evalSentenceWith o j m f) ∧
      (∀ {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b),
        Function.Surjective fun p : Paragraph P.gen₂ f g => F.evalParagraphWith o j θ m t p) ∧
      ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
        (p q : Paragraph P.gen₂ f g),
        F.evalParagraphWith o j θ m t p = F.evalParagraphWith o j θ m t q ↔
          ∀ (N : SymMonBicat.{u, u, u}) (φ : P.Model N), φ.paragraph p = φ.paragraph q := by
  obtain ⟨κ, j, θ, h₀, h₁, h₂, h₃⟩ := h.exists_values_model
  let t : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}, P.gen₂ f g →
      (F.evalSentenceWith κ.obj j κ.hom f ⟶ F.evalSentenceWith κ.obj j κ.hom g) :=
    fun e => (F.idInvComparison κ.obj j θ κ.hom _).hom ≫ κ.hom₂ e ≫
      (F.idInvComparison κ.obj j θ κ.hom _).inv
  have ht : @SymMonBicat.canonicalValue F _ κ.obj j θ _ κ.hom _ t = @κ.hom₂ := by
    funext a b f g e
    simp [SymMonBicat.canonicalValue, t]
  have key : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (p : Paragraph P.gen₂ f g),
      F.evalParagraphWith κ.obj j θ κ.hom t p = κ.paragraphWith j θ p := fun p => by
    rw [F.evalParagraphWith_eq_conj κ.obj j θ κ.hom t p, ht]
    rfl
  refine ⟨κ.obj, j, θ, κ.hom, t, h₀, h₁, fun f g η => ?_, fun p q => ?_⟩
  · exact (h₂ f g η).imp fun p hp => (key p).trans hp
  · rw [key, key]
    exact ((cancel_epi _).trans (cancel_mono _)).trans (h₃ p q)

end CategoryTheory.Bicategory.SymmetricMonoidalPresentation
