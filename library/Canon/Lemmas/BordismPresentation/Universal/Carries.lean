/-
The homomorphism given by a model carries a generating model of the free bicategory to it.
-/
import Canon.Lemmas.BordismPresentation.CarriesComposites
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Biequivalence
import Canon.Lemmas.BordismPresentation.Universal.Homomorphism
import Canon.Lemmas.BordismPresentation.Universal.Strict

/-!
# Homomorphisms out of a free bicategory with given values on generators

A bicategory free on a presentation `P` has coordinates, in which the formal inverse of an
identity symbol is a 1-cell of its own, and a model, in which it is the identity. The homomorphism
given by a model `φ` does not distinguish the two: it takes the comparison of the two values of a
sentence to an identity. So it carries the model of the free bicategory to `φ` on the nose.

* `BordismPresentation.Universal.Coordinates.ofModel`: the coordinates given by a model and
  values of the formal inverses of identity symbols.
* `BordismPresentation.Universal.Coordinates.carriesTo_ofModel`: their homomorphism carries that
  model to the given one.
* `BordismPresentation.Universal.exists_model_homomorphism_carriesTo`: a biequivalence model of
  a free bicategory and a symmetric monoidal homomorphism carrying it to a given model.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal

section Transport

variable {B : Type*} [Bicategory B]

/-- Whiskerings of isomorphisms followed by equalities, combined. -/
theorem whiskerIso_trans_eqToIso {x y z : B} {p p₁ p' : x ⟶ y} {q q₁ q' : y ⟶ z} (α : p ≅ p₁)
    (β : q ≅ q₁) (h : p₁ = p') (k : q₁ = q') :
    whiskerRightIso (α ≪≫ eqToIso h) q ≪≫ whiskerLeftIso p' (β ≪≫ eqToIso k) =
      (whiskerRightIso α q ≪≫ whiskerLeftIso p₁ β) ≪≫
        eqToIso (congrArg₂ (fun r s => r ≫ s) h k) := by
  subst h k
  exact Iso.ext (by simp)

/-- Whiskerings of equalities, combined. -/
theorem whiskerIso_eqToIso {x y z : B} {p p' : x ⟶ y} {q q' : y ⟶ z} (h : p = p') (k : q = q') :
    whiskerRightIso (eqToIso h) q ≪≫ whiskerLeftIso p' (eqToIso k) =
      eqToIso (congrArg₂ (fun r s => r ≫ s) h k) := by
  subst h k
  exact Iso.ext (by simp)

/-- Tensor products of isomorphisms followed by equalities, combined. -/
theorem tensorHomIso_trans_eqToIso (T : TensorAssociator B) {x x' y y' : B} {p p₁ p' : x ⟶ x'}
    {q q₁ q' : y ⟶ y'} (α : p ≅ p₁) (β : q ≅ q₁) (h : p₁ = p') (k : q₁ = q') :
    T.tensorHomIso (α ≪≫ eqToIso h) (β ≪≫ eqToIso k) =
      T.tensorHomIso α β ≪≫ eqToIso (congrArg₂ T.tensorHom h k) := by
  subst h k
  simp

/-- Tensor products of equalities, combined. -/
theorem tensorHomIso_eqToIso (T : TensorAssociator B) {x x' y y' : B} {p p' : x ⟶ x'}
    {q q' : y ⟶ y'} (h : p = p') (k : q = q') :
    T.tensorHomIso (eqToIso h) (eqToIso k) = eqToIso (congrArg₂ T.tensorHom h k) := by
  subst h k
  exact Iso.ext (T.tensor.map₂_id _)

/-- A pseudofunctor takes 2-cells equal along equalities of their ends to such. -/
theorem map₂_heq {C : Type*} [Bicategory C] (Z : B ⥤ᵖ C) {x y : B} {f f' g g' : x ⟶ y}
    (hf : f = f') (hg : g = g') {η : f ⟶ g} {η' : f' ⟶ g'} (h : HEq η η') :
    HEq (Z.map₂ η) (Z.map₂ η') := by
  subst hf hg
  rw [eq_of_heq h]

/-- A 2-cell between equalities of its ends is that 2-cell. -/
theorem eqToHom_conj_heq {C : Type*} [Category C] {X X' Y Y' : C} (h : X' = X) (k : Y = Y')
    (η : X ⟶ Y) : HEq (eqToHom h ≫ η ≫ eqToHom k) η := by
  subst h k
  simp

end Transport

namespace Coordinates

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}
  {c : Coordinates P F} {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}

/-- A sentence with the formal inverses of identity symbols read as identities is a sentence with
the same value under every model, and the comparison of the two values corresponds to the
identity. -/
theorem exists_correspondsIso_idInvComparison : ∀ {a b : FreeMonoidalCategory P.gen₀}
    (f : BinarySentence P.gen₁ a b),
    ∃ (f' : BinarySentence P.gen₁ a b) (hf : F.evalSentence c.obj c.hom f = c.sentence f')
      (e : φ.sentence f = φ.sentence f'),
      c.CorrespondsIso φ (F.idInvComparison c.obj c.idInv c.idInvIso c.hom f ≪≫ eqToIso hf)
        (eqToIso e)
  | _, _, .word (.gen x) =>
    ⟨.word (.gen x), rfl, rfl, (congrArg₂ (c.CorrespondsIso φ) (Iso.trans_refl _) rfl).mpr
      (c.correspondsIso_refl φ (.word (.gen x)))⟩
  | _, _, .word (.sym x) =>
    ⟨.word (.sym x), rfl, rfl, (congrArg₂ (c.CorrespondsIso φ) (Iso.trans_refl _) rfl).mpr
      (c.correspondsIso_refl φ (.word (.sym x)))⟩
  | _, _, .word (.symInv (.id a)) => by
    refine ⟨idSentence a, rfl, rfl, (congrArg₂ (c.CorrespondsIso φ) ?_ ?_).mpr
      ((c.correspondsIso_sym φ (.unit (.id a))).trans
        (c.correspondsIso_sym φ (.rightUnitComp (invSentence (.id a))))).symm⟩
    · refine Iso.ext (Eq.trans (?_ : _ = (c.idInvIso a).inv) ?_)
      · exact Category.comp_id _
      · exact ((λ_ (c.idInv a)).inv_hom_id_assoc _).symm
    · exact Iso.ext ((λ_ (𝟙 (φ.word a))).inv_hom_id_assoc _).symm
  | _, _, .word (.symInv (.assoc a b d)) =>
    ⟨invSentence (.assoc a b d), rfl, rfl, (congrArg₂ (c.CorrespondsIso φ) (Iso.trans_refl _)
      rfl).mpr (c.correspondsIso_refl φ (invSentence (.assoc a b d)))⟩
  | _, _, .word (.symInv (.leftUnitor a)) =>
    ⟨invSentence (.leftUnitor a), rfl, rfl, (congrArg₂ (c.CorrespondsIso φ) (Iso.trans_refl _)
      rfl).mpr (c.correspondsIso_refl φ (invSentence (.leftUnitor a)))⟩
  | _, _, .word (.symInv (.rightUnitor a)) =>
    ⟨invSentence (.rightUnitor a), rfl, rfl, (congrArg₂ (c.CorrespondsIso φ) (Iso.trans_refl _)
      rfl).mpr (c.correspondsIso_refl φ (invSentence (.rightUnitor a)))⟩
  | _, _, .word (.symInv (.braid a b)) =>
    ⟨invSentence (.braid a b), rfl, rfl, (congrArg₂ (c.CorrespondsIso φ) (Iso.trans_refl _)
      rfl).mpr (c.correspondsIso_refl φ (invSentence (.braid a b)))⟩
  | _, _, .comp f g => by
    obtain ⟨f', hf, ef, h⟩ := exists_correspondsIso_idInvComparison f
    obtain ⟨g', hg, eg, k⟩ := exists_correspondsIso_idInvComparison g
    refine ⟨f'.comp g', congrArg₂ (fun r s => r ≫ s) hg hf,
      congrArg₂ (fun r s => r ≫ s) eg ef, ?_⟩
    have H := (k.whiskerRight f).trans (h.whiskerLeft g')
    exact (congrArg₂ (c.CorrespondsIso φ) (whiskerIso_trans_eqToIso _ _ hg hf).symm
      (whiskerIso_eqToIso eg ef).symm).mpr H
  | _, _, .tensor f g => by
    obtain ⟨f', hf, ef, h⟩ := exists_correspondsIso_idInvComparison f
    obtain ⟨g', hg, eg, k⟩ := exists_correspondsIso_idInvComparison g
    refine ⟨f'.tensor g', congrArg₂ F.monoidal.tensorHom hf hg,
      congrArg₂ N.monoidal.tensorHom ef eg, ?_⟩
    have H := h.tensor k
    exact (congrArg₂ (c.CorrespondsIso φ) (tensorHomIso_trans_eqToIso _ _ _ hf hg).symm
      (tensorHomIso_eqToIso _ ef eg).symm).mpr H

section OfModel

variable (κ : P.Model F) (j : ∀ a : FreeMonoidalCategory P.gen₀, κ.word a ⟶ κ.word a)
  (θ : ∀ a : FreeMonoidalCategory P.gen₀, 𝟙 (κ.word a) ≅ j a)

/-- The values of the generating 2-morphisms of a model between sentences in which the formal
inverses of identity symbols have their own values. -/
def conjugatedValue {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (e : P.gen₂ f g) :
    F.evalSentenceWith κ.obj j κ.hom f ⟶ F.evalSentenceWith κ.obj j κ.hom g :=
  (F.idInvComparison κ.obj j θ κ.hom f).hom ≫ κ.hom₂ e ≫
    (F.idInvComparison κ.obj j θ κ.hom g).inv

/-- These values give every paragraph its value under the model, conjugated. -/
theorem evalParagraphWith_conjugatedValue {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (p : Paragraph P.gen₂ f g) :
    F.evalParagraphWith κ.obj j θ κ.hom (fun e => conjugatedValue κ j θ e) p =
      (F.idInvComparison κ.obj j θ κ.hom f).hom ≫ κ.paragraph p ≫
        (F.idInvComparison κ.obj j θ κ.hom g).inv := by
  have ht : @SymMonBicat.canonicalValue F _ κ.obj j θ _ κ.hom _
      (fun e => conjugatedValue κ j θ e) = @κ.hom₂ := by
    funext a b f g e
    simp [SymMonBicat.canonicalValue, conjugatedValue]
  rw [F.evalParagraphWith_eq_conj κ.obj j θ κ.hom (fun e => conjugatedValue κ j θ e) p, ht]

variable (h₀ : Function.Bijective κ.word)
  (h₁ : ∀ a b : FreeMonoidalCategory P.gen₀,
    Function.Bijective fun f : BinarySentence P.gen₁ a b => F.evalSentenceWith κ.obj j κ.hom f)
  (h₂ : ∀ {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b),
    Function.Surjective fun p : Paragraph P.gen₂ f g =>
      (F.idInvComparison κ.obj j θ κ.hom f).hom ≫ κ.paragraph p ≫
        (F.idInvComparison κ.obj j θ κ.hom g).inv)
  (h₃ : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p q : Paragraph P.gen₂ f g), κ.paragraph p = κ.paragraph q →
      ∀ (M : SymMonBicat.{u, u, u}) (ψ : P.Model M), ψ.paragraph p = ψ.paragraph q)

/-- The coordinates given by a model of a presentation and values of the formal inverses of
identity symbols under which words, sentences and classes of paragraphs are the cells. -/
@[reducible]
def ofModel (L : ∀ x : F.carrier, { a // κ.word a = x })
    (S : ∀ {x y : F.carrier} (g : x ⟶ y), { f : BinarySentence P.gen₁ (L x).1 (L y).1 //
      HEq (F.evalSentenceWith κ.obj j κ.hom f) g }) : Coordinates P F where
  wordLift := L
  sentenceLift := S
  obj := κ.obj
  idInv := j
  idInvIso := θ
  hom := κ.hom
  hom₂ e := conjugatedValue κ j θ e
  word_bijective := h₀
  sentence_bijective := h₁
  paragraph_surjective f g η :=
    (h₂ f g η).imp fun p hp => (evalParagraphWith_conjugatedValue κ j θ p).trans hp
  paragraph_eq p q e := h₃ p q ((cancel_mono _).1 ((cancel_epi _).1
    ((evalParagraphWith_conjugatedValue κ j θ p).symm.trans
      (e.trans (evalParagraphWith_conjugatedValue κ j θ q)))))

/-- The homomorphism of these coordinates given by a model `φ` carries the model to `φ`. -/
theorem carriesTo_ofModel (L : ∀ x : F.carrier, { a // κ.word a = x })
    (S : ∀ {x y : F.carrier} (g : x ⟶ y), { f : BinarySentence P.gen₁ (L x).1 (L y).1 //
      HEq (F.evalSentenceWith κ.obj j κ.hom f) g }) (φ : P.Model N) :
    CarriesComposites ((ofModel κ j θ h₀ h₁ h₂ h₃ L S).homomorphism φ) κ φ := by
  refine ⟨(ofModel κ j θ h₀ h₁ h₂ h₃ L S).isStrict_homomorphism φ, fun a => ?_,
    fun {a b} f => ?_, fun {a b f g} p => ?_⟩
  · exact (ofModel κ j θ h₀ h₁ h₂ h₃ L S).homomorphism_obj_word φ a
  · obtain ⟨f', hf, e, -⟩ := exists_correspondsIso_idInvComparison
      (c := ofModel κ j θ h₀ h₁ h₂ h₃ L S) (φ := φ) f
    rw [show κ.sentence f = (ofModel κ j θ h₀ h₁ h₂ h₃ L S).sentence f' from hf]
    exact ((ofModel κ j θ h₀ h₁ h₂ h₃ L S).homomorphism_map_sentence φ f').trans
      (heq_of_eq e.symm)
  · obtain ⟨f', hf, e, hc⟩ := exists_correspondsIso_idInvComparison
      (c := ofModel κ j θ h₀ h₁ h₂ h₃ L S) (φ := φ) f
    obtain ⟨g', hg, e', hd⟩ := exists_correspondsIso_idInvComparison
      (c := ofModel κ j θ h₀ h₁ h₂ h₃ L S) (φ := φ) g
    have hp : (ofModel κ j θ h₀ h₁ h₂ h₃ L S).Corresponds φ
        ((ofModel κ j θ h₀ h₁ h₂ h₃ L S).paragraph p) (φ.paragraph p) := ⟨p, rfl, rfl⟩
    obtain ⟨q, hq, hq'⟩ := hc.2.comp (hp.comp hd.1)
    have hq₀ : (ofModel κ j θ h₀ h₁ h₂ h₃ L S).paragraph q =
        eqToHom hf.symm ≫ κ.paragraph p ≫ eqToHom hg := by
      refine hq.trans ?_
      change (eqToHom hf.symm ≫ (F.idInvComparison κ.obj j θ κ.hom f).inv) ≫
        F.evalParagraphWith κ.obj j θ κ.hom (fun e => conjugatedValue κ j θ e) p ≫
        (F.idInvComparison κ.obj j θ κ.hom g).hom ≫ eqToHom hg = _
      rw [evalParagraphWith_conjugatedValue]
      simp
    refine (map₂_heq ((ofModel κ j θ h₀ h₁ h₂ h₃ L S).homomorphism φ).toPseudofunctor hf hg
      ((eqToHom_conj_heq hf.symm hg (κ.paragraph p)).symm.trans (heq_of_eq hq₀.symm))).trans ?_
    refine ((ofModel κ j θ h₀ h₁ h₂ h₃ L S).homomorphism_map₂_paragraph φ q).trans
      ((heq_of_eq hq').trans ?_)
    exact eqToHom_conj_heq e.symm e' (φ.paragraph p)

end OfModel

end Coordinates

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}}

/-- A model as in the definition of a free bicategory satisfies the biequivalence criterion. -/
theorem isBiequivalence_of_values {F : SymMonBicat.{u, u, u}} (κ : P.Model F)
    (j : ∀ a : FreeMonoidalCategory P.gen₀, κ.word a ⟶ κ.word a)
    (θ : ∀ a : FreeMonoidalCategory P.gen₀, 𝟙 (κ.word a) ≅ j a)
    (h₀ : Function.Bijective κ.word)
    (h₁ : ∀ a b : FreeMonoidalCategory P.gen₀,
      Function.Bijective fun f : BinarySentence P.gen₁ a b => F.evalSentenceWith κ.obj j κ.hom f)
    (h₂ : ∀ {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b),
      Function.Surjective fun p : Paragraph P.gen₂ f g =>
        (F.idInvComparison κ.obj j θ κ.hom f).hom ≫ κ.paragraph p ≫
          (F.idInvComparison κ.obj j θ κ.hom g).inv)
    (h₃ : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (p q : Paragraph P.gen₂ f g), κ.paragraph p = κ.paragraph q ↔
        ∀ (M : SymMonBicat.{u, u, u}) (ψ : P.Model M), ψ.paragraph p = ψ.paragraph q) :
    κ.IsBiequivalence := by
  refine ⟨fun x => ?_, fun a b g => ?_, fun f g η => ?_, h₃⟩
  · obtain ⟨a, rfl⟩ := h₀.2 x
    exact ⟨a, ⟨Bicategory.Equivalence.id _⟩⟩
  · obtain ⟨f, rfl⟩ := (h₁ a b).2 g
    exact ⟨f, ⟨(F.idInvComparison κ.obj j θ κ.hom f).symm⟩⟩
  · exact (h₂ f g ((F.idInvComparison κ.obj j θ κ.hom f).hom ≫ η ≫
      (F.idInvComparison κ.obj j θ κ.hom g).inv)).imp
        fun p hp => (cancel_mono _).1 ((cancel_epi _).1 hp)

/-- A bicategory free on `P` has a model, bijective on objects, whose comparison homomorphism is
a biequivalence and which, for every model `φ` of `P` in a symmetric monoidal bicategory of any
size, some symmetric monoidal homomorphism carries to `φ`; that homomorphism is essentially
surjective on 1-morphisms between images of objects if every 1-morphism between values of words
under `φ` is isomorphic to the value of a sentence. -/
theorem exists_model_homomorphism_carriesTo {F : SymMonBicat.{u, u, u}} (h : P.IsFree F)
    (φ : P.Model N) :
    ∃ (κ : P.Model F) (Z : SymmetricMonoidalHomomorphism F N),
      κ.IsBiequivalence ∧ CarriesComposites Z κ φ ∧ Function.Bijective κ.word ∧
      ((∀ (a b : FreeMonoidalCategory P.gen₀) (g : φ.word a ⟶ φ.word b),
          ∃ f : BinarySentence P.gen₁ a b, Nonempty (φ.sentence f ≅ g)) →
        ∀ (x y : F.carrier) (g : Z.obj x ⟶ Z.obj y), ∃ f : x ⟶ y, Nonempty (Z.map f ≅ g)) := by
  obtain ⟨κ, j, θ, h₀, h₁, h₂, h₃⟩ := h.exists_values_model
  let L := fun x => Classical.indefiniteDescription _ (h₀.2 x)
  let S := fun {x y : F.carrier} (g : x ⟶ y) => Classical.indefiniteDescription _
    (exists_sentence κ.obj j κ.hom h₁ (L x) (L y) g)
  exact ⟨κ, (Coordinates.ofModel κ j θ h₀ h₁ h₂ (fun p q => (h₃ p q).1) L S).homomorphism φ,
    isBiequivalence_of_values κ j θ h₀ h₁ h₂ h₃, Coordinates.carriesTo_ofModel κ j θ h₀ h₁ h₂
      (fun p q => (h₃ p q).1) L S φ, h₀, Coordinates.homomorphism_exists_map_iso _ φ⟩

end BordismPresentation.Universal
