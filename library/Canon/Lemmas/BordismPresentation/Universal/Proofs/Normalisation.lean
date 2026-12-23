/-
Normalised values under a homomorphism that carries one model to another.
-/
import Canon.Lemmas.BordismPresentation.CarriesComposites
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Normal
import Canon.Lemmas.Bicategory.FreeSymmetric.RoundTrip
import Canon.Lemmas.BordismPresentation.Universal.Carries

/-!
# Carried models and normalisation

The normalised value of a sentence is the value of a sentence, and the comparison with the value
is the value of a paragraph, the same in all models. So a homomorphism that carries a model to
another carries normalised values to normalised values.

* `BordismPresentation.Universal.exists_normalisation`: the sentence and the paragraph.
* `BordismPresentation.Universal.map_normHom`, `map₂_normCell`: normalised
  values of sentences and paragraphs are carried.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal

section Generic

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]

/-- A pseudofunctor takes 1-cells equal along equalities of their ends to such. -/
theorem map_heq_of_heq (Z : B ⥤ᵖ C) {x x' y y' : B} (hx : x = x') (hy : y = y') {f : x ⟶ y}
    {f' : x' ⟶ y'} (hf : HEq f f') : HEq (Z.map f) (Z.map f') := by
  subst hx hy hf
  rfl

/-- A pseudofunctor takes 2-cells equal along equalities of their boundaries to such. -/
theorem map₂_heq_of_heq (Z : B ⥤ᵖ C) {x x' y y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (hf : HEq f f') (hg : HEq g g') {η : f ⟶ g} {η' : f' ⟶ g'}
    (h : HEq η η') : HEq (Z.map₂ η) (Z.map₂ η') := by
  subst hx hy hf hg h
  rfl

/-- Composites of 2-cells equal along equalities of their boundaries are equal along them. -/
theorem comp_heq {x x' y y' : B} (hx : x = x') (hy : y = y') {f g h : x ⟶ y}
    {f' g' h' : x' ⟶ y'} (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') {η : f ⟶ g} {θ : g ⟶ h}
    {η' : f' ⟶ g'} {θ' : g' ⟶ h'} (e : HEq η η') (e' : HEq θ θ') :
    HEq (η ≫ θ) (η' ≫ θ') := by
  subst hx hy hf hg hh e e'
  rfl

/-- Inverses of isomorphisms equal along equalities of their boundaries are equal along them. -/
theorem iso_inv_heq {x x' y y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (hf : HEq f f') (hg : HEq g g') {e : f ≅ g} {e' : f' ≅ g'}
    (h : HEq e.hom e'.hom) : HEq e.inv e'.inv := by
  subst hx hy hf hg
  rw [show e = e' from Iso.ext (eq_of_heq h)]

end Generic

section Values

variable {N : SymMonBicat.{w₁, v₁, u₁}} {Q : SymmetricMonoidalPresentation.{u}} {ψ : Q.Model N}

/-- The sentence `f'` has the normalised value of `f` under `ψ`, and the paragraph `p` has the
comparison as its value. -/
def HasNormalValue (ψ : Q.Model N) {a b : FreeMonoidalCategory Q.gen₀}
    {f f' : BinarySentence Q.gen₁ a b} (p : Paragraph Q.gen₂ f f') : Prop :=
  N.normHom ψ.obj ψ.hom f = ψ.sentence f' ∧
    HEq (ψ.paragraph p) (N.normIso ψ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) ψ.hom f).hom

/-- A symbol with normalised value its value keeps itself. -/
theorem hasNormalValue_refl {a b : FreeMonoidalCategory Q.gen₀} {f : BinarySentence Q.gen₁ a b}
    (h : N.normHom ψ.obj ψ.hom f = ψ.sentence f)
    (e : HEq (N.normIso ψ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) ψ.hom f).hom
      (𝟙 (ψ.sentence f))) :
    HasNormalValue ψ (.single (.word (.sym (.id f))) : Paragraph Q.gen₂ f f) :=
  ⟨h, e.symm⟩

/-- The comparison at the formal inverse of an identity. -/
theorem hasNormalValue_idInv (a : FreeMonoidalCategory Q.gen₀) :
    HasNormalValue ψ ((Paragraph.single (.word (.symInv (.unit (.id a))))).append
      (.single (.word (.symInv (.rightUnitComp (.word (.symInv (.id a))))))) :
        Paragraph Q.gen₂ (.word (.symInv (.id a))) (.word (.sym (.id a)))) := by
  refine ⟨rfl, heq_of_eq ((N.evalParagraph_append ψ.obj ψ.hom ψ.hom₂ _ _).trans ?_)⟩
  exact (λ_ (𝟙 (ψ.word a))).inv_hom_id_assoc _

/-- The comparison at the formal inverse of a braiding. -/
theorem hasNormalValue_braidInv (a b : FreeMonoidalCategory Q.gen₀) :
    HasNormalValue ψ
      ((Paragraph.single (.word (.sym (.leftUnitComp (.word (.sym (.braid b a))))))).append
      ((Paragraph.single (.hcomp (.single (.word (.symInv (.unit (.braid a b)))))
          (.single (.word (.sym (.id (.word (.sym (.braid b a))))))))).append
      ((Paragraph.single (.word (.symInv (.assocComp (.word (.symInv (.braid a b)))
          (.word (.sym (.braid a b))) (.word (.sym (.braid b a))))))).append
      ((Paragraph.single (.hcomp (.single (.word (.sym (.id (.word (.symInv (.braid a b)))))))
          (.single (.word (.sym (.syllepsis b a)))))).append
      (.single (.word (.symInv (.rightUnitComp (.word (.symInv (.braid a b)))))))))) :
        Paragraph Q.gen₂ (.word (.symInv (.braid a b))) (.word (.sym (.braid b a)))) := by
  refine ⟨rfl, heq_of_eq ?_⟩
  refine Eq.trans ?_ (congrArg Iso.inv (N.isoOfRightInverse_fullTwistIso (ψ.word b) (ψ.word a)))
  simp only [SymMonBicat.evalParagraph_append, SymmetricMonoidalPresentation.Model.paragraph]
  change (((_ ≫ (_ ▷ _ ≫ _ ◁ 𝟙 _)) ≫ _) ≫ (𝟙 _ ▷ _ ≫ _)) ≫ _ = _
  rw [Bicategory.whiskerLeft_id, id_whiskerRight]
  erw [Category.comp_id, Category.id_comp]
  rfl

/-- Comparisons at composites. -/
theorem HasNormalValue.comp {a b d : FreeMonoidalCategory Q.gen₀}
    {f f' : BinarySentence Q.gen₁ b d} {g g' : BinarySentence Q.gen₁ a b}
    {p : Paragraph Q.gen₂ f f'} {q : Paragraph Q.gen₂ g g'} (hp : HasNormalValue ψ p)
    (hq : HasNormalValue ψ q) :
    HasNormalValue ψ (Paragraph.single (.hcomp p q) :
      Paragraph Q.gen₂ (f.comp g) (f'.comp g')) := by
  obtain ⟨e, h⟩ := hp
  obtain ⟨e', h'⟩ := hq
  refine ⟨congrArg₂ (fun r s => r ≫ s) e' e, ?_⟩
  have key : ∀ {x y z : N.carrier} {r r₀ r₁ : x ⟶ y} {s s₀ s₁ : y ⟶ z}, r₀ = r₁ → s₀ = s₁ →
      ∀ {η : r ⟶ r₁} {θ : s ⟶ s₁} {η₀ : r ⟶ r₀} {θ₀ : s ⟶ s₀}, HEq η η₀ → HEq θ θ₀ →
      HEq (η ▷ s ≫ r₁ ◁ θ) (η₀ ▷ s ≫ r₀ ◁ θ₀) := by
    intro x y z r r₀ r₁ s s₀ s₁ hr hs η θ η₀ θ₀ hη hθ
    subst hr hs hη hθ
    rfl
  exact key e' e h' h

/-- Comparisons at tensor products. -/
theorem HasNormalValue.tensor {a b a' b' : FreeMonoidalCategory Q.gen₀}
    {f f' : BinarySentence Q.gen₁ a b} {g g' : BinarySentence Q.gen₁ a' b'}
    {p : Paragraph Q.gen₂ f f'} {q : Paragraph Q.gen₂ g g'} (hp : HasNormalValue ψ p)
    (hq : HasNormalValue ψ q) :
    HasNormalValue ψ (Paragraph.single (.tensor p q) :
      Paragraph Q.gen₂ (f.tensor g) (f'.tensor g')) := by
  obtain ⟨e, h⟩ := hp
  obtain ⟨e', h'⟩ := hq
  refine ⟨congrArg₂ N.monoidal.tensorHom e e', ?_⟩
  have key : ∀ {x y x' y' : N.carrier} {r r₀ r₁ : x ⟶ y} {s s₀ s₁ : x' ⟶ y'}, r₀ = r₁ →
      s₀ = s₁ → ∀ {η : r ⟶ r₁} {θ : s ⟶ s₁} {η₀ : r ⟶ r₀} {θ₀ : s ⟶ s₀}, HEq η η₀ →
      HEq θ θ₀ → HEq (tensorMap₂ N.monoidal.tensor η θ) (tensorMap₂ N.monoidal.tensor η₀ θ₀) := by
    intro x y x' y' r r₀ r₁ s s₀ s₁ hr hs η θ η₀ θ₀ hη hθ
    subst hr hs hη hθ
    rfl
  exact key e e' h h'

end Values

variable {Q : SymmetricMonoidalPresentation.{u}} {M : SymMonBicat.{w₁, v₁, u₁}}
  {N : SymMonBicat.{w₂, v₂, u₂}}

/-- For every sentence, one sentence and one paragraph give the normalised value and the
comparison in two models. -/
theorem exists_normalisation (κ : Q.Model M) (φ : Q.Model N) :
    ∀ {a b : FreeMonoidalCategory Q.gen₀} (f : BinarySentence Q.gen₁ a b),
      ∃ (f' : BinarySentence Q.gen₁ a b) (p : Paragraph Q.gen₂ f f'),
        HasNormalValue κ p ∧ HasNormalValue φ p
  | _, _, .word (.gen _) =>
    ⟨_, _, hasNormalValue_refl rfl HEq.rfl, hasNormalValue_refl rfl HEq.rfl⟩
  | _, _, .word (.sym _) =>
    ⟨_, _, hasNormalValue_refl rfl HEq.rfl, hasNormalValue_refl rfl HEq.rfl⟩
  | _, _, .word (.symInv (.id a)) => ⟨_, _, hasNormalValue_idInv a, hasNormalValue_idInv a⟩
  | _, _, .word (.symInv (.assoc _ _ _)) =>
    ⟨_, _, hasNormalValue_refl rfl HEq.rfl, hasNormalValue_refl rfl HEq.rfl⟩
  | _, _, .word (.symInv (.leftUnitor _)) =>
    ⟨_, _, hasNormalValue_refl rfl HEq.rfl, hasNormalValue_refl rfl HEq.rfl⟩
  | _, _, .word (.symInv (.rightUnitor _)) =>
    ⟨_, _, hasNormalValue_refl rfl HEq.rfl, hasNormalValue_refl rfl HEq.rfl⟩
  | _, _, .word (.symInv (.braid a b)) =>
    ⟨_, _, hasNormalValue_braidInv a b, hasNormalValue_braidInv a b⟩
  | _, _, .comp f g => by
    obtain ⟨_, _, hf, hf'⟩ := exists_normalisation κ φ f
    obtain ⟨_, _, hg, hg'⟩ := exists_normalisation κ φ g
    exact ⟨_, _, hf.comp hg, hf'.comp hg'⟩
  | _, _, .tensor f g => by
    obtain ⟨_, _, hf, hf'⟩ := exists_normalisation κ φ f
    obtain ⟨_, _, hg, hg'⟩ := exists_normalisation κ φ g
    exact ⟨_, _, hf.tensor hg, hf'.tensor hg'⟩

variable {κ : Q.Model M} {φ : Q.Model N} {Z : SymmetricMonoidalHomomorphism M N}

/-- Normalised values of sentences are carried. -/
theorem map_normHom (h : CarriesComposites Z κ φ) {a b : FreeMonoidalCategory Q.gen₀}
    (f : BinarySentence Q.gen₁ a b) :
    HEq (Z.map (M.normHom κ.obj κ.hom f)) (N.normHom φ.obj φ.hom f) := by
  obtain ⟨f', p, ⟨e, -⟩, ⟨e', -⟩⟩ := exists_normalisation κ φ f
  rw [e, e']
  exact h.sentence f'

/-- Normalised values of paragraphs are carried. -/
theorem map₂_normCell (h : CarriesComposites Z κ φ) {a b : FreeMonoidalCategory Q.gen₀}
    {f g : BinarySentence Q.gen₁ a b} (p : Paragraph Q.gen₂ f g) :
    HEq (Z.map₂ (M.normCell κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) κ.hom (κ.paragraph p)))
      (N.normCell φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom (φ.paragraph p)) := by
  have hn : ∀ s : BinarySentence Q.gen₁ a b,
      HEq (Z.map₂ (M.normIso κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) κ.hom s).hom)
        (N.normIso φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom s).hom := fun s => by
    obtain ⟨s', q, ⟨e, he⟩, ⟨e', he'⟩⟩ := exists_normalisation κ φ s
    exact ((map₂_heq_of_heq Z.toPseudofunctor rfl rfl HEq.rfl (heq_of_eq e) he.symm).trans
      (h.paragraph q)).trans he'
  have hs : ∀ s : BinarySentence Q.gen₁ a b,
      HEq (Z.map₂ (M.normIso κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) κ.hom s).inv)
        (N.normIso φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom s).inv := fun s =>
    iso_inv_heq (h.word a) (h.word b) (h.sentence s) (map_normHom h s)
      (e := Z.toPseudofunctor.map₂Iso _) (hn s)
  simp only [SymMonBicat.normCell, Z.map₂_comp]
  exact comp_heq (h.word a) (h.word b) (map_normHom h f) (h.sentence f)
    (map_normHom h g) (hs f)
      (comp_heq (h.word a) (h.word b) (h.sentence f) (h.sentence g)
        (map_normHom h g) (h.paragraph p) (hn g))

end BordismPresentation.Universal
