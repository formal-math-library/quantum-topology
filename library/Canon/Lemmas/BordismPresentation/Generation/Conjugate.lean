/-
Conjugation of 2-cells between values of sentences by values of paragraphs.
-/
import Canon.Lemmas.BordismPresentation.Generation.ParagraphIso

/-!
# Conjugate 2-cells

Two 2-cells between values of sentences are paragraph-conjugate when isomorphisms which are
values of paragraphs carry the one to the other.  The one is then the value of a paragraph exactly
when the other is.  Whiskering, tensor products and the naturality of the associator and of the
right unit give conjugate 2-cells.

## Main definitions

* `BordismPresentation.Generation.ParagraphConjugate`: the relation.

## Main results

* `ParagraphConjugate.isParagraphValue`: conjugate 2-cells are values of paragraphs together.
* `ParagraphConjugate.tensor_whiskerLeft`, `ParagraphConjugate.tensor_whiskerRight`,
  `ParagraphConjugate.assocNat`, `ParagraphConjugate.unitNat`: the naturalities.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Generation

variable {N : SymMonBicat.{w, v, u₁}} {G₀ : Type u} {o : G₀ → N.carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}
  {a b c d a' b' c' : FreeMonoidalCategory G₀}

variable (N o m t) in
/-- Isomorphisms by values of paragraphs carry the 2-cell `x` to the 2-cell `y`. -/
def ParagraphConjugate {f g f' g' : BinarySentence G₁ a b}
    (x : N.evalSentence o m f ⟶ N.evalSentence o m g)
    (y : N.evalSentence o m f' ⟶ N.evalSentence o m g') : Prop :=
  ∃ e e', IsParagraphIso N o m t f f' e ∧ IsParagraphIso N o m t g g' e' ∧
    x ≫ e'.hom = e.hom ≫ y

namespace ParagraphConjugate

variable {f g f' g' f'' g'' : BinarySentence G₁ a b}
  {x : N.evalSentence o m f ⟶ N.evalSentence o m g}
  {y : N.evalSentence o m f' ⟶ N.evalSentence o m g'}
  {z : N.evalSentence o m f'' ⟶ N.evalSentence o m g''}

/-- A 2-cell is conjugate to itself. -/
theorem refl (x : N.evalSentence o m f ⟶ N.evalSentence o m g) :
    ParagraphConjugate N o m t x x :=
  ⟨_, _, .refl f, .refl g, by simp⟩

/-- Conjugation is symmetric. -/
theorem symm (h : ParagraphConjugate N o m t x y) : ParagraphConjugate N o m t y x :=
  let ⟨e, e', he, he', hxy⟩ := h
  ⟨_, _, he.symm, he'.symm, by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← hxy]
    simp⟩

/-- Conjugation is transitive. -/
theorem trans (h : ParagraphConjugate N o m t x y) (h' : ParagraphConjugate N o m t y z) :
    ParagraphConjugate N o m t x z :=
  let ⟨_, _, he, he', hxy⟩ := h
  let ⟨_, _, hk, hk', hyz⟩ := h'
  ⟨_, _, he.trans hk, he'.trans hk', by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hxy, Category.assoc, hyz, Category.assoc]⟩

/-- A conjugate of a value of a paragraph is one. -/
theorem isParagraphValue (h : ParagraphConjugate N o m t x y)
    (hy : IsParagraphValue N o m t f' g' y) : IsParagraphValue N o m t f g x := by
  obtain ⟨e, e', he, he', hxy⟩ := h
  have hx : x = e.hom ≫ y ≫ e'.inv := by rw [← reassoc_of% hxy]; simp
  exact hx ▸ he.1.comp (hy.comp he'.2)

/-- Identities of paragraph-isomorphic sentences are conjugate. -/
theorem id (h : ParagraphIsomorphic N o m t f f') :
    ParagraphConjugate N o m t (𝟙 (N.evalSentence o m f)) (𝟙 (N.evalSentence o m f')) :=
  let ⟨_, he⟩ := h
  ⟨_, _, he, he, by simp⟩

/-- Conjugate 2-cells whiskered by a sentence applied first are conjugate. -/
theorem whiskerLeft (h : BinarySentence G₁ c a) (hxy : ParagraphConjugate N o m t x y) :
    ParagraphConjugate N o m t (f := f.comp h) (g := g.comp h) (f' := f'.comp h)
      (g' := g'.comp h) (N.evalSentence o m h ◁ x) (N.evalSentence o m h ◁ y) :=
  let ⟨_, _, he, he', e⟩ := hxy
  ⟨_, _, he.whiskerLeft h, he'.whiskerLeft h, by
    exact (Bicategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (N.evalSentence o m h ◁ ·) e).trans (Bicategory.whiskerLeft_comp _ _ _))⟩

/-- Conjugate 2-cells whiskered by a sentence applied afterwards are conjugate. -/
theorem whiskerRight (hxy : ParagraphConjugate N o m t x y) (h : BinarySentence G₁ b c) :
    ParagraphConjugate N o m t (f := h.comp f) (g := h.comp g) (f' := h.comp f')
      (g' := h.comp g') (x ▷ N.evalSentence o m h) (y ▷ N.evalSentence o m h) :=
  let ⟨_, _, he, he', e⟩ := hxy
  ⟨_, _, he.whiskerRight h, he'.whiskerRight h, by
    exact (Bicategory.comp_whiskerRight _ _ _).symm.trans
      ((congrArg (· ▷ N.evalSentence o m h) e).trans (Bicategory.comp_whiskerRight _ _ _))⟩

/-- Tensor products of conjugate 2-cells are conjugate. -/
theorem tensor {k l k' l' : BinarySentence G₁ a' b'}
    {u : N.evalSentence o m k ⟶ N.evalSentence o m l}
    {v : N.evalSentence o m k' ⟶ N.evalSentence o m l'}
    (hxy : ParagraphConjugate N o m t x y) (huv : ParagraphConjugate N o m t u v) :
    ParagraphConjugate N o m t (f := f.tensor k) (g := g.tensor l) (f' := f'.tensor k')
      (g' := g'.tensor l') (tensorMap₂ N.monoidal.tensor x u)
      (tensorMap₂ N.monoidal.tensor y v) :=
  let ⟨e₁, e₁', he, he', e⟩ := hxy
  let ⟨e₂, e₂', hk, hk', d⟩ := huv
  ⟨_, _, he.tensor hk, he'.tensor hk', by
    exact (N.monoidal.tensor.map₂_comp _ _).symm.trans
      ((congrArg N.monoidal.tensor.map₂ (Prod.ext e d)).trans (N.monoidal.tensor.map₂_comp _ _))⟩

/-- Whiskering by an identity sentence applied first changes nothing. -/
theorem id_whiskerLeft (x : N.evalSentence o m f ⟶ N.evalSentence o m g) :
    ParagraphConjugate N o m t (f := f.comp (.id a)) (g := g.comp (.id a))
      (N.evalSentence o m (.id a : BinarySentence G₁ a a) ◁ x) x :=
  ⟨_, _, .leftUnitor f, .leftUnitor g, by
    change 𝟙 (N.evalWord o a) ◁ x ≫ (λ_ _).hom = _
    simp
    rfl⟩

/-- Whiskering by an identity sentence applied afterwards changes nothing. -/
theorem whiskerRight_id (x : N.evalSentence o m f ⟶ N.evalSentence o m g) :
    ParagraphConjugate N o m t (f := BinarySentence.comp (.id b) f)
      (g := BinarySentence.comp (.id b) g)
      (x ▷ N.evalSentence o m (.id b : BinarySentence G₁ b b)) x :=
  ⟨_, _, .rightUnitor f, .rightUnitor g, by
    change x ▷ 𝟙 (N.evalWord o b) ≫ (ρ_ _).hom = _
    simp
    rfl⟩

/-- Whiskering by a composite of sentences applied first is whiskering twice. -/
theorem comp_whiskerLeft (h : BinarySentence G₁ c d) (k : BinarySentence G₁ d a)
    (x : N.evalSentence o m f ⟶ N.evalSentence o m g) :
    ParagraphConjugate N o m t (f := f.comp (k.comp h)) (g := g.comp (k.comp h))
      (f' := (f.comp k).comp h) (g' := (g.comp k).comp h)
      (N.evalSentence o m (k.comp h) ◁ x)
      (N.evalSentence o m h ◁ N.evalSentence o m k ◁ x) :=
  ⟨_, _, .associator h k f, .associator h k g, by
    change (N.evalSentence o m h ≫ N.evalSentence o m k) ◁ x ≫ (α_ _ _ _).hom = _
    simp
    rfl⟩

/-- Whiskering by a composite of sentences applied afterwards is whiskering twice. -/
theorem whiskerRight_comp (x : N.evalSentence o m f ⟶ N.evalSentence o m g)
    (h : BinarySentence G₁ b c) (k : BinarySentence G₁ c d) :
    ParagraphConjugate N o m t (f := k.comp (h.comp f)) (g := k.comp (h.comp g))
      (f' := (k.comp h).comp f) (g' := (k.comp h).comp g)
      ((x ▷ N.evalSentence o m h) ▷ N.evalSentence o m k)
      (x ▷ N.evalSentence o m (k.comp h)) :=
  ⟨_, _, .associator f h k, .associator g h k, by
    change x ▷ N.evalSentence o m h ▷ N.evalSentence o m k ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ x ▷ (N.evalSentence o m h ≫ N.evalSentence o m k)
    simp⟩

/-- Whiskerings on the two sides commute. -/
theorem whisker_assoc (h : BinarySentence G₁ c a)
    (x : N.evalSentence o m f ⟶ N.evalSentence o m g) (k : BinarySentence G₁ b d) :
    ParagraphConjugate N o m t (f := k.comp (f.comp h)) (g := k.comp (g.comp h))
      (f' := (k.comp f).comp h) (g' := (k.comp g).comp h)
      ((N.evalSentence o m h ◁ x) ▷ N.evalSentence o m k)
      (N.evalSentence o m h ◁ x ▷ N.evalSentence o m k) :=
  ⟨_, _, .associator h f k, .associator h g k, by
    change (N.evalSentence o m h ◁ x) ▷ N.evalSentence o m k ≫ (α_ _ _ _).hom = _
    simp
    rfl⟩

/-- Whiskering by paragraph-isomorphic sentences applied first gives conjugate 2-cells. -/
theorem whiskerLeft_congr {h h' : BinarySentence G₁ c a} (e : ParagraphIsomorphic N o m t h h')
    (x : N.evalSentence o m f ⟶ N.evalSentence o m g) :
    ParagraphConjugate N o m t (f := f.comp h) (g := g.comp h) (f' := f.comp h')
      (g' := g.comp h') (N.evalSentence o m h ◁ x) (N.evalSentence o m h' ◁ x) :=
  let ⟨_, he⟩ := e
  ⟨_, _, he.whiskerRight f, he.whiskerRight g, whisker_exchange _ _⟩

/-- Whiskering by paragraph-isomorphic sentences applied afterwards gives conjugate 2-cells. -/
theorem whiskerRight_congr {h h' : BinarySentence G₁ b c}
    (x : N.evalSentence o m f ⟶ N.evalSentence o m g) (e : ParagraphIsomorphic N o m t h h') :
    ParagraphConjugate N o m t (f := h.comp f) (g := h.comp g) (f' := h'.comp f)
      (g' := h'.comp g) (x ▷ N.evalSentence o m h) (x ▷ N.evalSentence o m h') :=
  let ⟨_, he⟩ := e
  ⟨_, _, he.whiskerLeft f, he.whiskerLeft g, (whisker_exchange _ _).symm⟩

/-- A tensor product of whiskered 2-cells is the whiskered tensor product. -/
theorem tensor_whiskerLeft (h : BinarySentence G₁ c a) (k : BinarySentence G₁ c' a')
    {f₁ g₁ : BinarySentence G₁ a' b'} (x : N.evalSentence o m f ⟶ N.evalSentence o m g)
    (u : N.evalSentence o m f₁ ⟶ N.evalSentence o m g₁) :
    ParagraphConjugate N o m t (f := (f.comp h).tensor (f₁.comp k))
      (g := (g.comp h).tensor (g₁.comp k)) (f' := (f.tensor f₁).comp (h.tensor k))
      (g' := (g.tensor g₁).comp (h.tensor k))
      (tensorMap₂ N.monoidal.tensor (N.evalSentence o m h ◁ x) (N.evalSentence o m k ◁ u))
      (N.evalSentence o m (h.tensor k) ◁ tensorMap₂ N.monoidal.tensor x u) :=
  ⟨_, _, (IsParagraphIso.tensorator h f k f₁).symm, (IsParagraphIso.tensorator h g k g₁).symm, by
    have e := N.monoidal.tensor.map₂_whisker_left
      ((N.evalSentence o m h) ×ₘ (N.evalSentence o m k))
      (x ×ₘ u : (N.evalSentence o m f ×ₘ N.evalSentence o m f₁) ⟶
        (N.evalSentence o m g ×ₘ N.evalSentence o m g₁))
    dsimp [tensorMap₂, CategoryTheory.Bicategory.tensorator]
    erw [e]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))⟩

/-- A tensor product of 2-cells whiskered afterwards is the whiskered tensor product. -/
theorem tensor_whiskerRight {f₁ g₁ : BinarySentence G₁ a' b'}
    (x : N.evalSentence o m f ⟶ N.evalSentence o m g)
    (u : N.evalSentence o m f₁ ⟶ N.evalSentence o m g₁)
    (h : BinarySentence G₁ b c) (k : BinarySentence G₁ b' c') :
    ParagraphConjugate N o m t (f := (h.comp f).tensor (k.comp f₁))
      (g := (h.comp g).tensor (k.comp g₁)) (f' := (h.tensor k).comp (f.tensor f₁))
      (g' := (h.tensor k).comp (g.tensor g₁))
      (tensorMap₂ N.monoidal.tensor (x ▷ N.evalSentence o m h) (u ▷ N.evalSentence o m k))
      (tensorMap₂ N.monoidal.tensor x u ▷ N.evalSentence o m (h.tensor k)) :=
  ⟨_, _, (IsParagraphIso.tensorator f h f₁ k).symm, (IsParagraphIso.tensorator g h g₁ k).symm, by
    have e := N.monoidal.tensor.map₂_whisker_right
      (x ×ₘ u : (N.evalSentence o m f ×ₘ N.evalSentence o m f₁) ⟶
        (N.evalSentence o m g ×ₘ N.evalSentence o m g₁))
      ((N.evalSentence o m h) ×ₘ (N.evalSentence o m k))
    dsimp [tensorMap₂, CategoryTheory.Bicategory.tensorator]
    erw [e]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))⟩

/-- The associator is natural in the three 2-cells. -/
theorem assocNat {f₁ g₁ : BinarySentence G₁ a' b'} {f₂ g₂ : BinarySentence G₁ c c'}
    (x : N.evalSentence o m f ⟶ N.evalSentence o m g)
    (u : N.evalSentence o m f₁ ⟶ N.evalSentence o m g₁)
    (v : N.evalSentence o m f₂ ⟶ N.evalSentence o m g₂) :
    ParagraphConjugate N o m t
      (f := BinarySentence.comp (.word (.sym (.assoc b b' c'))) ((f.tensor f₁).tensor f₂))
      (g := BinarySentence.comp (.word (.sym (.assoc b b' c'))) ((g.tensor g₁).tensor g₂))
      (f' := BinarySentence.comp (f.tensor (f₁.tensor f₂)) (.word (.sym (.assoc a a' c))))
      (g' := BinarySentence.comp (g.tensor (g₁.tensor g₂)) (.word (.sym (.assoc a a' c))))
      (tensorMap₂ N.monoidal.tensor (tensorMap₂ N.monoidal.tensor x u) v ▷
        N.evalSentence o m (.word (.sym (.assoc b b' c'))))
      (N.evalSentence o m (.word (.sym (.assoc a a' c))) ◁
        tensorMap₂ N.monoidal.tensor x (tensorMap₂ N.monoidal.tensor u v)) :=
  ⟨_, _, (IsParagraphIso.symbol (.assocNat f f₁ f₂)).symm,
    (IsParagraphIso.symbol (.assocNat g g₁ g₂)).symm,
    N.monoidal.associator.hom.naturality_naturality
      ((x ×ₘ u) ×ₘ v :
        ((N.evalSentence o m f ×ₘ N.evalSentence o m f₁) ×ₘ N.evalSentence o m f₂) ⟶
          ((N.evalSentence o m g ×ₘ N.evalSentence o m g₁) ×ₘ N.evalSentence o m g₂))⟩

/-- The right unit `r : A → A ⊗ 1` is natural in the 2-cell. -/
theorem unitNat (x : N.evalSentence o m f ⟶ N.evalSentence o m g) :
    ParagraphConjugate N o m t
      (f := BinarySentence.comp (.word (.sym (.rightUnitor b))) f)
      (g := BinarySentence.comp (.word (.sym (.rightUnitor b))) g)
      (f' := BinarySentence.comp (f.tensor (.id .unit)) (.word (.sym (.rightUnitor a))))
      (g' := BinarySentence.comp (g.tensor (.id .unit)) (.word (.sym (.rightUnitor a))))
      (x ▷ N.evalSentence o m (.word (.sym (.rightUnitor b))))
      (N.evalSentence o m (.word (.sym (.rightUnitor a))) ◁
        tensorMap₂ N.monoidal.tensor x
          (𝟙 (N.evalSentence o m (.id .unit : BinarySentence G₁ _ _)))) :=
  ⟨_, _, (IsParagraphIso.symbol (.rightUnitNat f)).symm,
    (IsParagraphIso.symbol (.rightUnitNat g)).symm,
    N.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality x⟩

end ParagraphConjugate

end BordismPresentation.Generation
