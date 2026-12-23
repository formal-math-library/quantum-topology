import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Canon.CategoryTheory.TwoCategory.Mates

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A pseudonatural transformation `φ : F ⇒ G` is a *pseudonatural equivalence* if each component
1-cell `φ_a : Fa ⟶ Ga` is an equivalence in `C`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, §10.4.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Proposition 6.2.16.
Catalogue: ht-def-pseudonatural-equivalence. -/
def StrongTrans.IsPseudonaturalEquivalence {F G : B ⥤ᵖ C} (φ : StrongTrans F G) : Prop :=
  ∀ a : B, ∃ e : Bicategory.Equivalence (F.obj a) (G.obj a), e.hom = φ.app a

/-- A pseudofunctor `F : B ⥤ᵖ C` is a *biequivalence* if it is surjective on objects up to
equivalence (every `c : C` is equivalent to some `F b`) and a local equivalence (each functor
`F_{a,b} : (a ⟶ b) ⥤ (Fa ⟶ Fb)` of hom-categories is an equivalence of categories).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, §10.4.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Theorem 7.4.1;
Flake–Laugwitz–Posur, Projection formulas and induced functors on centers of monoidal categories,
arXiv:2402.10094.
Catalogue: ht-def-biequivalence-of-bicategories. -/
def IsBiequivalence (F : B ⥤ᵖ C) : Prop :=
  (∀ c : C, ∃ b : B, Nonempty (Bicategory.Equivalence (F.obj b) c)) ∧
    ∀ a b : B, (F.mapFunctor a b).IsEquivalence

variable (F : B ⥤ᵖ C)

/-- The objects of the *pseudo-comma 2-category* of `F : B ⥤ᵖ C`: triples `(x, x', a)` with
`x : B`, `x' : C` and `a : Fx ⟶ x'` an equivalence in `C`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.27.
See more: clingman–Moser, Bi-initial objects and bi-representations are not so different,
arXiv:2009.05545, Definition 4.3.
Catalogue: ht-con-pseudo-comma-category. -/
structure PseudoComma where
  /-- The object `x` of `B`. -/
  left : B
  /-- The object `x'` of `C`. -/
  right : C
  /-- The 1-cell `a : Fx ⟶ x'`. -/
  hom : F.obj left ⟶ right
  /-- The 1-cell `a` is an equivalence: it is the `hom` of an adjoint equivalence `Fx ≌ x'`. -/
  isEquivalence : ∃ e : Bicategory.Equivalence (F.obj left) right, e.hom = hom

namespace PseudoComma

variable {F}

/-- A 1-cell `(x, x', a) ⟶ (y, y', b)` of the pseudo-comma 2-category: 1-cells `f : x ⟶ y` in `B`
and `f' : x' ⟶ y'` in `C` with an invertible 2-cell `α : a ≫ f' ≅ Ff ≫ b` filling the square of
`a`, `f'`, `Ff` and `b`. A standard treatment writes `α` as an undirected `≅`; the orientation
`a ≫ f' ≅ Ff ≫ b` (diagrammatic order) is this library's choice, and `Hom₂.w` is written for it.
The usual pasting of 2-cells reads `α` from `Ff ≫ b` to `a ≫ f'`, that is `iso.inv`; the same
triples in that orientation are `(f, f', iso.symm)`.

Regime: a standard treatment has `F` a biequivalence of 2-categories; here `F` is any pseudofunctor of
bicategories.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.27.
See more: clingman–Moser, Bi-initial objects and bi-representations are not so different,
arXiv:2009.05545, Definition 4.3.
Catalogue: ht-con-pseudo-comma-category. -/
structure Hom (X Y : F.PseudoComma) where
  /-- The 1-cell `f : x ⟶ y` of `B`. -/
  left : X.left ⟶ Y.left
  /-- The 1-cell `f' : x' ⟶ y'` of `C`. -/
  right : X.right ⟶ Y.right
  /-- The invertible 2-cell `α : a ≫ f' ≅ Ff ≫ b`, in this library's orientation. -/
  iso : X.hom ≫ right ≅ F.map left ≫ Y.hom

/-- A 2-cell `(f, f', α) ⟶ (g, g', β)` of the pseudo-comma 2-category: 2-cells `γ : f ⟶ g` in `B`
and `δ : f' ⟶ g'` in `C` whose pastings agree, `(a ◁ δ) ≫ β = α ≫ (Fγ ▷ b)`, written for the
orientation of `Hom.iso`. The usual pasting, read from `Ff ≫ b` to `a ≫ g'`, is
`(Fγ ▷ b) ≫ β⁻¹ = α⁻¹ ≫ (a ◁ δ)`: the same equation with `α` and `β` inverted, equivalent to it by
cancelling the invertible 2-cells.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.27.
See more: clingman–Moser, Bi-initial objects and bi-representations are not so different,
arXiv:2009.05545, Definition 4.3.
Catalogue: ht-con-pseudo-comma-category. -/
@[ext]
structure Hom₂ {X Y : F.PseudoComma} (f g : Hom X Y) where
  /-- The 2-cell `γ : f ⟶ g` of `B`. -/
  left : f.left ⟶ g.left
  /-- The 2-cell `δ : f' ⟶ g'` of `C`. -/
  right : f.right ⟶ g.right
  /-- The pastings agree: `(a ◁ δ) ≫ β = α ≫ (Fγ ▷ b)` (the source's, with `α`, `β` inverted). -/
  w : X.hom ◁ right ≫ g.iso.hom = f.iso.hom ≫ F.map₂ left ▷ Y.hom

/-- Identities and composition of 1-cells of the pseudo-comma 2-category: componentwise, with the
identity 2-cell `a ≫ 𝟙 ≅ F(𝟙) ≫ a` from the unit constraint of `F`, and the composite of
`(f, f', α)` and `(g, g', β)` the pasting of `α` and `β` followed by the composition constraint.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.27.
See more: clingman–Moser, Bi-initial objects and bi-representations are not so different,
arXiv:2009.05545, Definition 4.3.
Catalogue: ht-con-pseudo-comma-category. -/
instance : CategoryStruct F.PseudoComma where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, ρ_ X.hom ≪≫ (λ_ X.hom).symm ≪≫ whiskerRightIso (F.mapId X.left).symm X.hom⟩
  comp f g := ⟨f.left ≫ g.left, f.right ≫ g.right,
    (α_ _ _ _).symm ≪≫ whiskerRightIso f.iso _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ g.iso ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp f.left g.left).symm _⟩

/-- The hom-categories of the pseudo-comma 2-category: 2-cells compose componentwise.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.27.
See more: clingman–Moser, Bi-initial objects and bi-representations are not so different,
arXiv:2009.05545, Definition 4.3.
Catalogue: ht-con-pseudo-comma-category. -/
instance {X Y : F.PseudoComma} : Category (X ⟶ Y) where
  Hom f g := Hom₂ f g
  id f := ⟨𝟙 _, 𝟙 _, by
    simp only [whiskerLeft_id, Category.id_comp, PrelaxFunctor.map₂_id, id_whiskerRight,
      Category.comp_id]⟩
  comp η θ := ⟨η.left ≫ θ.left, η.right ≫ θ.right, by
    simp only [whiskerLeft_comp, Category.assoc, θ.w, reassoc_of% η.w,
      PrelaxFunctor.map₂_comp, comp_whiskerRight]⟩
  id_comp η := Hom₂.ext (Category.id_comp η.left) (Category.id_comp η.right)
  comp_id η := Hom₂.ext (Category.comp_id η.left) (Category.comp_id η.right)
  assoc η θ κ := Hom₂.ext (Category.assoc η.left θ.left κ.left)
    (Category.assoc η.right θ.right κ.right)

section Bicategory

variable {X Y Z W : F.PseudoComma}

/-- The `B`-component of the identity 1-cell `𝟙 X` is `𝟙 X.left`. -/
@[simp]
lemma id_left (X : F.PseudoComma) : (𝟙 X : X ⟶ X).left = 𝟙 X.left := rfl

/-- The `C`-component of the identity 1-cell `𝟙 X` is `𝟙 X.right`. -/
@[simp]
lemma id_right (X : F.PseudoComma) : (𝟙 X : X ⟶ X).right = 𝟙 X.right := rfl

/-- The `B`-component of a composite 1-cell `f ≫ g` is `f.left ≫ g.left`. -/
@[simp]
lemma comp_left (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).left = f.left ≫ g.left := rfl

/-- The `C`-component of a composite 1-cell `f ≫ g` is `f.right ≫ g.right`. -/
@[simp]
lemma comp_right (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).right = f.right ≫ g.right := rfl

/-- The invertible 2-cell of the identity 1-cell `𝟙 X`, unfolded. -/
lemma id_iso_hom (X : F.PseudoComma) : (𝟙 X : X ⟶ X).iso.hom =
    (ρ_ X.hom).hom ≫ (λ_ X.hom).inv ≫ (F.mapId X.left).inv ▷ X.hom := rfl

/-- The invertible 2-cell of a composite 1-cell `f ≫ g`, unfolded. -/
lemma comp_iso_hom (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).iso.hom =
    (α_ _ _ _).inv ≫ f.iso.hom ▷ g.right ≫ (α_ _ _ _).hom ≫ F.map f.left ◁ g.iso.hom ≫
      (α_ _ _ _).inv ≫ (F.mapComp f.left g.left).inv ▷ Z.hom := rfl

/-- Two 2-cells with equal components are equal. -/
@[ext]
lemma hom₂_ext {f g : X ⟶ Y} {η θ : f ⟶ g} (hl : η.left = θ.left) (hr : η.right = θ.right) :
    η = θ :=
  Hom₂.ext hl hr

/-- The `B`-component of the identity 2-cell `𝟙 f` is `𝟙 f.left`. -/
@[simp]
lemma id₂_left (f : X ⟶ Y) : (𝟙 f : f ⟶ f).left = 𝟙 f.left := rfl

/-- The `C`-component of the identity 2-cell `𝟙 f` is `𝟙 f.right`. -/
@[simp]
lemma id₂_right (f : X ⟶ Y) : (𝟙 f : f ⟶ f).right = 𝟙 f.right := rfl

/-- The `B`-component of a vertical composite `η ≫ θ` is `η.left ≫ θ.left`. -/
@[simp]
lemma comp₂_left {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) : (η ≫ θ).left = η.left ≫ θ.left :=
  rfl

/-- The `C`-component of a vertical composite `η ≫ θ` is `η.right ≫ θ.right`. -/
@[simp]
lemma comp₂_right {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).right = η.right ≫ θ.right :=
  rfl

/-- An invertible 2-cell of the pseudo-comma 2-category from invertible 2-cells `γ` in `B` and `δ`
in `C` whose pastings agree; the pastings of the inverses then agree as well.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.27.
See more: clingman–Moser, Bi-initial objects and bi-representations are not so different,
arXiv:2009.05545, Definition 4.3.
Catalogue: ht-con-pseudo-comma-category. -/
def isoMk {f g : X ⟶ Y} (l : f.left ≅ g.left) (r : f.right ≅ g.right)
    (w : X.hom ◁ r.hom ≫ g.iso.hom = f.iso.hom ≫ F.map₂ l.hom ▷ Y.hom) : f ≅ g where
  hom := ⟨l.hom, r.hom, w⟩
  inv := ⟨l.inv, r.inv, by
    rw [← cancel_epi (X.hom ◁ r.hom), ← whiskerLeft_comp_assoc, r.hom_inv_id, whiskerLeft_id,
      Category.id_comp, reassoc_of% w, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp,
      l.hom_inv_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.comp_id]⟩
  hom_inv_id := hom₂_ext l.hom_inv_id r.hom_inv_id
  inv_hom_id := hom₂_ext l.inv_hom_id r.inv_hom_id

namespace Aux

/-- The left whiskering `(f, f', α) ◁ (γ, δ) = (f ◁ γ, f' ◁ δ)` satisfies the pasting law. -/
lemma whiskerLeft_w (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    X.hom ◁ f.right ◁ η.right ≫ (f ≫ h).iso.hom =
      (f ≫ g).iso.hom ≫ F.map₂ (f.left ◁ η.left) ▷ Z.hom := by
  rw [comp_iso_hom, comp_iso_hom, F.map₂_whisker_left]
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, η.w, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc]

/-- The right whiskering `(γ, δ) ▷ (h, h', β) = (γ ▷ h, δ ▷ h')` satisfies the pasting law. -/
lemma whiskerRight_w {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    X.hom ◁ η.right ▷ h.right ≫ (g ≫ h).iso.hom =
      (f ≫ h).iso.hom ≫ F.map₂ (η.left ▷ h.left) ▷ Z.hom := by
  rw [comp_iso_hom, comp_iso_hom, F.map₂_whisker_right]
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, η.w,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

/-- The associator `(α_ f g h, α_ f' g' h')` satisfies the pasting law. -/
lemma associator_w (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    X.hom ◁ (α_ f.right g.right h.right).hom ≫ (f ≫ g ≫ h).iso.hom =
      ((f ≫ g) ≫ h).iso.hom ≫ F.map₂ (α_ f.left g.left h.left).hom ▷ W.hom := by
  simp only [comp_iso_hom, comp_left, comp_right, F.map₂_associator, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc ((F.mapComp f.left g.left).inv ▷ F.map h.left),
    inv_hom_whiskerRight, id_whiskerRight, Category.id_comp]
  bicategory

/-- The left unitor `(λ_ f, λ_ f')` satisfies the pasting law. -/
lemma leftUnitor_w (f : X ⟶ Y) :
    X.hom ◁ (λ_ f.right).hom ≫ f.iso.hom =
      (𝟙 X ≫ f).iso.hom ≫ F.map₂ (λ_ f.left).hom ▷ Y.hom := by
  simp only [comp_iso_hom, id_iso_hom, id_left, id_right, F.map₂_left_unitor,
    comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc ((F.mapId X.left).inv ▷ F.map f.left), inv_hom_whiskerRight,
    id_whiskerRight, Category.id_comp]
  bicategory

/-- The right unitor `(ρ_ f, ρ_ f')` satisfies the pasting law. -/
lemma rightUnitor_w (f : X ⟶ Y) :
    X.hom ◁ (ρ_ f.right).hom ≫ f.iso.hom =
      (f ≫ 𝟙 Y).iso.hom ≫ F.map₂ (ρ_ f.left).hom ▷ Y.hom := by
  simp only [comp_iso_hom, id_iso_hom, id_left, id_right, F.map₂_right_unitor,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp,
    Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp]
  bicategory

end Aux

/-- The left whiskering of a 2-cell `(γ, δ) : (g, g', β) ⟶ (h, h', β')` of the pseudo-comma
2-category by a 1-cell `(f, f', α)`: the 2-cell `(f ◁ γ, f' ◁ δ)`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.27.
See more: clingman–Moser, Bi-initial objects and bi-representations are not so different,
arXiv:2009.05545, Definition 4.3.
Catalogue: ht-con-pseudo-comma-category. -/
def whiskerLeft₂ (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) : f ≫ g ⟶ f ≫ h :=
  ⟨f.left ◁ η.left, f.right ◁ η.right, Aux.whiskerLeft_w f η⟩

/-- The right whiskering of a 2-cell `(γ, δ) : (f, f', α) ⟶ (g, g', α')` of the pseudo-comma
2-category by a 1-cell `(h, h', β)`: the 2-cell `(γ ▷ h, δ ▷ h')`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.27.
See more: clingman–Moser, Bi-initial objects and bi-representations are not so different,
arXiv:2009.05545, Definition 4.3.
Catalogue: ht-con-pseudo-comma-category. -/
def whiskerRight₂ {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) : f ≫ h ⟶ g ≫ h :=
  ⟨η.left ▷ h.left, η.right ▷ h.right, Aux.whiskerRight_w η h⟩

/-- The pseudo-comma 2-category of `F : B ⥤ᵖ C` as a bicategory: whiskering of 2-cells, the
associator and the unitors are componentwise, those of `B` on the first and those of `C` on the
second component, and every coherence law holds because it holds in `B` and in `C`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.27.
See more: clingman–Moser, Bi-initial objects and bi-representations are not so different,
arXiv:2009.05545, Definition 4.3.
Catalogue: ht-con-pseudo-comma-category. -/
instance : Bicategory F.PseudoComma where
  toCategoryStruct := inferInstance
  homCategory _ _ := inferInstance
  whiskerLeft := whiskerLeft₂
  whiskerRight := whiskerRight₂
  associator f g h :=
    isoMk (α_ f.left g.left h.left) (α_ f.right g.right h.right) (Aux.associator_w f g h)
  leftUnitor f := isoMk (λ_ f.left) (λ_ f.right) (Aux.leftUnitor_w f)
  rightUnitor f := isoMk (ρ_ f.left) (ρ_ f.right) (Aux.rightUnitor_w f)
  whiskerLeft_id f g := hom₂_ext (whiskerLeft_id f.left g.left) (whiskerLeft_id f.right g.right)
  whiskerLeft_comp f _ _ _ η θ := hom₂_ext (whiskerLeft_comp f.left η.left θ.left)
    (whiskerLeft_comp f.right η.right θ.right)
  id_whiskerLeft η := hom₂_ext (id_whiskerLeft η.left) (id_whiskerLeft η.right)
  comp_whiskerLeft f g _ _ η := hom₂_ext (comp_whiskerLeft f.left g.left η.left)
    (comp_whiskerLeft f.right g.right η.right)
  id_whiskerRight f g := hom₂_ext (id_whiskerRight f.left g.left)
    (id_whiskerRight f.right g.right)
  comp_whiskerRight η θ i := hom₂_ext (comp_whiskerRight η.left θ.left i.left)
    (comp_whiskerRight η.right θ.right i.right)
  whiskerRight_id η := hom₂_ext (whiskerRight_id η.left) (whiskerRight_id η.right)
  whiskerRight_comp η g h := hom₂_ext (whiskerRight_comp η.left g.left h.left)
    (whiskerRight_comp η.right g.right h.right)
  whisker_assoc f _ _ η h := hom₂_ext (whisker_assoc f.left η.left h.left)
    (whisker_assoc f.right η.right h.right)
  whisker_exchange η θ := hom₂_ext (whisker_exchange η.left θ.left)
    (whisker_exchange η.right θ.right)
  pentagon f g h i := hom₂_ext (pentagon f.left g.left h.left i.left)
    (pentagon f.right g.right h.right i.right)
  triangle f g := hom₂_ext (triangle f.left g.left) (triangle f.right g.right)

/-- The `B`-component of a left whiskering `f ◁ η` is `f.left ◁ η.left`. -/
@[simp]
lemma whiskerLeft_left (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) : (f ◁ η).left = f.left ◁ η.left :=
  rfl

/-- The `C`-component of a left whiskering `f ◁ η` is `f.right ◁ η.right`. -/
@[simp]
lemma whiskerLeft_right (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    (f ◁ η).right = f.right ◁ η.right :=
  rfl

/-- The `B`-component of a right whiskering `η ▷ h` is `η.left ▷ h.left`. -/
@[simp]
lemma whiskerRight_left {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) : (η ▷ h).left = η.left ▷ h.left :=
  rfl

/-- The `C`-component of a right whiskering `η ▷ h` is `η.right ▷ h.right`. -/
@[simp]
lemma whiskerRight_right {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    (η ▷ h).right = η.right ▷ h.right :=
  rfl

end Bicategory

variable (F) in
/-- The first projection `(x, x', a) ↦ x` of the pseudo-comma 2-category, a strict pseudofunctor.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.27.
See more: clingman–Moser, Bi-initial objects and bi-representations are not so different,
arXiv:2009.05545, Definition 4.3.
Catalogue: ht-con-pseudo-comma-category. -/
def fst : F.PseudoComma ⥤ᵖ B where
  obj X := X.left
  map f := f.left
  map₂ η := η.left
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp]
    exact (Category.comp_id _).symm
  map₂_whisker_right _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp]
    exact (Category.comp_id _).symm
  map₂_associator _ _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, id_whiskerRight]
    refine (Category.comp_id _).symm.trans ?_
    exact (α_ _ _ _).hom ≫= ((whiskerLeft_id _ _ =≫ _).trans (Category.id_comp _)).symm
  map₂_left_unitor _ := by
    simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]; rfl
  map₂_right_unitor _ := by
    simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]; rfl

variable (F) in
/-- The second projection `(x, x', a) ↦ x'` of the pseudo-comma 2-category, a strict
pseudofunctor.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.27.
See more: clingman–Moser, Bi-initial objects and bi-representations are not so different,
arXiv:2009.05545, Definition 4.3.
Catalogue: ht-con-pseudo-comma-category. -/
def snd : F.PseudoComma ⥤ᵖ C where
  obj X := X.right
  map f := f.right
  map₂ η := η.right
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp]
    exact (Category.comp_id _).symm
  map₂_whisker_right _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp]
    exact (Category.comp_id _).symm
  map₂_associator _ _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, id_whiskerRight]
    refine (Category.comp_id _).symm.trans ?_
    exact (α_ _ _ _).hom ≫= ((whiskerLeft_id _ _ =≫ _).trans (Category.id_comp _)).symm
  map₂_left_unitor _ := by
    simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]; rfl
  map₂_right_unitor _ := by
    simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]; rfl

end PseudoComma

end CategoryTheory.Pseudofunctor
