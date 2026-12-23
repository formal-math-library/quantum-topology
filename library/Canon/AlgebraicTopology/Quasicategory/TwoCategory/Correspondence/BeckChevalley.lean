import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.CoAdmissible
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Quotient

universe v v' u u' w w'

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The 2-category of correspondences `Corr(C)_{2-Cat}`: objects those of `C`, 1-morphisms spans
`X ← A → Y` (horizontal left leg, vertical right leg), and a 2-morphism from `X ← A → Y` to
`X ← A' → Y` any map `γ : A ⟶ A'` over `X` and `Y`; the bicategory is `TwoCorr.bicategory`.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2.3.1, unnumbered.
Catalogue: ht-def-2-category-of-correspondences-2. -/
structure TwoCorr (K : CorrespondenceClasses C) where
  /-- The underlying object of `C`. -/
  obj : C

namespace TwoCorr

open Bicategory

variable {K : CorrespondenceClasses C}

section

set_option allowUnsafeReducibility true in
attribute [local reducible] Span.comp Span.id

section NotationPlumbing

/-- `pullback.hom_ext` with the `HasPullback` instance found by unification (a proof device).
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2.3.1, unnumbered.
Catalogue: ht-def-2-category-of-correspondences-2. -/
private theorem pullback_hom_ext {X Y Z W : C} {f : X ⟶ Z} {g : Y ⟶ Z} {_ : HasPullback f g}
    {k l : W ⟶ pullback f g} (h₀ : k ≫ pullback.fst f g = l ≫ pullback.fst f g)
    (h₁ : k ≫ pullback.snd f g = l ≫ pullback.snd f g) : k = l :=
  pullback.hom_ext h₀ h₁

/-- Reduce an equation of 2-cells to its components on the iterated pullbacks.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2.3.1, unnumbered.
Catalogue: ht-def-2-category-of-correspondences-2. -/
scoped macro "two_corr_coh" : tactic =>
  `(tactic| (
    intros
    ext
    all_goals (try simp only [Span.comp_hom, Span.id_hom])
    all_goals (repeat' apply pullback_hom_ext)
    all_goals first
      | (simp only [Category.comp_id, pullback.lift_fst_snd, Category.id_comp, limit.lift_π,
        PullbackCone.mk_π_app, Category.assoc, limit.lift_π_assoc, cospan_right, cospan_left,
        Corr.idCompIso, Corr.compIdIso, Span.mkIso_hom_hom, Span.mkIso_inv_hom, Span.Hom.hom_l,
        Span.Hom.hom_r, Corr.assocIso_hom_hom, Corr.assocIso_inv_hom, pullbackAssoc_inv_fst_fst,
        pullbackAssoc_inv_fst_fst_assoc, pullbackAssoc_hom_fst, pullbackAssoc_hom_fst_assoc,
        pullbackAssoc_inv_fst_snd, pullbackAssoc_hom_snd_fst, pullbackAssoc_hom_snd_fst_assoc,
        pullbackAssoc_inv_snd, pullbackAssoc_hom_snd_snd, pullbackAssoc_hom_snd_snd_assoc]; done)
      | (simp only [Category.comp_id, pullback.lift_fst_snd, Category.id_comp, limit.lift_π,
        PullbackCone.mk_π_app, Category.assoc, limit.lift_π_assoc, cospan_right, cospan_left,
        Corr.idCompIso, Corr.compIdIso, Span.mkIso_hom_hom, Span.mkIso_inv_hom, Span.Hom.hom_l,
        Span.Hom.hom_r, Corr.assocIso_hom_hom, Corr.assocIso_inv_hom, pullbackAssoc_inv_fst_fst,
        pullbackAssoc_inv_fst_fst_assoc, pullbackAssoc_hom_fst, pullbackAssoc_hom_fst_assoc,
        pullbackAssoc_inv_fst_snd, pullbackAssoc_hom_snd_fst, pullbackAssoc_hom_snd_fst_assoc,
        pullbackAssoc_inv_snd, pullbackAssoc_hom_snd_snd, pullbackAssoc_hom_snd_snd_assoc,
        pullback.condition]; done)
      | simp only [Category.comp_id, pullback.lift_fst_snd, Category.id_comp, limit.lift_π,
        PullbackCone.mk_π_app, Category.assoc, limit.lift_π_assoc, cospan_right, cospan_left,
        Corr.idCompIso, Corr.compIdIso, Span.mkIso_hom_hom, Span.mkIso_inv_hom, Span.Hom.hom_l,
        Span.Hom.hom_r, Corr.assocIso_hom_hom, Corr.assocIso_inv_hom, pullbackAssoc_inv_fst_fst,
        pullbackAssoc_inv_fst_fst_assoc, pullbackAssoc_hom_fst, pullbackAssoc_hom_fst_assoc,
        pullbackAssoc_inv_fst_snd, pullbackAssoc_hom_snd_fst, pullbackAssoc_hom_snd_fst_assoc,
        pullbackAssoc_inv_snd, pullbackAssoc_hom_snd_snd, pullbackAssoc_hom_snd_snd_assoc,
        ← pullback.condition]))

end NotationPlumbing

set_option backward.isDefEq.respectTransparency false in
/-- `TwoCorr K` is a bicategory: hom-categories are Mathlib's categories of spans (all maps of
spans), composition is `Span.comp`, whiskering is the induced map of fibre products, and the
associator and unitors are those of `Corr K`.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2.3.1, unnumbered.
Catalogue: ht-def-2-category-of-correspondences-2. -/
noncomputable instance bicategory : Bicategory.{v, max u v} (TwoCorr K) where
  Hom X Y := Span K.horiz K.vert X.obj Y.obj
  id X := Span.id X.obj
  comp s t := s.comp t
  whiskerLeft s g h η := Span.Hom.mk (S₁ := s.comp g) (S₂ := s.comp h)
    (pullback.lift (f := s.r) (g := h.l) (pullback.fst s.r g.l)
      (pullback.snd s.r g.l ≫ Span.Hom.hom η)
      (by rw [Category.assoc, Span.Hom.hom_l η, pullback.condition]))
    (pullback.lift_fst_assoc _ _ _ _)
    ((pullback.lift_snd_assoc _ _ _ _).trans (by rw [Category.assoc, Span.Hom.hom_r η]))
  whiskerRight {_ _ _ f g} η t := Span.Hom.mk (S₁ := f.comp t) (S₂ := g.comp t)
    (pullback.lift (f := g.r) (g := t.l) (pullback.fst f.r t.l ≫ Span.Hom.hom η)
      (pullback.snd f.r t.l) (by rw [Category.assoc, Span.Hom.hom_r η, pullback.condition]))
    ((pullback.lift_fst_assoc _ _ _ _).trans (by rw [Category.assoc, Span.Hom.hom_l η]))
    (pullback.lift_snd_assoc _ _ _ _)
  associator s t u := Corr.assocIso s t u
  leftUnitor s := Corr.idCompIso s
  rightUnitor s := Corr.compIdIso s
  whiskerLeft_id := by two_corr_coh
  whiskerLeft_comp := by two_corr_coh
  id_whiskerLeft := by two_corr_coh
  comp_whiskerLeft := by two_corr_coh
  id_whiskerRight := by two_corr_coh
  comp_whiskerRight := by two_corr_coh
  whiskerRight_id := by two_corr_coh
  whiskerRight_comp := by two_corr_coh
  whisker_assoc := by two_corr_coh
  whisker_exchange := by two_corr_coh
  pentagon := by two_corr_coh
  triangle := by two_corr_coh

end

end TwoCorr

section Tensor

variable [CartesianMonoidalCategory C]

/-- The tensor product of correspondences induced by the Cartesian product of `C`:
`(X ← A → Y) ⊗ (X' ← A' → Y') = (X × X' ← A × A' → Y × Y')`.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
@[simps]
def Span.tensor {X Y X' Y' : C} (s : Span (⊤ : MorphismProperty C) ⊤ X Y)
    (t : Span (⊤ : MorphismProperty C) ⊤ X' Y') : Span (⊤ : MorphismProperty C) ⊤ (X ⊗ X') (Y ⊗ Y')
    where
  apex := s.apex ⊗ t.apex
  l := s.l ⊗ₘ t.l
  r := s.r ⊗ₘ t.r
  wl := trivial
  wr := trivial

/-- The tensor product of 2-morphisms of correspondences: the product of the maps of apexes.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
@[simps]
def Span.tensorHom {X Y X' Y' : C} {s s' : Span (⊤ : MorphismProperty C) ⊤ X Y}
    {t t' : Span (⊤ : MorphismProperty C) ⊤ X' Y'} (η : s ⟶ s') (θ : t ⟶ t') :
    s.tensor t ⟶ s'.tensor t' where
  hom := η.hom ⊗ₘ θ.hom
  hom_l := by
    change (η.hom ⊗ₘ θ.hom) ≫ (s'.l ⊗ₘ t'.l) = s.l ⊗ₘ t.l
    rw [tensorHom_comp_tensorHom, η.hom_l, θ.hom_l]
  hom_r := by
    change (η.hom ⊗ₘ θ.hom) ≫ (s'.r ⊗ₘ t'.r) = s.r ⊗ₘ t.r
    rw [tensorHom_comp_tensorHom, η.hom_r, θ.hom_r]

/-- The symmetry of the tensor product: the graph `X × Y ← X × Y → Y × X` of the swap.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
@[simps]
def Span.braiding (X Y : C) : Span (⊤ : MorphismProperty C) ⊤ (X ⊗ Y) (Y ⊗ X) where
  apex := X ⊗ Y
  l := 𝟙 _
  r := lift (snd X Y) (fst X Y)
  wl := trivial
  wr := trivial

end Tensor

section Monoidal

variable [HasPullbacks C]

/-- The correspondence classes of GR's case: every map is vertical and horizontal.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
abbrev CorrespondenceClasses.all (C : Type u) [Category.{v} C] [HasPullbacks C] :
    CorrespondenceClasses C where
  vert := ⊤
  horiz := ⊤

namespace HoCorr

section NotationPlumbing

/-- The graph `X ← X → Y` of a map of `C` as a morphism of `HoCorr` (a proof device).
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
private noncomputable def graph : C ⥤ HoCorr (CorrespondenceClasses.all C) where
  obj X := ⟨X⟩
  map f := ⟦⟨_, 𝟙 _, f, trivial, trivial⟩⟧
  map_id _ := rfl
  map_comp f g := (_root_.Quotient.sound (Nonempty.intro (Corr.compIsoOfIsPullback
    (s := ⟨_, 𝟙 _, f, trivial, trivial⟩) (t := ⟨_, 𝟙 _, g, trivial, trivial⟩) _
    (IsPullback.of_id_fst (f := f)) (Category.id_comp _) rfl))).symm

/-- Composing with a graph on the right postcomposes the right leg (a proof device).
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
private noncomputable def compGraphIso {X Y Z : C}
    (s : Span (CorrespondenceClasses.all C).horiz (CorrespondenceClasses.all C).vert X Y)
    (f : Y ⟶ Z) :
    s.comp ⟨Y, 𝟙 Y, f, trivial, trivial⟩ ≅ ⟨s.apex, s.l, s.r ≫ f, trivial, trivial⟩ :=
  Corr.compIsoOfIsPullback _ (IsPullback.of_id_fst (f := s.r)) (Category.id_comp _) rfl

/-- Composing with the graph of an isomorphism on the left precomposes the left leg with its
inverse (a proof device).
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
private noncomputable def graphCompIso {X Y Z : C} (e : X ≅ Y)
    (s : Span (CorrespondenceClasses.all C).horiz (CorrespondenceClasses.all C).vert Y Z) :
    Span.comp ⟨X, 𝟙 X, e.hom, trivial, trivial⟩ s ≅
      ⟨s.apex, s.l ≫ e.inv, s.r, trivial, trivial⟩ :=
  Corr.compIsoOfIsPullback _ (IsPullback.of_vert_isIso ⟨by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]⟩)
    (Category.comp_id _)
    (Category.id_comp _)

end NotationPlumbing

variable [CartesianMonoidalCategory C]

section NotationPlumbing

omit [HasPullbacks C] in
/-- The product of two pullback squares is a pullback square (a proof device).
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
private theorem isPullback_tensorHom {P X Y Z P' X' Y' Z' : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (h : IsPullback fst snd f g) (h' : IsPullback fst' snd' f' g') :
    IsPullback (fst ⊗ₘ fst') (snd ⊗ₘ snd') (f ⊗ₘ f') (g ⊗ₘ g') := by
  refine IsPullback.of_isLimit' ⟨by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    h.w, h'.w]⟩ (PullbackCone.IsLimit.mk _
      (fun c => lift (h.lift (c.fst ≫ CartesianMonoidalCategory.fst _ _)
        (c.snd ≫ CartesianMonoidalCategory.fst _ _)
        (by simpa only [Category.assoc, tensorHom_fst] using
          c.condition =≫ CartesianMonoidalCategory.fst Z Z'))
        (h'.lift (c.fst ≫ CartesianMonoidalCategory.snd _ _)
        (c.snd ≫ CartesianMonoidalCategory.snd _ _)
        (by simpa only [Category.assoc, tensorHom_snd] using
          c.condition =≫ CartesianMonoidalCategory.snd Z Z')))
      (fun c => by
        ext <;> simp only [lift_map, IsPullback.lift_fst, lift_comp_fst_snd])
      (fun c => by
        ext <;> simp only [lift_map, IsPullback.lift_snd, lift_comp_fst_snd])
       (fun c m h₁ h₂ => by
        ext
        · apply h.hom_ext
          · simpa only [Category.assoc, lift_fst, IsPullback.lift_fst, tensorHom_fst] using
              h₁ =≫ CartesianMonoidalCategory.fst _ _
          · simpa only [Category.assoc, lift_fst, IsPullback.lift_snd, tensorHom_fst] using
              h₂ =≫ CartesianMonoidalCategory.fst _ _
        · apply h'.hom_ext
          · simpa only [Category.assoc, lift_snd, IsPullback.lift_fst, tensorHom_snd] using
              h₁ =≫ CartesianMonoidalCategory.snd _ _
          · simpa only [Category.assoc, lift_snd, IsPullback.lift_snd, tensorHom_snd] using
              h₂ =≫ CartesianMonoidalCategory.snd _ _))

/-- The tensor product of isomorphisms of correspondences (a proof device).
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
private noncomputable def tensorIsoOfIso {X Y X' Y' : C}
    {s s' : Span (⊤ : MorphismProperty C) ⊤ X Y}
    {t t' : Span (⊤ : MorphismProperty C) ⊤ X' Y'} (e : s ≅ s') (e' : t ≅ t') :
    s.tensor t ≅ s'.tensor t' where
  hom := Span.tensorHom e.hom e'.hom
  inv := Span.tensorHom e.inv e'.inv
  hom_inv_id := by
    ext
    change (e.hom.hom ⊗ₘ e'.hom.hom) ≫ (e.inv.hom ⊗ₘ e'.inv.hom) = 𝟙 (s.apex ⊗ t.apex)
    rw [tensorHom_comp_tensorHom, ← Span.comp_hom, e.hom_inv_id, ← Span.comp_hom, e'.hom_inv_id,
      Span.id_hom, Span.id_hom, id_tensorHom_id]
  inv_hom_id := by
    ext
    change (e.inv.hom ⊗ₘ e'.inv.hom) ≫ (e.hom.hom ⊗ₘ e'.hom.hom) = 𝟙 (s'.apex ⊗ t'.apex)
    rw [tensorHom_comp_tensorHom, ← Span.comp_hom, e.inv_hom_id, ← Span.comp_hom, e'.inv_hom_id,
      Span.id_hom, Span.id_hom, id_tensorHom_id]

/-- The tensor product of correspondences commutes with composition (a proof device).
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
private noncomputable def tensorCompIso {X Y Z X' Y' Z' : C}
    (f₁ : Span (CorrespondenceClasses.all C).horiz (CorrespondenceClasses.all C).vert X Y)
    (g₁ : Span (CorrespondenceClasses.all C).horiz (CorrespondenceClasses.all C).vert Y Z)
    (f₂ : Span (CorrespondenceClasses.all C).horiz (CorrespondenceClasses.all C).vert X' Y')
    (g₂ : Span (CorrespondenceClasses.all C).horiz (CorrespondenceClasses.all C).vert Y' Z') :
    (f₁.tensor f₂ :
        Span (CorrespondenceClasses.all C).horiz (CorrespondenceClasses.all C).vert _ _).comp
      (g₁.tensor g₂) ≅ (f₁.comp g₁).tensor (f₂.comp g₂) :=
  Corr.compIsoOfIsPullback (K := CorrespondenceClasses.all C) _
    (isPullback_tensorHom (IsPullback.of_hasPullback f₁.r g₁.l)
      (IsPullback.of_hasPullback f₂.r g₂.l)) (tensorHom_comp_tensorHom _ _ _ _)
    (tensorHom_comp_tensorHom _ _ _ _)

/-- The swap `X ⊗ Y ≅ Y ⊗ X` of the Cartesian product (a proof device).
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
private noncomputable def swapIso (X Y : C) : X ⊗ Y ≅ Y ⊗ X where
  hom := lift (snd X Y) (fst X Y)
  inv := lift (snd Y X) (fst Y X)
  hom_inv_id := by ext <;> simp only [comp_lift, lift_snd, lift_fst, lift_fst_snd, Category.id_comp]
  inv_hom_id := by ext <;> simp only [comp_lift, lift_snd, lift_fst, lift_fst_snd, Category.id_comp]

end NotationPlumbing

/-- The tensor product of correspondences on `HoCorr`: `X ⊗ Y` is the product of objects,
`[s] ⊗ [t] = [s ⊗ t]`, the unit is the terminal object `𝟙_ C`, and the associator and unitors
are the graphs of those of `C`.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
noncomputable instance monoidalCategoryStruct :
    MonoidalCategoryStruct (HoCorr (CorrespondenceClasses.all C)) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj⟩
  whiskerLeft X _ _ f := _root_.Quotient.map (sa := isIsomorphicSetoid _)
    (sb := isIsomorphicSetoid _) (Span.tensor (Span.id X.obj))
    (fun _ _ ⟨e⟩ => ⟨tensorIsoOfIso (Iso.refl _) e⟩) f
  whiskerRight f Y := _root_.Quotient.map (sa := isIsomorphicSetoid _)
    (sb := isIsomorphicSetoid _) (fun s => Span.tensor s (Span.id Y.obj))
    (fun _ _ ⟨e⟩ => ⟨tensorIsoOfIso e (Iso.refl _)⟩) f
  tensorHom := _root_.Quotient.map₂ Span.tensor
    fun _ _ ⟨e⟩ _ _ ⟨e'⟩ => ⟨tensorIsoOfIso e e'⟩
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := graph.mapIso (α_ X.obj Y.obj Z.obj)
  leftUnitor X := graph.mapIso (λ_ X.obj)
  rightUnitor X := graph.mapIso (ρ_ X.obj)

/-- `HoCorr` of all correspondences is monoidal under the tensor product induced by the Cartesian
product of `C`.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
noncomputable instance monoidalCategory :
    MonoidalCategory (HoCorr (CorrespondenceClasses.all C)) :=
  .ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ => _root_.Quotient.sound (Nonempty.intro (Span.mkIso (Iso.refl _)
      ((Category.id_comp _).trans (id_tensorHom_id _ _).symm)
      ((Category.id_comp _).trans (id_tensorHom_id _ _).symm))))
    (id_tensorHom := fun _ _ _ f => _root_.Quotient.inductionOn f fun _ => rfl)
    (tensorHom_id := fun f _ => _root_.Quotient.inductionOn f fun _ => rfl)
    (tensorHom_comp_tensorHom := by
      rintro _ _ _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
      exact _root_.Quotient.sound (Nonempty.intro (tensorCompIso f₁ g₁ f₂ g₂)))
    (associator_naturality := by
      rintro _ _ _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
      exact _root_.Quotient.sound (Nonempty.intro (compGraphIso _ _ ≪≫
        Span.mkIso (α_ _ _ _)
          (by
              show (α_ _ _ _).hom ≫ (f₁.l ⊗ₘ (f₂.l ⊗ₘ f₃.l)) ≫ (α_ _ _ _).inv =
                (f₁.l ⊗ₘ f₂.l) ⊗ₘ f₃.l
              rw [← associator_naturality_assoc, Iso.hom_inv_id, Category.comp_id])
          (associator_naturality _ _ _).symm ≪≫
        (graphCompIso (α_ _ _ _) _).symm)))
    (leftUnitor_naturality := by
      rintro _ _ ⟨f⟩
      exact _root_.Quotient.sound (Nonempty.intro (compGraphIso _ _ ≪≫
        Span.mkIso (λ_ _)
          (by
              show (λ_ _).hom ≫ f.l ≫ (λ_ _).inv = 𝟙 (𝟙_ C) ⊗ₘ f.l
              rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id, id_tensorHom])
          (by
            show (λ_ _).hom ≫ f.r = (𝟙 (𝟙_ C) ⊗ₘ f.r) ≫ (λ_ _).hom
            rw [id_tensorHom]; exact (leftUnitor_naturality _).symm) ≪≫
          (graphCompIso (λ_ _) _).symm)))
    (rightUnitor_naturality := by
      rintro _ _ ⟨f⟩
      exact _root_.Quotient.sound (Nonempty.intro (compGraphIso _ _ ≪≫
        Span.mkIso (ρ_ _)
          (by
              show (ρ_ _).hom ≫ f.l ≫ (ρ_ _).inv = f.l ⊗ₘ 𝟙 (𝟙_ C)
              rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id, tensorHom_id])
          (by
            show (ρ_ _).hom ≫ f.r = (f.r ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom
            rw [tensorHom_id]; exact (rightUnitor_naturality _).symm) ≪≫
          (graphCompIso (ρ_ _) _).symm)))
    (pentagon := fun W X Y Z => by
      have hg : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
          (graph.map f ⊗ₘ graph.map g : HoCorr.mk (X ⊗ X') ⟶ HoCorr.mk (Y ⊗ Y')) =
            graph.map (f ⊗ₘ g) := fun _ _ =>
        _root_.Quotient.sound (Nonempty.intro (Span.mkIso (Iso.refl _)
          ((Category.id_comp _).trans (id_tensorHom_id _ _).symm) (Category.id_comp _)))
      have h := congrArg (graph (C := C)).map (MonoidalCategory.pentagon W.obj X.obj Y.obj Z.obj)
      simp only [Functor.map_comp, ← id_tensorHom, ← tensorHom_id, ← hg] at h
      exact h)
    (triangle := fun X Y => by
      have hg : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
          (graph.map f ⊗ₘ graph.map g : HoCorr.mk (X ⊗ X') ⟶ HoCorr.mk (Y ⊗ Y')) =
            graph.map (f ⊗ₘ g) := fun _ _ =>
        _root_.Quotient.sound (Nonempty.intro (Span.mkIso (Iso.refl _)
          ((Category.id_comp _).trans (id_tensorHom_id _ _).symm) (Category.id_comp _)))
      have h := congrArg (graph (C := C)).map (MonoidalCategory.triangle X.obj Y.obj)
      simp only [Functor.map_comp, ← id_tensorHom, ← tensorHom_id, ← hg] at h
      exact h)

/-- The monoidal structure on `HoCorr` is symmetric, with braiding the class of `Span.braiding`, the
graph of the swap `X × Y ≅ Y × X`.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2, unnumbered.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
noncomputable instance symmetricCategory :
    SymmetricCategory (HoCorr (CorrespondenceClasses.all C)) where
  braiding X Y :=
    { hom := ⟦Span.braiding X.obj Y.obj⟧
      inv := ⟦Span.braiding Y.obj X.obj⟧
      hom_inv_id := (graph.map_comp _ _).symm.trans
        ((congrArg graph.map (swapIso X.obj Y.obj).hom_inv_id).trans (graph.map_id _))
      inv_hom_id := (graph.map_comp _ _).symm.trans
        ((congrArg graph.map (swapIso X.obj Y.obj).inv_hom_id).trans (graph.map_id _)) }
  braiding_naturality_right X := by
    intro Y Z f
    induction f using _root_.Quotient.inductionOn with | h f => ?_
    exact _root_.Quotient.sound (Nonempty.intro (compGraphIso _ _ ≪≫
      Span.mkIso (S' := ⟨_, (f.tensor (Span.id X.obj)).l ≫ (swapIso X.obj Y.obj).inv,
        (f.tensor (Span.id X.obj)).r, trivial, trivial⟩) (swapIso X.obj f.apex)
        (by
          show lift (snd X.obj f.apex) (fst X.obj f.apex) ≫ (f.l ⊗ₘ 𝟙 X.obj) ≫
            lift (snd _ _) (fst _ _) = 𝟙 X.obj ⊗ₘ f.l
          ext <;> simp only [tensorHom_id, id_tensorHom, comp_lift, whiskerRight_snd,
              whiskerRight_fst, lift_snd, lift_fst_assoc, lift_fst, whiskerLeft_fst,
              whiskerLeft_snd])
        (by
          show lift (snd X.obj f.apex) (fst X.obj f.apex) ≫ (f.r ⊗ₘ 𝟙 X.obj) =
            (𝟙 X.obj ⊗ₘ f.r) ≫ lift (snd _ _) (fst _ _)
          ext <;> simp only [tensorHom_id, id_tensorHom, lift_whiskerRight, lift_fst, lift_snd,
              comp_lift, whiskerLeft_snd, whiskerLeft_fst]) ≪≫
      (graphCompIso (swapIso _ _) _).symm))
  braiding_naturality_left := by
    intro X Y f Z
    induction f using _root_.Quotient.inductionOn with | h f => ?_
    exact _root_.Quotient.sound (Nonempty.intro (compGraphIso _ _ ≪≫
      Span.mkIso (S' := ⟨_, ((Span.id Z.obj).tensor f).l ≫ (swapIso X.obj Z.obj).inv,
        ((Span.id Z.obj).tensor f).r, trivial, trivial⟩) (swapIso f.apex Z.obj)
        (by
          show lift (snd f.apex Z.obj) (fst f.apex Z.obj) ≫ (𝟙 Z.obj ⊗ₘ f.l) ≫
            lift (snd _ _) (fst _ _) = f.l ⊗ₘ 𝟙 Z.obj
          ext <;> simp only [id_tensorHom, tensorHom_id, comp_lift, whiskerLeft_snd,
              whiskerLeft_fst, lift_snd_assoc, lift_fst, lift_snd, whiskerRight_fst,
              whiskerRight_snd])
        (by
          show lift (snd f.apex Z.obj) (fst f.apex Z.obj) ≫ (𝟙 Z.obj ⊗ₘ f.r) =
            (f.r ⊗ₘ 𝟙 Z.obj) ≫ lift (snd _ _) (fst _ _)
          ext <;> simp only [id_tensorHom, tensorHom_id, lift_whiskerLeft, lift_fst, lift_snd,
              comp_lift, whiskerRight_snd, whiskerRight_fst]) ≪≫
      (graphCompIso (swapIso _ _) _).symm))
  hexagon_forward X Y Z := by
    have hg : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
        (graph.map f ⊗ₘ graph.map g : HoCorr.mk (X ⊗ X') ⟶ HoCorr.mk (Y ⊗ Y')) =
          graph.map (f ⊗ₘ g) := fun _ _ =>
      _root_.Quotient.sound (Nonempty.intro (Span.mkIso (Iso.refl _)
        ((Category.id_comp _).trans (id_tensorHom_id _ _).symm) (Category.id_comp _)))
    have h : graph.map ((α_ X.obj Y.obj Z.obj).hom ≫ lift (snd _ _) (fst _ _) ≫
        (α_ Y.obj Z.obj X.obj).hom) = graph.map ((lift (snd _ _) (fst _ _) ⊗ₘ 𝟙 Z.obj) ≫
        (α_ Y.obj X.obj Z.obj).hom ≫ (𝟙 Y.obj ⊗ₘ lift (snd _ _) (fst _ _))) :=
      congrArg _ (by
        ext <;> simp only [Category.assoc, associator_hom_fst, associator_hom_snd_fst,
            associator_hom_snd_snd, lift_fst_assoc, tensorHom_id, id_tensorHom, whiskerLeft_fst,
            whiskerLeft_snd, whiskerRight_fst_assoc, whiskerRight_snd, comp_lift, lift_fst,
            lift_snd])
    simp only [Functor.map_comp, ← hg] at h
    exact h
  hexagon_reverse X Y Z := by
    have hg : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
        (graph.map f ⊗ₘ graph.map g : HoCorr.mk (X ⊗ X') ⟶ HoCorr.mk (Y ⊗ Y')) =
          graph.map (f ⊗ₘ g) := fun _ _ =>
      _root_.Quotient.sound (Nonempty.intro (Span.mkIso (Iso.refl _)
        ((Category.id_comp _).trans (id_tensorHom_id _ _).symm) (Category.id_comp _)))
    have h : graph.map ((α_ X.obj Y.obj Z.obj).inv ≫ lift (snd _ _) (fst _ _) ≫
        (α_ Z.obj X.obj Y.obj).inv) = graph.map ((𝟙 X.obj ⊗ₘ lift (snd _ _) (fst _ _)) ≫
        (α_ X.obj Z.obj Y.obj).inv ≫ (lift (snd _ _) (fst _ _) ⊗ₘ 𝟙 Y.obj)) :=
      congrArg _ (by
        ext <;> simp only [Category.assoc, associator_inv_fst_fst, associator_inv_fst_snd,
            associator_inv_snd, lift_fst, lift_snd, lift_snd_assoc, id_tensorHom, tensorHom_id,
            whiskerRight_fst, whiskerRight_snd, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst])
    simp only [Functor.map_comp, ← hg] at h
    exact h
  symmetry X Y := (graph.map_comp _ _).symm.trans
    ((congrArg graph.map (swapIso X.obj Y.obj).hom_inv_id).trans (graph.map_id _))

end HoCorr

end Monoidal

/-- A bivariant functor with base-change identities: `Φ : C → S` and `Φ^! : Cᵒᵖ → S` with the
same objects (no adjunction between them assumed) such that every Cartesian square
`IsPullback α₀ β₁ β₀ α₁` gives `Φ(β₁) ∘ Φ^!(α₀) = Φ^!(α₁) ∘ Φ(β₀)`; with `S` an ordinary category
the base-change isomorphisms are identities.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2.1, unnumbered.
Catalogue: ht-def-bivariant-functor-with-base-change-isomorphisms. -/
structure BivariantFunctor (C : Type u) [Category.{v} C] (S : Type u') [Category.{v'} S] where
  /-- The common value `Φ(c) = Φ^!(c)` on objects. -/
  obj : C → S
  /-- The covariant functor `Φ` on morphisms. -/
  map {X Y : C} (f : X ⟶ Y) : obj X ⟶ obj Y
  map_id (X : C) : map (𝟙 X) = 𝟙 (obj X)
  map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g
  /-- The contravariant functor `Φ^!` on morphisms. -/
  shriek {X Y : C} (f : X ⟶ Y) : obj Y ⟶ obj X
  shriek_id (X : C) : shriek (𝟙 X) = 𝟙 (obj X)
  shriek_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : shriek (f ≫ g) = shriek g ≫ shriek f
  /-- Base change: `Φ^!(α₀) ≫ Φ(β₁) = Φ(β₀) ≫ Φ^!(α₁)` for a Cartesian square. -/
  baseChange {X₀₁ X₀₀ X₁₁ X₁₀ : C} {α₀ : X₀₁ ⟶ X₀₀} {β₁ : X₀₁ ⟶ X₁₁} {β₀ : X₀₀ ⟶ X₁₀}
    {α₁ : X₁₁ ⟶ X₁₀} (h : IsPullback α₀ β₁ β₀ α₁) : shriek α₀ ≫ map β₁ = map β₀ ≫ shriek α₁

namespace BivariantFunctor

variable {S : Type u'} [Category.{v'} S] (Φ : BivariantFunctor C S)

/-- The covariant functor `Φ : C → S` of a bivariant functor.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2.1, unnumbered.
Catalogue: ht-def-bivariant-functor-with-base-change-isomorphisms. -/
@[simps]
def toFunctor : C ⥤ S where
  obj := Φ.obj
  map := Φ.map
  map_id := Φ.map_id
  map_comp := Φ.map_comp

/-- The contravariant functor `Φ^! : Cᵒᵖ → S` of a bivariant functor.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2.1, unnumbered.
Catalogue: ht-def-bivariant-functor-with-base-change-isomorphisms. -/
@[simps]
def shriekFunctor : Cᵒᵖ ⥤ S where
  obj X := Φ.obj X.unop
  map f := Φ.shriek f.unop
  map_id X := Φ.shriek_id X.unop
  map_comp f g := Φ.shriek_comp g.unop f.unop

/-- `Φ^corr : Corr(C) → S`, on the homotopy category of correspondences: `Φ(c)` on objects and
`Φ(α) ∘ Φ^!(β)` on a correspondence `c₀ ←β c₀₁ →α c₁`; base change makes it respect composition
and isomorphisms of correspondences.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, §2.1.1, unnumbered (end).
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
noncomputable def corr (K : CorrespondenceClasses C) : HoCorr K ⥤ S where
  obj X := Φ.obj X.obj
  map {X Y} := _root_.Quotient.lift
    (fun s : Span K.horiz K.vert X.obj Y.obj => Φ.shriek s.l ≫ Φ.map s.r)
    fun s t ⟨e⟩ => by
      have : IsIso e.hom.hom := ⟨e.inv.hom, by rw [← Span.comp_hom, e.hom_inv_id, Span.id_hom],
        by rw [← Span.comp_hom, e.inv_hom_id, Span.id_hom]⟩
      have key : Φ.shriek e.hom.hom ≫ Φ.map e.hom.hom = 𝟙 _ := by
        rw [Φ.baseChange (IsPullback.of_vert_isIso (fst := e.hom.hom) (snd := e.hom.hom)
          (f := 𝟙 _) (g := 𝟙 _) ⟨rfl⟩), Φ.map_id, Φ.shriek_id,
          Category.id_comp]
      rw [← e.hom.hom_l, ← e.hom.hom_r, Φ.shriek_comp, Φ.map_comp, Category.assoc,
        reassoc_of% key]
  map_id X := by
    change Φ.shriek (𝟙 X.obj) ≫ Φ.map (𝟙 X.obj) = _
    rw [Φ.shriek_id, Φ.map_id, Category.comp_id]
  map_comp := by
    rintro X Y Z ⟨s⟩ ⟨t⟩
    change Φ.shriek (pullback.fst s.r t.l ≫ s.l) ≫ Φ.map (pullback.snd s.r t.l ≫ t.r) =
      (Φ.shriek s.l ≫ Φ.map s.r) ≫ Φ.shriek t.l ≫ Φ.map t.r
    rw [Φ.shriek_comp, Φ.map_comp, Category.assoc, reassoc_of%
      (Φ.baseChange (IsPullback.of_hasPullback s.r t.l)), Category.assoc]

end BivariantFunctor

/-- The isomorphism relation on functors, as a relation on the morphisms of `Cat`.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, equation (2.3).
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
def Cat.isoRel : HomRel Cat.{w, w'} := fun _ _ F G => Nonempty (F ≅ G)

/-- The isomorphism relation on functors is a congruence on `Cat`: an equivalence relation on each
hom-type, preserved by whiskering on either side.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, equation (2.3).
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
instance Cat.congruence_isoRel : Congruence Cat.isoRel.{w, w'} where
  equivalence :=
    ⟨fun F => Nonempty.intro (Iso.refl F), fun h => Nonempty.elim h fun e => ⟨e.symm⟩,
      fun h h' => Nonempty.elim h fun e => Nonempty.elim h' fun e' => ⟨e ≪≫ e'⟩⟩
  comp_left f _ _ h := Nonempty.elim h fun e => Nonempty.intro (Bicategory.whiskerLeftIso f e)
  comp_right g h := Nonempty.elim h fun e => Nonempty.intro (Bicategory.whiskerRightIso e g)

/-- `Ho(1-Cat)`: categories, with isomorphism classes of functors as morphisms.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, equation (2.3).
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
abbrev Cat.Ho := CategoryTheory.Quotient Cat.isoRel.{w, w'}

namespace Pseudofunctor.IsLeftBeckChevalley

open Bicategory

variable {Φ : LocallyDiscrete (WideSubcategory (⊤ : MorphismProperty C)) ⥤ᵖ Cat.{w, w'}}
  (hΦ : Φ.IsLeftBeckChevalley ⊤ le_rfl)

include hΦ

/-- The chosen right adjoint `Φ^!(f)` of `Φ(f)` for a Beck–Chevalley functor `Φ : C → 1-Cat`.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, equation (2.3).
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
noncomputable def rightAdj {X Y : C} (f : X ⟶ Y) :
    Bicategory.RightAdjoint (Φ.map ((⊤ : MorphismProperty C).locHom f trivial)) :=
  haveI := hΦ.isLeftAdjoint f trivial
  getRightAdjoint _

/-- The bivariant functor `(Φ, Φ^!)` with values in `Ho(1-Cat)` of a Beck–Chevalley functor,
`Φ^!` the passage to right adjoints; base change is the invertibility of the mates.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, equation (2.3).
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
noncomputable def toBivariantFunctor : BivariantFunctor C Cat.Ho.{w, w'} where
  obj X := (Quotient.functor _).obj (Φ.obj (.mk ⟨X⟩))
  map f := (Quotient.functor _).map (Φ.map ((⊤ : MorphismProperty C).locHom f trivial))
  map_id X := (Quotient.sound _ ⟨Φ.mapId (.mk ⟨X⟩)⟩).trans (Functor.map_id _ _)
  map_comp f g := (Quotient.sound _ ⟨Φ.mapComp ((⊤ : MorphismProperty C).locHom f trivial)
    ((⊤ : MorphismProperty C).locHom g trivial)⟩).trans (Functor.map_comp _ _ _)
  shriek f := (Quotient.functor _).map (hΦ.rightAdj f).right
  shriek_id X := (Quotient.sound _ ⟨Bicategory.conjugateIsoEquiv (hΦ.rightAdj (𝟙 X)).adj
    (Bicategory.Adjunction.id _) (Φ.mapId (.mk ⟨X⟩)).symm⟩).trans (Functor.map_id _ _)
  shriek_comp f g := (Quotient.sound _ ⟨Bicategory.conjugateIsoEquiv (hΦ.rightAdj (f ≫ g)).adj
    ((hΦ.rightAdj f).adj.comp (hΦ.rightAdj g).adj)
    (Φ.mapComp ((⊤ : MorphismProperty C).locHom f trivial)
      ((⊤ : MorphismProperty C).locHom g trivial)).symm⟩).trans
      (Functor.map_comp _ _ _)
  baseChange {_ _ _ _ α₀ _ _ α₁} h := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact Quotient.sound _ ⟨@asIso _ _ _ _ _ (hΦ.isBeckChevalley h trivial trivial trivial
      trivial _ _ (hΦ.rightAdj α₀).adj (hΦ.rightAdj α₁).adj)⟩

/-- `Φ^corr : HoCorr K → Ho(1-Cat)` of the bivariant functor `(Φ, Φ^!)` of a Beck–Chevalley
`Φ : C → 1-Cat`, `Φ^!` the passage to right adjoints. This is the shadow in `Ho(1-Cat)` of the
value of GR's functor (2.3) at `Φ`, not (2.3) itself: (2.3) takes values in pseudofunctors
`Corr(C) → 1-Cat`, and is not realised here.
See more: Gaitsgory–Rozenblyum, vol. I, Introduction, equation (2.3).
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
noncomputable def corr (K : CorrespondenceClasses C) : HoCorr K ⥤ Cat.Ho.{w, w'} :=
  hΦ.toBivariantFunctor.corr K

end Pseudofunctor.IsLeftBeckChevalley

end CategoryTheory
