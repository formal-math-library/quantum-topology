import Canon.CategoryTheory.Monoidal.Fusion.Examples


universe u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Groupoid


section Preserves

variable {C D : Type*} [Category C] [Category D]

noncomputable def descOfPreserves (F : C ⥤ D) {β : Type} (f : β → C) [HasCoproduct f]
    [PreservesColimit (Discrete.functor f) F] {T : D} (φ : ∀ b, F.obj (f b) ⟶ T) :
    F.obj (∐ f) ⟶ T :=
  (isColimitOfPreserves F (colimit.isColimit (Discrete.functor f))).desc
    (Cocone.mk T (Discrete.natTrans fun b => φ b.as))


@[reassoc]
theorem map_ι_descOfPreserves (F : C ⥤ D) {β : Type} (f : β → C) [HasCoproduct f]
    [PreservesColimit (Discrete.functor f) F] {T : D} (φ : ∀ b, F.obj (f b) ⟶ T) (b : β) :
    F.map (Sigma.ι f b) ≫ descOfPreserves F f φ = φ b :=
  (isColimitOfPreserves F (colimit.isColimit (Discrete.functor f))).fac _ ⟨b⟩

theorem hom_ext_of_preserves (F : C ⥤ D) {β : Type} (f : β → C) [HasCoproduct f]
    [PreservesColimit (Discrete.functor f) F] {T : D} (a b : F.obj (∐ f) ⟶ T)
    (h : ∀ j, F.map (Sigma.ι f j) ≫ a = F.map (Sigma.ι f j) ≫ b) : a = b :=
  (isColimitOfPreserves F (colimit.isColimit (Discrete.functor f))).hom_ext fun ⟨j⟩ => h j

end Preserves

variable {k : Type u} [Field k] {G : Type} [Groupoid.{0} G] [Finite G] [∀ x y : G, Finite (x ⟶ y)]

abbrev convSummand (V W : GradedVec k G) {x z : G} (f : x ⟶ z) :
    {p : Σ y : G, (x ⟶ y) × (y ⟶ z) // p.2.1 ≫ p.2.2 = f} → FGModuleCat.{u} k :=
  fun p => V ⟨_, _, p.1.2.2⟩ ⊗ W ⟨_, _, p.1.2.1⟩

noncomputable abbrev ιConv (V W : GradedVec k G) {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z)
    (hf : h ≫ g = f) : V ⟨y, z, g⟩ ⊗ W ⟨x, y, h⟩ ⟶ convolution V W ⟨x, z, f⟩ :=
  Sigma.ι (convSummand V W f) ⟨⟨y, h, g⟩, hf⟩

noncomputable def convolutionUnitIso (a : Arrows G)
    (ha : a ∈ Set.range fun x : G => (⟨x, x, 𝟙 x⟩ : Arrows G)) :
    (convolutionUnit : GradedVec k G) a ≅ 𝟙_ (FGModuleCat.{u} k) :=
  eqToIso (by simp only [convolutionUnit, ha, ↓reduceIte])

open Classical in
noncomputable def convolutionUnitCounit (a : Arrows G) :
    (convolutionUnit : GradedVec k G) a ⟶ 𝟙_ (FGModuleCat.{u} k) :=
  if ha : a ∈ Set.range fun x : G => (⟨x, x, 𝟙 x⟩ : Arrows G) then (convolutionUnitIso a ha).hom
  else 0

section Summands

variable {V W : GradedVec k G} {x z : G} {f : x ⟶ z} {T : FGModuleCat.{u} k}

noncomputable def convDesc
    (φ : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y), h ≫ g = f → (V ⟨y, z, g⟩ ⊗ W ⟨x, y, h⟩ ⟶ T)) :
    convolution V W ⟨x, z, f⟩ ⟶ T :=
  Sigma.desc (f := convSummand V W f) fun p => φ p.1.1 p.1.2.2 p.1.2.1 p.2


@[reassoc]
theorem ιConv_convDesc
    (φ : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y), h ≫ g = f → (V ⟨y, z, g⟩ ⊗ W ⟨x, y, h⟩ ⟶ T))
    {y : G} (g : y ⟶ z) (h : x ⟶ y) (hf : h ≫ g = f) :
    ιConv V W g h f hf ≫ convDesc φ = φ y g h hf :=
  Sigma.ι_desc (f := convSummand V W f) _ _

theorem convolution_ext {a b : convolution V W ⟨x, z, f⟩ ⟶ T}
    (H : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y) (hf : h ≫ g = f),
      ιConv V W g h f hf ≫ a = ιConv V W g h f hf ≫ b) : a = b :=
  Sigma.hom_ext _ _ fun ⟨⟨y, h, g⟩, hf⟩ => H y g h hf


noncomputable def convDescRight (X : FGModuleCat.{u} k)
    (φ : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y), h ≫ g = f → ((V ⟨y, z, g⟩ ⊗ W ⟨x, y, h⟩) ⊗ X ⟶ T)) :
    convolution V W ⟨x, z, f⟩ ⊗ X ⟶ T :=
  descOfPreserves (tensorRight X) (convSummand V W f) fun p => φ p.1.1 p.1.2.2 p.1.2.1 p.2


@[reassoc]
theorem ιConv_whiskerRight_convDescRight (X : FGModuleCat.{u} k)
    (φ : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y), h ≫ g = f → ((V ⟨y, z, g⟩ ⊗ W ⟨x, y, h⟩) ⊗ X ⟶ T))
    {y : G} (g : y ⟶ z) (h : x ⟶ y) (hf : h ≫ g = f) :
    ιConv V W g h f hf ▷ X ≫ convDescRight X φ = φ y g h hf :=
  map_ι_descOfPreserves (tensorRight X) (convSummand V W f) _ _

theorem convolution_whiskerRight_ext {X : FGModuleCat.{u} k}
    {a b : convolution V W ⟨x, z, f⟩ ⊗ X ⟶ T}
    (H : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y) (hf : h ≫ g = f),
      ιConv V W g h f hf ▷ X ≫ a = ιConv V W g h f hf ▷ X ≫ b) : a = b :=
  hom_ext_of_preserves (tensorRight X) (convSummand V W f) a b fun ⟨⟨y, h, g⟩, hf⟩ => H y g h hf


noncomputable def convDescLeft (X : FGModuleCat.{u} k)
    (φ : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y), h ≫ g = f → (X ⊗ (V ⟨y, z, g⟩ ⊗ W ⟨x, y, h⟩) ⟶ T)) :
    X ⊗ convolution V W ⟨x, z, f⟩ ⟶ T :=
  descOfPreserves (tensorLeft X) (convSummand V W f) fun p => φ p.1.1 p.1.2.2 p.1.2.1 p.2


@[reassoc]
theorem whiskerLeft_ιConv_convDescLeft (X : FGModuleCat.{u} k)
    (φ : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y), h ≫ g = f → (X ⊗ (V ⟨y, z, g⟩ ⊗ W ⟨x, y, h⟩) ⟶ T))
    {y : G} (g : y ⟶ z) (h : x ⟶ y) (hf : h ≫ g = f) :
    X ◁ ιConv V W g h f hf ≫ convDescLeft X φ = φ y g h hf :=
  map_ι_descOfPreserves (tensorLeft X) (convSummand V W f) _ _

theorem convolution_whiskerLeft_ext {X : FGModuleCat.{u} k}
    {a b : X ⊗ convolution V W ⟨x, z, f⟩ ⟶ T}
    (H : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y) (hf : h ≫ g = f),
      X ◁ ιConv V W g h f hf ≫ a = X ◁ ιConv V W g h f hf ≫ b) : a = b :=
  hom_ext_of_preserves (tensorLeft X) (convSummand V W f) a b fun ⟨⟨y, h, g⟩, hf⟩ => H y g h hf

theorem convolution_whiskerRight_whiskerRight_ext {X Y : FGModuleCat.{u} k}
    {a b : (convolution V W ⟨x, z, f⟩ ⊗ X) ⊗ Y ⟶ T}
    (H : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y) (hf : h ≫ g = f),
      (ιConv V W g h f hf ▷ X) ▷ Y ≫ a = (ιConv V W g h f hf ▷ X) ▷ Y ≫ b) : a = b :=
  hom_ext_of_preserves (tensorRight X ⋙ tensorRight Y) (convSummand V W f) a b
    fun ⟨⟨y, h, g⟩, hf⟩ => H y g h hf

end Summands

section TensorHom


noncomputable def convolutionTensorHom {V V' W W' : GradedVec k G} (φ : V ⟶ V') (ψ : W ⟶ W') :
    convolution V W ⟶ convolution V' W' := fun a =>
  Limits.Sigma.map (f := convSummand V W a.2.2) (g := convSummand V' W' a.2.2)
    fun p => φ ⟨_, _, p.1.2.2⟩ ⊗ₘ ψ ⟨_, _, p.1.2.1⟩



@[reassoc]
theorem ιConv_convolutionTensorHom {V V' W W' : GradedVec k G} (φ : V ⟶ V') (ψ : W ⟶ W')
    {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z) (hf : h ≫ g = f) :
    ιConv V W g h f hf ≫ convolutionTensorHom φ ψ ⟨x, z, f⟩ =
      (φ ⟨y, z, g⟩ ⊗ₘ ψ ⟨x, y, h⟩) ≫ ιConv V' W' g h f hf :=
  Limits.Sigma.ι_map (f := convSummand V W f) (g := convSummand V' W' f) _ _


theorem convolution_hom_ext' {V W T : GradedVec k G} {a b : convolution V W ⟶ T}
    (H : ∀ (x y z : G) (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z) (hf : h ≫ g = f),
      ιConv V W g h f hf ≫ a ⟨x, z, f⟩ = ιConv V W g h f hf ≫ b ⟨x, z, f⟩) : a = b :=
  GradedObject.hom_ext _ _ fun ⟨x, z, f⟩ => convolution_ext fun y g h hf => H x y z g h f hf

end TensorHom

section Associator

variable (V W X : GradedVec k G)

noncomputable def ιConv₃ {x w y z : G} (a : y ⟶ z) (b : w ⟶ y) (c : x ⟶ w) (e : w ⟶ z)
    (he : b ≫ a = e) (f : x ⟶ z) (hf : c ≫ e = f) :
    (V ⟨y, z, a⟩ ⊗ W ⟨w, y, b⟩) ⊗ X ⟨x, w, c⟩ ⟶ convolution (convolution V W) X ⟨x, z, f⟩ :=
  ιConv V W a b e he ▷ X ⟨x, w, c⟩ ≫ ιConv (convolution V W) X e c f hf

noncomputable def ιConv₃' {x w y z : G} (a : y ⟶ z) (b : w ⟶ y) (c : x ⟶ w) (e : x ⟶ y)
    (he : c ≫ b = e) (f : x ⟶ z) (hf : e ≫ a = f) :
    V ⟨y, z, a⟩ ⊗ (W ⟨w, y, b⟩ ⊗ X ⟨x, w, c⟩) ⟶ convolution V (convolution W X) ⟨x, z, f⟩ :=
  V ⟨y, z, a⟩ ◁ ιConv W X b c e he ≫ ιConv V (convolution W X) a e f hf


variable {V W X} in
theorem convolution₃_ext {x z : G} {f : x ⟶ z} {T : FGModuleCat.{u} k}
    {φ ψ : convolution (convolution V W) X ⟨x, z, f⟩ ⟶ T}
    (H : ∀ (w y : G) (a : y ⟶ z) (b : w ⟶ y) (c : x ⟶ w) (e : w ⟶ z) (he : b ≫ a = e)
      (hf : c ≫ e = f), ιConv₃ V W X a b c e he f hf ≫ φ = ιConv₃ V W X a b c e he f hf ≫ ψ) :
    φ = ψ :=
  convolution_ext fun w e c hf => convolution_whiskerRight_ext fun y a b he => by
    simpa only [ιConv₃, Category.assoc] using H w y a b c e he hf

variable {V W X} in
theorem convolution₃'_ext {x z : G} {f : x ⟶ z} {T : FGModuleCat.{u} k}
    {φ ψ : convolution V (convolution W X) ⟨x, z, f⟩ ⟶ T}
    (H : ∀ (w y : G) (a : y ⟶ z) (b : w ⟶ y) (c : x ⟶ w) (e : x ⟶ y) (he : c ≫ b = e)
      (hf : e ≫ a = f), ιConv₃' V W X a b c e he f hf ≫ φ = ιConv₃' V W X a b c e he f hf ≫ ψ) :
    φ = ψ :=
  convolution_ext fun y a e hf => convolution_whiskerLeft_ext fun w b c he => by
    simpa only [ιConv₃', Category.assoc] using H w y a b c e he hf


noncomputable def associatorHomApp {x z : G} (f : x ⟶ z) :
    convolution (convolution V W) X ⟨x, z, f⟩ ⟶ convolution V (convolution W X) ⟨x, z, f⟩ :=
  convDesc fun _ e c hf => convDescRight _ fun _ a b he =>
    (α_ _ _ _).hom ≫ ιConv₃' V W X a b c (c ≫ b) rfl f (by rw [Category.assoc, he, hf])

noncomputable def associatorInvApp {x z : G} (f : x ⟶ z) :
    convolution V (convolution W X) ⟨x, z, f⟩ ⟶ convolution (convolution V W) X ⟨x, z, f⟩ :=
  convDesc fun _ a e hf => convDescLeft _ fun _ b c he =>
    (α_ _ _ _).inv ≫ ιConv₃ V W X a b c (b ≫ a) rfl f (by rw [← Category.assoc, he, hf])


@[reassoc]
theorem ιConv₃_associatorHomApp {x w y z : G} (a : y ⟶ z) (b : w ⟶ y) (c : x ⟶ w) (e : w ⟶ z)
    (he : b ≫ a = e) (f : x ⟶ z) (hf : c ≫ e = f) (e' : x ⟶ y) (he' : c ≫ b = e')
    (hf' : e' ≫ a = f) :
    ιConv₃ V W X a b c e he f hf ≫ associatorHomApp V W X f =
      (α_ _ _ _).hom ≫ ιConv₃' V W X a b c e' he' f hf' := by
  subst he'
  rw [ιConv₃, Category.assoc, associatorHomApp, ιConv_convDesc,
    ιConv_whiskerRight_convDescRight]

@[reassoc]
theorem ιConv₃'_associatorInvApp {x w y z : G} (a : y ⟶ z) (b : w ⟶ y) (c : x ⟶ w) (e : x ⟶ y)
    (he : c ≫ b = e) (f : x ⟶ z) (hf : e ≫ a = f) (e' : w ⟶ z) (he' : b ≫ a = e')
    (hf' : c ≫ e' = f) :
    ιConv₃' V W X a b c e he f hf ≫ associatorInvApp V W X f =
      (α_ _ _ _).inv ≫ ιConv₃ V W X a b c e' he' f hf' := by
  subst he'
  rw [ιConv₃', Category.assoc, associatorInvApp, ιConv_convDesc,
    whiskerLeft_ιConv_convDescLeft]



noncomputable def convolutionAssociator :
    convolution (convolution V W) X ≅ convolution V (convolution W X) :=
  GradedObject.isoMk _ _ fun a =>
    { hom := associatorHomApp V W X a.2.2
      inv := associatorInvApp V W X a.2.2
      hom_inv_id := convolution₃_ext fun _ _ a b c e he hf => by
        rw [ιConv₃_associatorHomApp_assoc V W X a b c e he _ hf (c ≫ b) rfl
            (by rw [Category.assoc, he, hf]),
          ιConv₃'_associatorInvApp V W X a b c _ rfl _ _ e he hf,
          Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := convolution₃'_ext fun _ _ a b c e he hf => by
        rw [ιConv₃'_associatorInvApp_assoc V W X a b c e he _ hf (b ≫ a) rfl
            (by rw [← Category.assoc, he, hf]),
          ιConv₃_associatorHomApp V W X a b c _ rfl _ _ e he hf,
          Iso.inv_hom_id_assoc, Category.comp_id] }


end Associator

section Unitors

variable (X : GradedVec k G)


omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
theorem isZero_convolutionUnit {y z : G} (g : y ⟶ z)
    (hg : (⟨y, z, g⟩ : Arrows G) ∉ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G)) :
    IsZero ((convolutionUnit : GradedVec k G) ⟨y, z, g⟩) := by
  rw [convolutionUnit, if_neg hg]
  exact initialIsInitial.isZero

theorem isZero_tensor_of_left {A : FGModuleCat.{u} k} (hA : IsZero A) (B : FGModuleCat.{u} k) :
    IsZero (A ⊗ B) :=
  (IsZero.iff_id_eq_zero _).2 (by
    rw [← id_whiskerRight, hA.eq_of_src (𝟙 _) 0, MonoidalPreadditive.zero_whiskerRight])

theorem isZero_tensor_of_right (A : FGModuleCat.{u} k) {B : FGModuleCat.{u} k} (hB : IsZero B) :
    IsZero (A ⊗ B) :=
  (IsZero.iff_id_eq_zero _).2 (by
    rw [← MonoidalCategory.whiskerLeft_id, hB.eq_of_src (𝟙 _) 0,
      MonoidalPreadditive.whiskerLeft_zero])


open Classical in
noncomputable def leftUnitorSummand {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z)
    (hf : h ≫ g = f) : (convolutionUnit : GradedVec k G) ⟨y, z, g⟩ ⊗ X ⟨x, y, h⟩ ⟶ X ⟨x, z, f⟩ :=
  if hg : (⟨y, z, g⟩ : Arrows G) ∈ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G) then
    (convolutionUnitIso _ hg).hom ▷ X ⟨x, y, h⟩ ≫ (λ_ _).hom ≫ eqToHom (congrArg X (by
      obtain ⟨t, ht⟩ := hg
      cases ht
      rw [← hf, Category.comp_id]))
  else 0

open Classical in
noncomputable def rightUnitorSummand {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z)
    (hf : h ≫ g = f) : X ⟨y, z, g⟩ ⊗ (convolutionUnit : GradedVec k G) ⟨x, y, h⟩ ⟶ X ⟨x, z, f⟩ :=
  if hh : (⟨x, y, h⟩ : Arrows G) ∈ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G) then
    X ⟨y, z, g⟩ ◁ (convolutionUnitIso _ hh).hom ≫ (ρ_ _).hom ≫ eqToHom (congrArg X (by
      obtain ⟨t, ht⟩ := hh
      cases ht
      rw [← hf, Category.id_comp]))
  else 0


omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
theorem leftUnitorSummand_id {x y : G} (h : x ⟶ y) (hf : h ≫ 𝟙 y = h) :
    leftUnitorSummand X (𝟙 y) h h hf =
      (convolutionUnitIso ⟨y, y, 𝟙 y⟩ ⟨y, rfl⟩).hom ▷ X ⟨x, y, h⟩ ≫ (λ_ _).hom := by
  rw [leftUnitorSummand, dif_pos ⟨y, rfl⟩, eqToHom_refl, Category.comp_id]


omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
theorem leftUnitorSummand_of_not_mem {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z)
    (hf : h ≫ g = f)
    (hg : (⟨y, z, g⟩ : Arrows G) ∉ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G)) :
    leftUnitorSummand X g h f hf = 0 := by
  rw [leftUnitorSummand, dif_neg hg]


omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
theorem rightUnitorSummand_id {x z : G} (g : x ⟶ z) (hf : 𝟙 x ≫ g = g) :
    rightUnitorSummand X g (𝟙 x) g hf =
      X ⟨x, z, g⟩ ◁ (convolutionUnitIso ⟨x, x, 𝟙 x⟩ ⟨x, rfl⟩).hom ≫ (ρ_ _).hom := by
  rw [rightUnitorSummand, dif_pos ⟨x, rfl⟩, eqToHom_refl, Category.comp_id]


omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
theorem rightUnitorSummand_of_not_mem {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z)
    (hf : h ≫ g = f)
    (hh : (⟨x, y, h⟩ : Arrows G) ∉ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G)) :
    rightUnitorSummand X g h f hf = 0 := by
  rw [rightUnitorSummand, dif_neg hh]


noncomputable def leftUnitorHomApp {x z : G} (f : x ⟶ z) :
    convolution convolutionUnit X ⟨x, z, f⟩ ⟶ X ⟨x, z, f⟩ :=
  convDesc fun _ g h hf => leftUnitorSummand X g h f hf

noncomputable def leftUnitorInvApp {x z : G} (f : x ⟶ z) :
    X ⟨x, z, f⟩ ⟶ convolution convolutionUnit X ⟨x, z, f⟩ :=
  (λ_ _).inv ≫ (convolutionUnitIso ⟨z, z, 𝟙 z⟩ ⟨z, rfl⟩).inv ▷ X ⟨x, z, f⟩ ≫
    ιConv convolutionUnit X (𝟙 z) f f (Category.comp_id f)

noncomputable def rightUnitorHomApp {x z : G} (f : x ⟶ z) :
    convolution X convolutionUnit ⟨x, z, f⟩ ⟶ X ⟨x, z, f⟩ :=
  convDesc fun _ g h hf => rightUnitorSummand X g h f hf

noncomputable def rightUnitorInvApp {x z : G} (f : x ⟶ z) :
    X ⟨x, z, f⟩ ⟶ convolution X convolutionUnit ⟨x, z, f⟩ :=
  (ρ_ _).inv ≫ X ⟨x, z, f⟩ ◁ (convolutionUnitIso ⟨x, x, 𝟙 x⟩ ⟨x, rfl⟩).inv ≫
    ιConv X convolutionUnit f (𝟙 x) f (Category.id_comp f)


@[reassoc]
theorem ιConv_leftUnitorHomApp {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z)
    (hf : h ≫ g = f) :
    ιConv convolutionUnit X g h f hf ≫ leftUnitorHomApp X f = leftUnitorSummand X g h f hf :=
  ιConv_convDesc _ g h hf

@[reassoc]
theorem ιConv_rightUnitorHomApp {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z)
    (hf : h ≫ g = f) :
    ιConv X convolutionUnit g h f hf ≫ rightUnitorHomApp X f = rightUnitorSummand X g h f hf :=
  ιConv_convDesc _ g h hf



noncomputable def convolutionLeftUnitor : convolution convolutionUnit X ≅ X :=
  GradedObject.isoMk _ _ fun a =>
    { hom := leftUnitorHomApp X a.2.2
      inv := leftUnitorInvApp X a.2.2
      hom_inv_id := convolution_ext fun y g h hf => by
        by_cases hg : (⟨y, a.2.1, g⟩ : Arrows G) ∈ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G)
        · obtain ⟨a, b, f⟩ := a
          dsimp only at h hf hg ⊢
          obtain ⟨t, ht⟩ := hg
          cases ht
          obtain rfl : h = f := by rw [← hf, Category.comp_id]
          rw [ιConv_leftUnitorHomApp_assoc, leftUnitorSummand_id, leftUnitorInvApp,
            Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Category.comp_id]
        · exact (isZero_tensor_of_left (isZero_convolutionUnit g hg) _).eq_of_src _ _
      inv_hom_id := by
        rw [leftUnitorInvApp, Category.assoc, Category.assoc, ιConv_leftUnitorHomApp,
          leftUnitorSummand_id, inv_hom_whiskerRight_assoc, Iso.inv_hom_id] }

noncomputable def convolutionRightUnitor : convolution X convolutionUnit ≅ X :=
  GradedObject.isoMk _ _ fun a =>
    { hom := rightUnitorHomApp X a.2.2
      inv := rightUnitorInvApp X a.2.2
      hom_inv_id := convolution_ext fun y g h hf => by
        by_cases hh : (⟨a.1, y, h⟩ : Arrows G) ∈ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G)
        · obtain ⟨a, b, f⟩ := a
          dsimp only at g hf hh ⊢
          obtain ⟨t, ht⟩ := hh
          cases ht
          obtain rfl : g = f := by rw [← hf, Category.id_comp]
          rw [ιConv_rightUnitorHomApp_assoc, rightUnitorSummand_id, rightUnitorInvApp,
            Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Category.comp_id]
        · exact (isZero_tensor_of_right _ (isZero_convolutionUnit h hh)).eq_of_src _ _
      inv_hom_id := by
        rw [rightUnitorInvApp, Category.assoc, Category.assoc, ιConv_rightUnitorHomApp,
          rightUnitorSummand_id, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id] }

end Unitors


section Monoidal

variable (k G) in
noncomputable instance convolutionMonoidalCategoryStruct :
    MonoidalCategoryStruct (GradedVec k G) where
  tensorObj := convolution
  whiskerLeft X _ _ ψ := convolutionTensorHom (𝟙 X) ψ
  whiskerRight φ Y := convolutionTensorHom φ (𝟙 Y)
  tensorHom := convolutionTensorHom
  tensorUnit := convolutionUnit
  associator := convolutionAssociator
  leftUnitor := convolutionLeftUnitor
  rightUnitor := convolutionRightUnitor



@[reassoc]
theorem ιConv_tensorHom {V V' W W' : GradedVec k G} (φ : V ⟶ V') (ψ : W ⟶ W')
    {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z) (hf : h ≫ g = f) :
    ιConv V W g h f hf ≫ (φ ⊗ₘ ψ) ⟨x, z, f⟩ = (φ ⟨y, z, g⟩ ⊗ₘ ψ ⟨x, y, h⟩) ≫ ιConv V' W' g h f hf :=
  ιConv_convolutionTensorHom φ ψ g h f hf


@[reassoc]
theorem ιConv_whiskerLeft (V : GradedVec k G) {W W' : GradedVec k G} (ψ : W ⟶ W')
    {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z) (hf : h ≫ g = f) :
    ιConv V W g h f hf ≫ (V ◁ ψ) ⟨x, z, f⟩ = V ⟨y, z, g⟩ ◁ ψ ⟨x, y, h⟩ ≫ ιConv V W' g h f hf := by
  rw [← id_tensorHom]
  exact (ιConv_convolutionTensorHom (𝟙 V) ψ g h f hf).trans (by
    rw [GradedObject.categoryOfGradedObjects_id, id_tensorHom])

@[reassoc]
theorem ιConv_whiskerRight {V V' : GradedVec k G} (φ : V ⟶ V') (W : GradedVec k G)
    {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z) (hf : h ≫ g = f) :
    ιConv V W g h f hf ≫ (φ ▷ W) ⟨x, z, f⟩ = φ ⟨y, z, g⟩ ▷ W ⟨x, y, h⟩ ≫ ιConv V' W g h f hf := by
  exact (ιConv_convolutionTensorHom φ (𝟙 W) g h f hf).trans (by
    rw [GradedObject.categoryOfGradedObjects_id, tensorHom_id])


@[reassoc]
theorem ιConv₃_associator_hom (V W X : GradedVec k G) {x w y z : G} (a : y ⟶ z) (b : w ⟶ y)
    (c : x ⟶ w) (e : w ⟶ z) (he : b ≫ a = e) (f : x ⟶ z) (hf : c ≫ e = f) (e' : x ⟶ y)
    (he' : c ≫ b = e') (hf' : e' ≫ a = f) :
    ιConv₃ V W X a b c e he f hf ≫ (α_ V W X).hom ⟨x, z, f⟩ =
      (α_ _ _ _).hom ≫ ιConv₃' V W X a b c e' he' f hf' :=
  ιConv₃_associatorHomApp V W X a b c e he f hf e' he' hf'


@[reassoc]
theorem ιConv₃_tensorHom {V V' W W' X X' : GradedVec k G} (φ₁ : V ⟶ V') (φ₂ : W ⟶ W')
    (φ₃ : X ⟶ X') {x w y z : G} (a : y ⟶ z) (b : w ⟶ y) (c : x ⟶ w) (e : w ⟶ z)
    (he : b ≫ a = e) (f : x ⟶ z) (hf : c ≫ e = f) :
    ιConv₃ V W X a b c e he f hf ≫ ((φ₁ ⊗ₘ φ₂) ⊗ₘ φ₃) ⟨x, z, f⟩ =
      ((φ₁ ⟨y, z, a⟩ ⊗ₘ φ₂ ⟨w, y, b⟩) ⊗ₘ φ₃ ⟨x, w, c⟩) ≫ ιConv₃ V' W' X' a b c e he f hf := by
  simp only [ιConv₃, Category.assoc, ιConv_tensorHom, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, ιConv_tensorHom, Category.id_comp, Category.comp_id]
  rfl

@[reassoc]
theorem ιConv₃'_tensorHom {V V' W W' X X' : GradedVec k G} (φ₁ : V ⟶ V') (φ₂ : W ⟶ W')
    (φ₃ : X ⟶ X') {x w y z : G} (a : y ⟶ z) (b : w ⟶ y) (c : x ⟶ w) (e : x ⟶ y)
    (he : c ≫ b = e) (f : x ⟶ z) (hf : e ≫ a = f) :
    ιConv₃' V W X a b c e he f hf ≫ (φ₁ ⊗ₘ (φ₂ ⊗ₘ φ₃)) ⟨x, z, f⟩ =
      (φ₁ ⟨y, z, a⟩ ⊗ₘ (φ₂ ⟨w, y, b⟩ ⊗ₘ φ₃ ⟨x, w, c⟩)) ≫ ιConv₃' V' W' X' a b c e he f hf := by
  simp only [ιConv₃', Category.assoc, ιConv_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, ιConv_tensorHom, Category.id_comp, Category.comp_id]
  rfl

@[reassoc]
theorem ιConv₃'_whiskerLeft (V W X : GradedVec k G) {Y : GradedVec k G}
    (φ : convolution W X ⟶ Y) {x w y z : G} (a : y ⟶ z) (b : w ⟶ y) (c : x ⟶ w) (e : x ⟶ y)
    (he : c ≫ b = e) (f : x ⟶ z) (hf : e ≫ a = f) :
    ιConv₃' V W X a b c e he f hf ≫ (V ◁ φ) ⟨x, z, f⟩ =
      V ⟨y, z, a⟩ ◁ (ιConv W X b c e he ≫ φ ⟨x, y, e⟩) ≫ ιConv V Y a e f hf := by
  rw [ιConv₃', Category.assoc, ιConv_whiskerLeft, MonoidalCategory.whiskerLeft_comp_assoc]

@[reassoc]
theorem ιConv₃_whiskerRight (V W X : GradedVec k G) {Y : GradedVec k G}
    (φ : convolution V W ⟶ Y) {x w y z : G} (a : y ⟶ z) (b : w ⟶ y) (c : x ⟶ w) (e : w ⟶ z)
    (he : b ≫ a = e) (f : x ⟶ z) (hf : c ≫ e = f) :
    ιConv₃ V W X a b c e he f hf ≫ (φ ▷ X) ⟨x, z, f⟩ =
      (ιConv V W a b e he ≫ φ ⟨w, z, e⟩) ▷ X ⟨x, w, c⟩ ≫ ιConv Y X e c f hf := by
  rw [ιConv₃, Category.assoc, ιConv_whiskerRight, comp_whiskerRight_assoc]

@[reassoc]
theorem ιConv₃'_whiskerRight_ιConv (V W X Y : GradedVec k G) {u x w y z : G} (a : y ⟶ z)
    (b : w ⟶ y) (c : u ⟶ w) (e : u ⟶ y) (he : c ≫ b = e) (g : u ⟶ z) (hg : e ≫ a = g)
    (d : x ⟶ u) (f : x ⟶ z) (hf : d ≫ g = f) :
    ιConv₃' V W X a b c e he g hg ▷ Y ⟨x, u, d⟩ ≫
        ιConv (convolution V (convolution W X)) Y g d f hf =
      (V ⟨y, z, a⟩ ◁ ιConv W X b c e he) ▷ Y ⟨x, u, d⟩ ≫
        ιConv₃ V (convolution W X) Y a e d g hg f hf := by
  rw [ιConv₃', ιConv₃, comp_whiskerRight, Category.assoc]

theorem convolution₄_ext {V W X Y : GradedVec k G} {x z : G} {f : x ⟶ z} {T : FGModuleCat.{u} k}
    {φ ψ : convolution (convolution (convolution V W) X) Y ⟨x, z, f⟩ ⟶ T}
    (H : ∀ (u w y : G) (a : y ⟶ z) (b : w ⟶ y) (c : u ⟶ w) (d : x ⟶ u) (e : w ⟶ z)
      (he : b ≫ a = e) (g : u ⟶ z) (hg : c ≫ e = g) (hf : d ≫ g = f),
      ιConv₃ V W X a b c e he g hg ▷ Y ⟨x, u, d⟩ ≫ ιConv _ Y g d f hf ≫ φ =
        ιConv₃ V W X a b c e he g hg ▷ Y ⟨x, u, d⟩ ≫ ιConv _ Y g d f hf ≫ ψ) : φ = ψ :=
  convolution_ext fun u g d hf => convolution_whiskerRight_ext fun w e c hg =>
    convolution_whiskerRight_whiskerRight_ext fun y a b he => by
      simpa only [ιConv₃, comp_whiskerRight, Category.assoc] using H u w y a b c d e he g hg hf


theorem tensorObj_def (V W : GradedVec k G) : V ⊗ W = convolution V W :=
  rfl

theorem tensorUnit_def : 𝟙_ (GradedVec k G) = convolutionUnit :=
  rfl

omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
theorem add_hom_apply {V W : GradedVec k G} (φ ψ : V ⟶ W) (a : Arrows G) :
    (φ + ψ) a = φ a + ψ a :=
  rfl

omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
theorem smul_hom_apply {V W : GradedVec k G} (r : k) (φ : V ⟶ W) (a : Arrows G) :
    (r • φ) a = r • φ a :=
  rfl


omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
theorem mem_range_id {x : G} {e : x ⟶ x} (he : e = 𝟙 x) :
    (⟨x, x, e⟩ : Arrows G) ∈ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G) :=
  ⟨x, by rw [he]⟩


open Classical in
noncomputable def unitDesc {T : GradedVec k G}
    (φ : ∀ z : G, 𝟙_ (FGModuleCat.{u} k) ⟶ T ⟨z, z, 𝟙 z⟩) :
    (convolutionUnit : GradedVec k G) ⟶ T := fun d =>
  if h : d ∈ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G) then
    (convolutionUnitIso d h).hom ≫ φ h.choose ≫ eqToHom (congrArg T h.choose_spec)
  else 0


omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
theorem unitDesc_id {T : GradedVec k G} (φ : ∀ z : G, 𝟙_ (FGModuleCat.{u} k) ⟶ T ⟨z, z, 𝟙 z⟩)
    (z : G) : unitDesc φ ⟨z, z, 𝟙 z⟩ = (convolutionUnitIso ⟨z, z, 𝟙 z⟩ ⟨z, rfl⟩).hom ≫ φ z := by
  have key : ∀ (c : G) (hc : (⟨c, c, 𝟙 c⟩ : Arrows G) = ⟨z, z, 𝟙 z⟩),
      φ c ≫ eqToHom (congrArg T hc) = φ z := by
    rintro c hc
    obtain rfl : c = z := congrArg Sigma.fst hc
    rw [eqToHom_refl, Category.comp_id]
  rw [unitDesc, dif_pos ⟨z, rfl⟩, key]
  exact Exists.choose_spec (p := fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G) = ⟨z, z, 𝟙 z⟩) ⟨z, rfl⟩


@[reassoc]
theorem ιConv₃'_associator_inv (V W X : GradedVec k G) {x w y z : G} (a : y ⟶ z) (b : w ⟶ y)
    (c : x ⟶ w) (e : x ⟶ y) (he : c ≫ b = e) (f : x ⟶ z) (hf : e ≫ a = f) (e' : w ⟶ z)
    (he' : b ≫ a = e') (hf' : c ≫ e' = f) :
    ιConv₃' V W X a b c e he f hf ≫ (α_ V W X).inv ⟨x, z, f⟩ =
      (α_ _ _ _).inv ≫ ιConv₃ V W X a b c e' he' f hf' :=
  ιConv₃'_associatorInvApp V W X a b c e he f hf e' he' hf'

section Pairing

variable (X Y : GradedVec k G)
  (P : ∀ {x y : G} (g : y ⟶ x) (h : x ⟶ y), h ≫ g = 𝟙 x → ExactPairing (X ⟨y, x, g⟩) (Y ⟨x, y, h⟩))


noncomputable def coevaluationOfApply : 𝟙_ (GradedVec k G) ⟶ X ⊗ Y :=
  unitDesc (T := X ⊗ Y) fun z =>
    letI : Fintype {p : Σ y : G, (z ⟶ y) × (y ⟶ z) // p.2.1 ≫ p.2.2 = 𝟙 z} := Fintype.ofFinite _
    ∑ p : {p : Σ y : G, (z ⟶ y) × (y ⟶ z) // p.2.1 ≫ p.2.2 = 𝟙 z},
      (P p.1.2.2 p.1.2.1 p.2).coevaluation' ≫ ιConv X Y p.1.2.2 p.1.2.1 (𝟙 z) p.2


open Classical in
noncomputable def evaluationSummand {x w z : G} (a : w ⟶ z) (b : x ⟶ w) (f : x ⟶ z)
    (hf : b ≫ a = f) :
    Y ⟨w, z, a⟩ ⊗ X ⟨x, w, b⟩ ⟶ (convolutionUnit : GradedVec k G) ⟨x, z, f⟩ :=
  if hz : z = x then by
    subst hz
    exact if hab : a ≫ b = 𝟙 w then (P b a hab).evaluation' ≫ (convolutionUnitIso _
      (mem_range_id (by rw [← hf, IsIso.eq_inv_of_inv_hom_id hab, IsIso.hom_inv_id]))).inv
    else 0
  else 0


noncomputable def evaluationOfApply : Y ⊗ X ⟶ 𝟙_ (GradedVec k G) := fun d =>
  convDesc fun _ a b hab => evaluationSummand X Y P a b d.2.2 hab



theorem ιConv_evaluationOfApply {x w z : G} (a : w ⟶ z) (b : x ⟶ w) (f : x ⟶ z)
    (hf : b ≫ a = f) :
    ιConv Y X a b f hf ≫ evaluationOfApply X Y P ⟨x, z, f⟩ = evaluationSummand X Y P a b f hf :=
  ιConv_convDesc _ a b hf

omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
theorem evaluationSummand_of_comp {x w : G} (a : w ⟶ x) (b : x ⟶ w) (hab : a ≫ b = 𝟙 w)
    (e : x ⟶ x) (he : b ≫ a = e) :
    evaluationSummand X Y P a b e he = (P b a hab).evaluation' ≫ (convolutionUnitIso _
      (mem_range_id (by rw [← he, IsIso.eq_inv_of_inv_hom_id hab, IsIso.hom_inv_id]))).inv := by
  rw [evaluationSummand, dif_pos rfl]
  exact dif_pos hab

end Pairing

section Semisimple

open Classical


variable (k) in
noncomputable abbrev simple (a : Arrows G) : GradedVec k G :=
  (GradedObject.single a).obj (𝟙_ (FGModuleCat.{u} k))


noncomputable def singleDesc {a : Arrows G} {Z : FGModuleCat.{u} k} {T : GradedVec k G}
    (φ : Z ⟶ T a) : (GradedObject.single a).obj Z ⟶ T := fun c =>
  if h : c = a then
    (GradedObject.singleObjApplyIsoOfEq a Z c h).hom ≫ φ ≫ eqToHom (congrArg T h.symm)
  else 0

noncomputable def singleLift {a : Arrows G} {Z : FGModuleCat.{u} k} {T : GradedVec k G}
    (φ : T a ⟶ Z) : T ⟶ (GradedObject.single a).obj Z := fun c =>
  if h : c = a then eqToHom (congrArg T h) ≫ φ ≫ (GradedObject.singleObjApplyIsoOfEq a Z c h).inv
  else 0

omit [Finite G] [∀ x y : G, Finite (x ⟶ y)]


theorem singleDesc_self {a : Arrows G} {Z : FGModuleCat.{u} k} {T : GradedVec k G}
    (φ : Z ⟶ T a) : singleDesc φ a = (GradedObject.singleObjApplyIso a Z).hom ≫ φ := by
  rw [singleDesc, dif_pos rfl, eqToHom_refl, Category.comp_id]

theorem singleLift_self {a : Arrows G} {Z : FGModuleCat.{u} k} {T : GradedVec k G}
    (φ : T a ⟶ Z) : singleLift φ a = φ ≫ (GradedObject.singleObjApplyIso a Z).inv := by
  rw [singleLift, dif_pos rfl, eqToHom_refl, Category.id_comp]


theorem singleDesc_of_ne {a c : Arrows G} {Z : FGModuleCat.{u} k} {T : GradedVec k G}
    (φ : Z ⟶ T a) (h : c ≠ a) : singleDesc φ c = 0 := dif_neg h

theorem singleLift_of_ne {a c : Arrows G} {Z : FGModuleCat.{u} k} {T : GradedVec k G}
    (φ : T a ⟶ Z) (h : c ≠ a) : singleLift φ c = 0 := dif_neg h


theorem not_isZero_unit : ¬ IsZero (𝟙_ (FGModuleCat.{u} k)) := fun h =>
  one_ne_zero (α := k) (congrArg (fun g => g.hom.hom (1 : k)) (h.eq_of_src (𝟙 _) 0))

theorem mono_apply {Y T : GradedVec k G} (f : Y ⟶ T) [Mono f] (c : Arrows G) : Mono (f c) :=
  ⟨fun {Z} g₁ g₂ h => by
    have H : singleDesc (a := c) g₁ ≫ f = singleDesc g₂ ≫ f := GradedObject.hom_ext _ _ fun d => by
      by_cases hd : d = c
      · subst hd
        simp only [GradedObject.categoryOfGradedObjects_comp, singleDesc_self, Category.assoc, h]
      · simp only [GradedObject.categoryOfGradedObjects_comp, singleDesc_of_ne _ hd, zero_comp]
    have := congrFun ((cancel_mono f).1 H) c
    rwa [singleDesc_self, singleDesc_self, cancel_epi] at this⟩

theorem isIso_of_mono_unit {Y : FGModuleCat.{u} k} (g : Y ⟶ 𝟙_ (FGModuleCat.{u} k)) [Mono g]
    (hg : g ≠ 0) : IsIso g := by
  have inj : Function.Injective g.hom.hom := (ModuleCat.mono_iff_injective
    ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map g)).1 inferInstance
  have surj : Function.Surjective g.hom.hom := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top (LinearMap.range g.hom.hom)).resolve_left fun h0 => hg ?_
    ext y
    exact LinearMap.range_eq_bot.1 h0 ▸ rfl
  have : IsIso ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k) ⋙ forget (ModuleCat.{u} k)).map g) :=
    (isIso_iff_bijective _).2 ⟨inj, surj⟩
  exact isIso_of_reflects_iso g (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k) ⋙ forget _)

theorem isZero_apply {X : GradedVec k G} (h : IsZero X) (c : Arrows G) : IsZero (X c) :=
  (IsZero.iff_id_eq_zero _).2 (congrFun ((IsZero.iff_id_eq_zero _).1 h) c)


noncomputable def vecHom {V : FGModuleCat.{u} k} (v : V) : 𝟙_ (FGModuleCat.{u} k) ⟶ V :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton k V v)

noncomputable def coordHom {V : FGModuleCat.{u} k} (φ : V →ₗ[k] k) : V ⟶ 𝟙_ (FGModuleCat.{u} k) :=
  FGModuleCat.ofHom φ


theorem singleDesc_comp_singleLift_of_ne {a a' : Arrows G} {X : GradedVec k G}
    (v : 𝟙_ (FGModuleCat.{u} k) ⟶ X a) (φ : X a' ⟶ 𝟙_ (FGModuleCat.{u} k)) (h : a ≠ a') :
    singleDesc v ≫ singleLift φ = 0 := GradedObject.hom_ext _ _ fun c => by
  rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.zero_apply]
  by_cases hc : c = a
  · subst hc
    rw [singleLift_of_ne _ h, comp_zero]
  · rw [singleDesc_of_ne _ hc, zero_comp]

theorem singleDesc_comp_singleLift_basis {X : GradedVec k G} (a : Arrows G)
    (b : Module.Basis (Fin (Module.finrank k (X a))) k (X a))
    (j j' : Fin (Module.finrank k (X a))) :
    singleDesc (vecHom (b j)) ≫ singleLift (coordHom (b.coord j')) =
      if j = j' then 𝟙 (simple k a) else 0 := GradedObject.hom_ext _ _ fun c => by
  by_cases hc : c = a
  · subst hc
    rw [GradedObject.categoryOfGradedObjects_comp, singleDesc_self, singleLift_self, Category.assoc,
      ← Category.assoc (vecHom _)]
    have hv : vecHom (b j) ≫ coordHom (b.coord j') = if j = j' then 𝟙 _ else 0 := by
      ext1
      refine LinearMap.ext_ring ?_
      split_ifs with hj
      · subst hj
        change b.coord j ((1 : k) • b j) = 1
        simp only [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same]
      · change b.coord j' ((1 : k) • b j) = 0
        simp only [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self, ne_eq, hj,
          not_false_eq_true, Finsupp.single_eq_of_ne']
    rw [hv]
    split_ifs
    · rw [Category.id_comp, Iso.hom_inv_id]
      rfl
    · rw [zero_comp, comp_zero]
      rfl
  · exact (GradedObject.isInitialSingleObjApply a _ c hc).isZero.eq_of_src _ _

end Semisimple


variable (k G) in
noncomputable instance convolutionMonoidalCategory : MonoidalCategory (GradedVec k G) :=
  .ofTensorHom
    (id_tensorHom_id := fun V W => convolution_hom_ext' fun x y z g h f hf => by
      rw [ιConv_tensorHom]
      simp only [GradedObject.categoryOfGradedObjects_id, id_tensorHom_id, Category.id_comp]
      exact (Category.comp_id _).symm)
    (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => convolution_hom_ext' fun x y z g h f hf => by
      simp only [GradedObject.categoryOfGradedObjects_comp, ιConv_tensorHom_assoc,
        ιConv_tensorHom, tensorHom_comp_tensorHom_assoc])
    (associator_naturality := fun {V₁ V₂ V₃ W₁ W₂ W₃} f₁ f₂ f₃ =>
      GradedObject.hom_ext _ _ fun ⟨x, z, f⟩ => by
        simp only [GradedObject.categoryOfGradedObjects_comp]
        exact convolution₃_ext fun w y a b c e he hf => by
          rw [ιConv₃_tensorHom_assoc,
            ιConv₃_associator_hom W₁ W₂ W₃ a b c e he f hf (c ≫ b) rfl
              (by rw [Category.assoc, he, hf]),
            ιConv₃_associator_hom_assoc V₁ V₂ V₃ a b c e he f hf (c ≫ b) rfl
              (by rw [Category.assoc, he, hf]),
            ιConv₃'_tensorHom, associator_naturality_assoc])
    (leftUnitor_naturality := fun {X Y} φ => by
      change 𝟙_ _ ◁ φ ≫ (λ_ Y).hom = (λ_ X).hom ≫ φ
      refine convolution_hom_ext' fun x y z g h f hf => ?_
      rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_comp,
        ιConv_whiskerLeft_assoc]
      change _ ≫ ιConv convolutionUnit Y g h f hf ≫ leftUnitorHomApp Y f =
        (ιConv convolutionUnit X g h f hf ≫ leftUnitorHomApp X f) ≫ _
      rw [ιConv_leftUnitorHomApp, ιConv_leftUnitorHomApp]
      by_cases hg : (⟨y, z, g⟩ : Arrows G) ∈ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G)
      · obtain ⟨t, ht⟩ := hg
        cases ht
        obtain rfl : h = f := by rw [← hf, Category.comp_id]
        rw [leftUnitorSummand_id, leftUnitorSummand_id, Category.assoc, whisker_exchange_assoc,
          leftUnitor_naturality]
      · rw [leftUnitorSummand_of_not_mem _ _ _ _ _ hg, leftUnitorSummand_of_not_mem _ _ _ _ _ hg,
          comp_zero, zero_comp])
    (rightUnitor_naturality := fun {X Y} φ => by
      change φ ▷ 𝟙_ _ ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ φ
      refine convolution_hom_ext' fun x y z g h f hf => ?_
      rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_comp,
        ιConv_whiskerRight_assoc]
      change _ ≫ ιConv Y convolutionUnit g h f hf ≫ rightUnitorHomApp Y f =
        (ιConv X convolutionUnit g h f hf ≫ rightUnitorHomApp X f) ≫ _
      rw [ιConv_rightUnitorHomApp, ιConv_rightUnitorHomApp]
      by_cases hh : (⟨x, y, h⟩ : Arrows G) ∈ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G)
      · obtain ⟨t, ht⟩ := hh
        cases ht
        obtain rfl : g = f := by rw [← hf, Category.id_comp]
        rw [rightUnitorSummand_id, rightUnitorSummand_id, Category.assoc, ← whisker_exchange_assoc,
          rightUnitor_naturality]
      · rw [rightUnitorSummand_of_not_mem _ _ _ _ _ hh, rightUnitorSummand_of_not_mem _ _ _ _ _ hh,
          comp_zero, zero_comp])
    (pentagon := fun V W X Y => by
      change (α_ V W X).hom ▷ Y ≫ (α_ V (W ⊗ X) Y).hom ≫ V ◁ (α_ W X Y).hom =
        (α_ (V ⊗ W) X Y).hom ≫ (α_ V W (X ⊗ Y)).hom
      refine GradedObject.hom_ext _ _ fun ⟨x, z, f⟩ => ?_
      simp only [GradedObject.categoryOfGradedObjects_comp]
      refine convolution₄_ext fun u w y a b c d e he g hg hf => ?_
      have L3 := ιConv₃_associator_hom W X Y b c d (c ≫ b) rfl (d ≫ c ≫ b) rfl (d ≫ c) rfl
        (Category.assoc _ _ _)
      rw [ιConv₃, Category.assoc] at L3
      have L4 := ιConv₃_associator_hom (convolution V W) X Y e c d g hg f hf (d ≫ c) rfl
        (by rw [Category.assoc, hg, hf])
      rw [ιConv₃, Category.assoc] at L4
      have L5 := ιConv₃_associator_hom V W (convolution X Y) a b (d ≫ c) e he f
        (by rw [Category.assoc, hg, hf]) (d ≫ c ≫ b) (Category.assoc _ _ _)
        (by rw [← hf, ← hg, ← he]; simp only [Category.assoc])
      rw [ιConv₃, Category.assoc] at L5
      trans (α_ (V ⟨y, z, a⟩ ⊗ W ⟨w, y, b⟩) (X ⟨u, w, c⟩) (Y ⟨x, u, d⟩)).hom ≫
        (α_ (V ⟨y, z, a⟩) (W ⟨w, y, b⟩) (X ⟨u, w, c⟩ ⊗ Y ⟨x, u, d⟩)).hom ≫
        V ⟨y, z, a⟩ ◁ W ⟨w, y, b⟩ ◁ ιConv X Y c d (d ≫ c) rfl ≫
        V ⟨y, z, a⟩ ◁ ιConv W (convolution X Y) b (d ≫ c) (d ≫ c ≫ b) (Category.assoc _ _ _) ≫
        ιConv V (convolution W (convolution X Y)) a (d ≫ c ≫ b) f
          (by rw [← hf, ← hg, ← he]; simp only [Category.assoc])
      · rw [ιConv_whiskerRight_assoc, ← comp_whiskerRight_assoc,
          ιConv₃_associator_hom V W X a b c e he g hg (c ≫ b) rfl
            (by rw [Category.assoc, he, hg]),
          comp_whiskerRight_assoc]
        dsimp only [tensorObj_def]
        rw [ιConv₃'_whiskerRight_ιConv_assoc,
          ιConv₃_associator_hom_assoc V (convolution W X) Y a (c ≫ b) d g _ f hf (d ≫ c ≫ b) rfl
            (by rw [← hf, ← hg, ← he]; simp only [Category.assoc]),
          ιConv₃'_whiskerLeft]
        rw [associator_naturality_middle_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, L3, ← pentagon_assoc]
        simp only [ιConv₃', MonoidalCategory.whiskerLeft_comp, Category.assoc]
      · dsimp only [tensorObj_def]
        rw [ιConv₃, comp_whiskerRight, Category.assoc (obj := FGModuleCat.{u} k), reassoc_of% L4,
          associator_naturality_left_assoc, ιConv₃', Category.assoc (obj := FGModuleCat.{u} k),
          ← whisker_exchange_assoc, L5, associator_naturality_right_assoc]
        simp only [ιConv₃'])
    (triangle := fun X Y => by
      change (α_ X (𝟙_ _) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y
      refine GradedObject.hom_ext _ _ fun ⟨x, z, f⟩ => ?_
      simp only [GradedObject.categoryOfGradedObjects_comp]
      refine convolution₃_ext fun w y a b c e he hf => ?_
      rw [ιConv₃_whiskerRight]
      by_cases hb : (⟨w, y, b⟩ : Arrows G) ∈ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G)
      · obtain ⟨t, ht⟩ := hb
        cases ht
        obtain rfl : a = e := by rw [← he, Category.id_comp]
        dsimp only [tensorUnit_def]
        rw [ιConv₃_associator_hom_assoc X _ Y a (𝟙 w) c a he f hf c (Category.comp_id c) hf,
          ιConv₃'_whiskerLeft, show (λ_ Y).hom ⟨x, w, c⟩ = leftUnitorHomApp Y c from rfl,
          ιConv_leftUnitorHomApp, leftUnitorSummand_id,
          show (ρ_ X).hom ⟨w, z, a⟩ = rightUnitorHomApp X a from rfl, ιConv_rightUnitorHomApp,
          rightUnitorSummand_id, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          ← associator_naturality_middle_assoc, triangle_assoc, comp_whiskerRight_assoc]
      · exact (isZero_tensor_of_left (isZero_tensor_of_right _ (isZero_convolutionUnit b hb))
          _).eq_of_src _ _)

variable (k G) in
instance convolutionMonoidalPreadditive : MonoidalPreadditive (GradedVec k G) where
  whiskerLeft_zero {V W W'} := convolution_hom_ext' fun x y z g h f hf => by
    simp only [ιConv_whiskerLeft, GradedObject.zero_apply, MonoidalPreadditive.whiskerLeft_zero,
      zero_comp, comp_zero]
  zero_whiskerRight {V V' W} := convolution_hom_ext' fun x y z g h f hf => by
    simp only [ιConv_whiskerRight, GradedObject.zero_apply, MonoidalPreadditive.zero_whiskerRight,
      zero_comp, comp_zero]
  whiskerLeft_add {V W W'} φ ψ := convolution_hom_ext' fun x y z g h f hf => by
    simp only [ιConv_whiskerLeft, add_hom_apply, Preadditive.comp_add,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  add_whiskerRight {V V' W} φ ψ := convolution_hom_ext' fun x y z g h f hf => by
    simp only [ιConv_whiskerRight, add_hom_apply, Preadditive.comp_add,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]

variable (k G) in
instance convolutionMonoidalLinear : MonoidalLinear k (GradedVec k G) where
  whiskerLeft_smul V {W W'} r φ := convolution_hom_ext' fun x y z g h f hf => by
    simp only [ιConv_whiskerLeft, smul_hom_apply, Linear.comp_smul,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  smul_whiskerRight r {V V'} φ W := convolution_hom_ext' fun x y z g h f hf => by
    simp only [ιConv_whiskerRight, smul_hom_apply, Linear.comp_smul,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

section Pairing


variable (X Y : GradedVec k G)
  (P : ∀ {x y : G} (g : y ⟶ x) (h : x ⟶ y), h ≫ g = 𝟙 x → ExactPairing (X ⟨y, x, g⟩) (Y ⟨x, y, h⟩))

@[instance_reducible]
noncomputable def exactPairingOfApply : ExactPairing X Y where
  coevaluation' := coevaluationOfApply X Y P
  evaluation' := evaluationOfApply X Y P
  coevaluation_evaluation' := by
    rw [← Iso.inv_comp_eq]
    refine GradedObject.hom_ext _ _ fun ⟨x, z, f⟩ => ?_
    letI : Fintype {p : Σ y : G, (x ⟶ y) × (y ⟶ x) // p.2.1 ≫ p.2.2 = 𝟙 x} := Fintype.ofFinite _
    change rightUnitorInvApp Y f ≫ (Y ◁ coevaluationOfApply X Y P) ⟨x, z, f⟩ ≫
      (α_ Y X Y).inv ⟨x, z, f⟩ ≫ (evaluationOfApply X Y P ▷ Y) ⟨x, z, f⟩ = leftUnitorInvApp Y f
    rw [rightUnitorInvApp, Category.assoc, Category.assoc, ιConv_whiskerLeft_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, coevaluationOfApply, unitDesc_id,
      Iso.inv_hom_id_assoc, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    rw [Fintype.sum_eq_single ⟨⟨z, f, CategoryTheory.inv f⟩, IsIso.hom_inv_id f⟩]
    · dsimp only
      rw [MonoidalCategory.whiskerLeft_comp_assoc]
      erw [reassoc_of% (show Y ⟨x, z, f⟩ ◁
          ιConv X Y (CategoryTheory.inv f) f (𝟙 x) (IsIso.hom_inv_id f) ≫
          ιConv Y (X ⊗ Y) f (𝟙 x) f (Category.id_comp f) = ιConv₃' Y X Y f
            (CategoryTheory.inv f) f (𝟙 x) (IsIso.hom_inv_id f) f (Category.id_comp f) from rfl)]
      rw [        ιConv₃'_associator_inv_assoc Y X Y f (CategoryTheory.inv f) f (𝟙 x) _ f _ (𝟙 z)
          (IsIso.inv_hom_id f) (Category.comp_id f),
        ιConv₃_whiskerRight, ιConv_evaluationOfApply,
        evaluationSummand_of_comp X Y P f (CategoryTheory.inv f) (IsIso.hom_inv_id f),
        comp_whiskerRight, Category.assoc,
        reassoc_of% (P (CategoryTheory.inv f) f (IsIso.hom_inv_id f)).coevaluation_evaluation',
        Iso.inv_hom_id_assoc, leftUnitorInvApp]
      all_goals rfl
    · rintro ⟨⟨y, h, g⟩, hp⟩ hne
      dsimp only at hp ⊢
      rw [MonoidalCategory.whiskerLeft_comp_assoc]
      erw [reassoc_of% (show Y ⟨x, z, f⟩ ◁ ιConv X Y g h (𝟙 x) hp ≫
          ιConv Y (X ⊗ Y) f (𝟙 x) f (Category.id_comp f) = ιConv₃' Y X Y f
            g h (𝟙 x) hp f (Category.id_comp f) from rfl)]
      rw [        ιConv₃'_associator_inv_assoc Y X Y f g h (𝟙 x) hp f _ (g ≫ f) rfl
          (by rw [← Category.assoc, hp, Category.id_comp]),
        ιConv₃_whiskerRight, ιConv_evaluationOfApply]
      by_cases hz : z = y
      · subst hz
        by_cases hab : f ≫ g = 𝟙 x
        · exfalso
          obtain rfl : h = f := (cancel_mono g).1 (hp.trans hab.symm)
          obtain rfl := IsIso.eq_inv_of_hom_inv_id hab
          exact hne rfl
        · rw [evaluationSummand, dif_pos rfl]
          dsimp only
          rw [dif_neg hab, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, comp_zero,
            comp_zero]
      · rw [evaluationSummand, dif_neg hz, MonoidalPreadditive.zero_whiskerRight, zero_comp,
          comp_zero, comp_zero,
          comp_zero]
  evaluation_coevaluation' := by
    rw [← Iso.inv_comp_eq]
    refine GradedObject.hom_ext _ _ fun ⟨x, z, f⟩ => ?_
    letI : Fintype {p : Σ y : G, (z ⟶ y) × (y ⟶ z) // p.2.1 ≫ p.2.2 = 𝟙 z} := Fintype.ofFinite _
    change leftUnitorInvApp X f ≫ (coevaluationOfApply X Y P ▷ X) ⟨x, z, f⟩ ≫
      (α_ X Y X).hom ⟨x, z, f⟩ ≫ (X ◁ evaluationOfApply X Y P) ⟨x, z, f⟩ = rightUnitorInvApp X f
    rw [leftUnitorInvApp, Category.assoc, Category.assoc, ιConv_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, coevaluationOfApply, unitDesc_id,
      Iso.inv_hom_id_assoc, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
    rw [Fintype.sum_eq_single ⟨⟨x, CategoryTheory.inv f, f⟩, IsIso.inv_hom_id f⟩]
    · dsimp only
      rw [comp_whiskerRight_assoc]
      erw [reassoc_of% (show
          ιConv X Y f (CategoryTheory.inv f) (𝟙 z) (IsIso.inv_hom_id f) ▷ X ⟨x, z, f⟩ ≫
          ιConv (X ⊗ Y) X (𝟙 z) f f (Category.comp_id f) = ιConv₃ X Y X f
            (CategoryTheory.inv f) f (𝟙 z) (IsIso.inv_hom_id f) f (Category.comp_id f) from rfl)]
      rw [        ιConv₃_associator_hom_assoc X Y X f (CategoryTheory.inv f) f (𝟙 z) _ f _ (𝟙 x)
          (IsIso.hom_inv_id f) (Category.id_comp f),
        ιConv₃'_whiskerLeft, ιConv_evaluationOfApply,
        evaluationSummand_of_comp X Y P (CategoryTheory.inv f) f (IsIso.inv_hom_id f),
        MonoidalCategory.whiskerLeft_comp, Category.assoc,
        reassoc_of% (P f (CategoryTheory.inv f) (IsIso.inv_hom_id f)).evaluation_coevaluation',
        Iso.inv_hom_id_assoc, rightUnitorInvApp]
      all_goals rfl
    · rintro ⟨⟨y, h, g⟩, hp⟩ hne
      dsimp only at hp ⊢
      rw [comp_whiskerRight_assoc]
      erw [reassoc_of% (show ιConv X Y g h (𝟙 z) hp ▷ X ⟨x, z, f⟩ ≫
          ιConv (X ⊗ Y) X (𝟙 z) f f (Category.comp_id f) = ιConv₃ X Y X g h f (𝟙 z) hp f
            (Category.comp_id f) from rfl)]
      rw [        ιConv₃_associator_hom_assoc X Y X g h f (𝟙 z) hp f _ (f ≫ h) rfl
          (by rw [Category.assoc, hp, Category.comp_id]),
        ιConv₃'_whiskerLeft, ιConv_evaluationOfApply]
      by_cases hz : y = x
      · subst hz
        by_cases hab : h ≫ f = 𝟙 z
        · exfalso
          obtain rfl : g = f := (cancel_epi h).1 (hp.trans hab.symm)
          obtain rfl := IsIso.eq_inv_of_inv_hom_id hab
          exact hne rfl
        · rw [evaluationSummand, dif_pos rfl]
          dsimp only
          rw [dif_neg hab, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, comp_zero,
            comp_zero]
      · rw [evaluationSummand, dif_neg hz, MonoidalPreadditive.whiskerLeft_zero, zero_comp,
          comp_zero, comp_zero, comp_zero]

end Pairing

variable (k G) in
noncomputable instance convolutionRigidCategory : RigidCategory (GradedVec k G) where
  rightDual X :=
    { rightDual := fun a => (X ⟨a.2.1, a.1, CategoryTheory.inv a.2.2⟩)ᘁ
      exact := exactPairingOfApply X _ fun {x y} g h hp =>
        exactPairingCongrLeft (eqToIso (by rw [IsIso.eq_inv_of_hom_inv_id hp]) :
          X ⟨y, x, g⟩ ≅ X ⟨y, x, CategoryTheory.inv h⟩) }
  leftDual X :=
    { leftDual := fun a => (X ⟨a.2.1, a.1, CategoryTheory.inv a.2.2⟩)ᘁ
      exact := exactPairingOfApply _ X fun {x y} g h hp =>
        letI := BraidedCategory.exactPairing_swap (X ⟨x, y, CategoryTheory.inv g⟩)
          (X ⟨x, y, CategoryTheory.inv g⟩)ᘁ
        exactPairingCongrRight (eqToIso (by rw [IsIso.eq_inv_of_inv_hom_id hp]) :
          X ⟨x, y, h⟩ ≅ X ⟨x, y, CategoryTheory.inv g⟩) }

section Semisimple

open Classical

instance simple_simple (a : Arrows G) : Simple (simple k a) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      subst h0
      have hzero : IsZero (simple k a) := (IsZero.iff_id_eq_zero _).2 (by
        rw [← IsIso.inv_hom_id (0 : Y ⟶ simple k a), comp_zero])
      exact not_isZero_unit (k := k) ((isZero_apply hzero a).of_iso
        (GradedObject.singleObjApplyIso a _).symm)
    · intro hf
      have hz : ∀ c, c ≠ a → IsZero ((simple k a) c) := fun c hc =>
        (GradedObject.isInitialSingleObjApply a _ c hc).isZero
      have hfa : f a ≠ 0 := fun h0 => hf (GradedObject.hom_ext _ _ fun c => by
        by_cases hc : c = a
        · subst hc; exact h0
        · exact (hz c hc).eq_of_tgt _ _)
      have : ∀ c, IsIso (f c) := fun c => by
        haveI := mono_apply f c
        by_cases hc : c = a
        · subst hc
          haveI := mono_comp (f c) (GradedObject.singleObjApplyIso c (𝟙_ (FGModuleCat.{u} k))).hom
          have : IsIso (f c ≫ (GradedObject.singleObjApplyIso c (𝟙_ (FGModuleCat.{u} k))).hom) :=
            isIso_of_mono_unit _ fun h0 => hfa ((cancel_mono _).1 (h0.trans zero_comp.symm))
          rw [← Category.comp_id (f c),
            ← Iso.hom_inv_id (GradedObject.singleObjApplyIso c (𝟙_ (FGModuleCat.{u} k))),
            ← Category.assoc]
          infer_instance
        · have hY : IsZero (Y c) := IsZero.of_mono (f c) (hz c hc)
          exact ⟨⟨0, hY.eq_of_src _ _, (hz c hc).eq_of_src _ _⟩⟩
      exact GradedObject.isIso_of_isIso_apply f

end Semisimple

section Multifusion

open Classical

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k G) in
instance convolutionIsMultifusionCategory : IsMultifusionCategory k (GradedVec k G) where
  finiteDimensional_hom X Y := inferInstanceAs (Module.Finite k (∀ a, X a ⟶ Y a))
  exists_iso_biproduct_simple X := by
    letI : Fintype (Arrows G) := Fintype.ofFinite _
    let I := Σ a : Arrows G, Fin (Module.finrank k (X a))
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let b := fun a : Arrows G => Module.finBasis k (X a)
    let ιI : ∀ p : I, simple k p.1 ⟶ X := fun p => singleDesc (vecHom (b p.1 p.2))
    let πI : ∀ p : I, X ⟶ simple k p.1 := fun p => singleLift (coordHom ((b p.1).coord p.2))
    have hιπ : ∀ p q : I, p ≠ q → ιI p ≫ πI q = 0 := by
      rintro ⟨a, j⟩ ⟨a', j'⟩ hpq
      by_cases ha : a = a'
      · subst ha
        have hj : j ≠ j' := fun hj => hpq (by rw [hj])
        exact (singleDesc_comp_singleLift_basis a (b a) j j').trans (if_neg hj)
      · exact singleDesc_comp_singleLift_of_ne _ _ ha
    have hιπ' : ∀ p : I, ιI p ≫ πI p = 𝟙 _ := fun p =>
      (singleDesc_comp_singleLift_basis p.1 (b p.1) p.2 p.2).trans (if_pos rfl)
    refine ⟨Fintype.card I, fun i => simple k (e.symm i).1, fun i => inferInstance,
      ⟨{ hom := biproduct.lift fun i => πI (e.symm i)
         inv := biproduct.desc fun i => ιI (e.symm i)
         hom_inv_id := ?_
         inv_hom_id := ?_ }⟩⟩
    · rw [biproduct.lift_desc]
      refine GradedObject.hom_ext _ _ fun c => ?_
      rw [Finset.sum_apply, GradedObject.categoryOfGradedObjects_id]
      simp only [GradedObject.categoryOfGradedObjects_comp]
      rw [Equiv.sum_comp e.symm (fun p => πI p c ≫ ιI p c), Fintype.sum_sigma,
        Finset.sum_eq_single c]
      · simp only [πI, ιI, singleLift_self, singleDesc_self, Category.assoc, Iso.inv_hom_id_assoc]
        ext1
        ext x
        have hsum : ∀ (s : Finset (Fin (Module.finrank k (X c)))) (F : _ → (X c ⟶ X c)),
            (∑ j ∈ s, F j).hom.hom x = ∑ j ∈ s, (F j).hom.hom x := fun s F =>
          map_sum (⟨⟨fun g : X c ⟶ X c => g.hom.hom x, rfl⟩, fun _ _ => rfl⟩ :
            (X c ⟶ X c) →+ X c) F s
        rw [hsum]
        exact (b c).sum_repr x
      · intro a _ hac
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [πI]
        rw [singleLift_of_ne _ (Ne.symm hac), zero_comp]
      · intro h
        exact absurd (Finset.mem_univ c) h
    · refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun i => ?_
      rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id, biproduct.ι_π]
      split_ifs with h
      · subst h
        rw [hιπ', eqToHom_refl]
      · exact hιπ _ _ (fun h' => h (e.symm.injective h'))
  exists_simple_representatives := by
    refine ⟨Nat.card (Arrows G), fun i => simple k ((Finite.equivFin (Arrows G)).symm i),
      fun X hX => ?_⟩
    obtain ⟨a, ⟨i⟩⟩ : ∃ a, Nonempty (X ≅ simple k a) := by
      obtain ⟨a, ha⟩ : ∃ a, ¬ IsZero (X a) := by
        by_contra! h
        exact Simple.not_isZero X ((IsZero.iff_id_eq_zero _).2
          (GradedObject.hom_ext _ _ fun a => (h a).eq_of_src _ _))
      obtain ⟨v, hv⟩ : ∃ v : X a, v ≠ 0 := by
        by_contra! h
        exact ha ((IsZero.iff_id_eq_zero _).2 (by ext x; exact h x))
      have hφ : singleDesc (vecHom v) ≠ (0 : simple k a ⟶ X) := fun h0 => hv (by
        have h1 : (GradedObject.singleObjApplyIso a (𝟙_ (FGModuleCat.{u} k))).hom ≫ vecHom v =
            (GradedObject.singleObjApplyIso a (𝟙_ (FGModuleCat.{u} k))).hom ≫ 0 := by
          rw [← singleDesc_self, comp_zero]
          exact congrFun h0 a
        have h2 : (1 : k) • v = 0 := congrArg (fun g => g.hom.hom (1 : k)) ((cancel_epi _).1 h1)
        rwa [one_smul] at h2)
      haveI := mono_of_nonzero_from_simple hφ
      haveI := isIso_of_mono_of_nonzero hφ
      exact ⟨a, ⟨(asIso (singleDesc (vecHom v))).symm⟩⟩
    exact ⟨Finite.equivFin (Arrows G) a,
      ⟨i.trans (eqToIso (by dsimp only; rw [Equiv.symm_apply_apply]))⟩⟩


end Multifusion

end Monoidal

end CategoryTheory.Groupoid
