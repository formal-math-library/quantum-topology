import Canon.Lemmas.ComplementaryLemmas.TriDiagram.Span

/-!
# The 2-morphisms of squares are compatible with pasting

The 2-morphism that the extension `E` attaches to a square with defect in `adm ∩ co-adm` is
compatible with pasting squares, both along vertical maps (`squareCell_vert`) and along
co-admissible maps (`squareCell_horiz`), for all choices of the fibre products.
-/

universe v u w w' w''

open CategoryTheory Bicategory Limits

namespace ComplementaryLemmas.TriDiagram

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} {K : CoAdmissibleClass T}
  {S : Type w} [Bicategory.{w', w''} S] {Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S}
  (E : K.AdmExtension Φ)

section

variable {a b : Corr K.coAdmTriple.toCorrespondenceClasses} {u v w : Φ.obj a ⟶ Φ.obj b}
  [Presentation Φ u] [Presentation Φ v] [Presentation Φ w] {θ : u ⟶ v} {θ' : v ⟶ w}

/-- The counit of `δ` on the right of `Φ(f)`, `f` vertical, is the counit of its base change `δ'` on
the left. -/
theorem isCell_vert {X Y X' Y' : C} {δ' : X' ⟶ Y'} {δ : X ⟶ Y} {f' : X' ⟶ X} {f : Y' ⟶ Y}
    (h : IsPullback δ' f' f δ) (hδ : (T.adm ⊓ K.coAdm) δ) (hδ' : (T.adm ⊓ K.coAdm) δ')
    (hf : T.vert f) (hf' : T.vert f') {x : Φ.obj a ⟶ Φ.obj ⟨Y'⟩} {y : Φ.obj ⟨Y⟩ ⟶ Φ.obj b}
    [Presentation Φ x] [Presentation Φ y]
    (H : IsCell Φ (adjunction E δ hδ).counit (x ≫ Φ.map (vertSpan K f hf)) y θ) :
    IsCell Φ (adjunction E δ' hδ').counit x (Φ.map (vertSpan K f hf) ≫ y) θ :=
  H.counit_right Φ (adjunction E δ' hδ') (adjunction E δ hδ) (g := Φ.map (vertSpan K f' hf'))
    (isRigid_vertSpan f' hf')
    ((vertVert rfl _ _ (T.vert.comp_mem _ _ hf' (T.adm_le_vert _ hδ.1))).hom ≫
      (vertVert h.w _ _ _).inv)
    ((horizVert _ _ _ _).hom ≫ (vertHoriz h _ _ _ _).inv)

/-- The counit of `δ` on the left of `Φ*(f)`, `f` co-admissible, is the counit of its base change
`δ'` on the right. -/
theorem isCell_horiz {X Y X' Y' : C} {δ' : X' ⟶ Y'} {δ : X ⟶ Y} {f' : X' ⟶ X} {f : Y' ⟶ Y}
    (h : IsPullback f' δ' δ f) (hδ : (T.adm ⊓ K.coAdm) δ) (hδ' : (T.adm ⊓ K.coAdm) δ')
    (hf : K.coAdm f) (hf' : K.coAdm f') {x : Φ.obj a ⟶ Φ.obj ⟨Y⟩} {y : Φ.obj ⟨Y'⟩ ⟶ Φ.obj b}
    [Presentation Φ x] [Presentation Φ y]
    (H : IsCell Φ (adjunction E δ hδ).counit x (Φ.map (horizSpan K f hf) ≫ y) θ) :
    IsCell Φ (adjunction E δ' hδ').counit (x ≫ Φ.map (horizSpan K f hf)) y θ :=
  H.counit_left Φ (adjunction E δ hδ) (adjunction E δ' hδ') (g := Φ.map (horizSpan K f' hf'))
    (isRigid_horizSpan f' hf') ((horizVert _ _ _ _).hom ≫ (vertHoriz h _ _ _ _).inv)
    ((horizHoriz rfl _ _ (K.coAdm.comp_mem _ _ hf' hδ.2)).hom ≫ (horizHoriz h.w.symm _ _ _).inv)

/-- The composite of 2-morphisms made of the counits of `δ₁` and `δ₂` is made of the counit of
`δ₂ ∘ δ₁`. -/
theorem isCell_comp {X Y Z : C} {δ₁ : X ⟶ Y} {δ₂ : Y ⟶ Z} {δ : X ⟶ Z} (h : δ₁ ≫ δ₂ = δ)
    (hδ₁ : (T.adm ⊓ K.coAdm) δ₁) (hδ₂ : (T.adm ⊓ K.coAdm) δ₂) (hδ : (T.adm ⊓ K.coAdm) δ)
    {x : Φ.obj a ⟶ Φ.obj ⟨Z⟩} {y : Φ.obj ⟨Z⟩ ⟶ Φ.obj b} [Presentation Φ x] [Presentation Φ y]
    (H : IsCell Φ (adjunction E δ₁ hδ₁).counit (x ≫ Φ.map (horizSpan K δ₂ hδ₂.2))
      (Φ.map (vertSpan K δ₂ (T.adm_le_vert _ hδ₂.1)) ≫ y) θ)
    (H' : IsCell Φ (adjunction E δ₂ hδ₂).counit x y θ') (hv : IsRigid (Presentation.hom Φ v)) :
    IsCell Φ (adjunction E δ hδ).counit x y (θ ≫ θ') :=
  (H.trans Φ _ _ H' hv).change Φ _ _ (isRigid_vertSpan (𝟙 X) (T.vert.id_mem X))
    (vertVert h _ _ _).hom (horizHoriz h _ _ _).inv

end

/-- The form of a pasted 2-morphism, in an arbitrary category. -/
private theorem pasting_aux {D : Type u} [Category.{v} D] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : D}
    (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (c : x₂ ⟶ x₃) (d : x₃ ⟶ x₄) (e : x₄ ⟶ x₅) (f : x₅ ⟶ x₆)
    (g : x₆ ⟶ x₇) : ((a ≫ b) ≫ c ≫ d ≫ e) ≫ f ≫ g = a ≫ b ≫ c ≫ d ≫ e ≫ f ≫ g := by
  simp only [Category.assoc]

/-- The defects of two squares pasted along vertical maps: `δ` is `δ₁` followed by a base change of
`δ₂`. -/
theorem exists_defect_vert {X X₀₀ X₁₁ X₁₀ Y₁ Y₀ P₁ P₂ P : C} {ε₀ : X ⟶ X₀₀} {γ₁ : X ⟶ X₁₁}
    {γ₀ : X₀₀ ⟶ X₁₀} {ε₁ : X₁₁ ⟶ X₁₀} {γ₁' : X₁₁ ⟶ Y₁} {γ₀' : X₁₀ ⟶ Y₀} {ε₂ : Y₁ ⟶ Y₀}
    {g₀ : X₀₀ ⟶ Y₀} {g₁ : X ⟶ Y₁} {p₁ : P₁ ⟶ X₀₀} {q₁ : P₁ ⟶ X₁₁} {p₂ : P₂ ⟶ X₁₀} {q₂ : P₂ ⟶ Y₁}
    {p : P ⟶ X₀₀} {q : P ⟶ Y₁} (h₁ : IsPullback p₁ q₁ γ₀ ε₁) (h₂ : IsPullback p₂ q₂ γ₀' ε₂)
    (h : IsPullback p q g₀ ε₂) (eg₀ : γ₀ ≫ γ₀' = g₀) (eg₁ : γ₁ ≫ γ₁' = g₁)
    (δ₁ : X ⟶ P₁) (a₁ : δ₁ ≫ p₁ = ε₀) (b₁ : δ₁ ≫ q₁ = γ₁)
    (δ₂ : X₁₁ ⟶ P₂) (a₂ : δ₂ ≫ p₂ = ε₁) (b₂ : δ₂ ≫ q₂ = γ₁')
    (δ : X ⟶ P) (a : δ ≫ p = ε₀) (b : δ ≫ q = g₁) (hδ₂ : (T.adm ⊓ K.coAdm) δ₂)
    (hγ₀ : T.vert γ₀) (hp₂ : K.coAdm p₂) :
    ∃ (r : P ⟶ P₂) (d : P₁ ⟶ P), r ≫ q₂ = q ∧ IsPullback p r γ₀ p₂ ∧ T.vert r ∧ d ≫ p = p₁ ∧
      IsPullback d q₁ r δ₂ ∧ (T.adm ⊓ K.coAdm) d ∧ δ₁ ≫ d = δ := by
  obtain ⟨r, hr₁, hr₂⟩ := h₂.exists_lift (p ≫ γ₀) q (by rw [Category.assoc, eg₀, h.w])
  have hpr : IsPullback p r γ₀ p₂ := .of_bot (by rwa [hr₂, eg₀]) hr₁.symm h₂
  have hr := vert_snd hpr hγ₀ hp₂
  obtain ⟨d, hd₁, hd₂⟩ := hpr.exists_lift p₁ (q₁ ≫ δ₂) (by rw [Category.assoc, a₂, h₁.w])
  have hd : IsPullback d q₁ r δ₂ := .of_right (by rwa [hd₁, a₂]) hd₂ hpr
  exact ⟨r, d, hr₂, hpr, hr, hd₁, hd,
    ⟨(T.adm_isStableUnderBaseChangeAgainst_vert.isStableUnderBaseChangeAlong _ hr).of_isPullback
      hd.flip hδ₂.1, coAdm_fst hd hr hδ₂.2⟩, h.hom_ext (by rw [Category.assoc, hd₁, a₁, a])
    (by rw [b, Category.assoc, ← hr₂, reassoc_of% hd₂, b₂, reassoc_of% b₁, eg₁])⟩

/-- The 2-morphism of two squares pasted along vertical maps, `γ₀` followed by `γ₀'` and `γ₁`
followed by `γ₁'`, is the composite of the 2-morphisms of the squares. -/
theorem squareCell_vert {X X₀₀ X₁₁ X₁₀ Y₁ Y₀ P₁ P₂ P : C} {ε₀ : X ⟶ X₀₀} {γ₁ : X ⟶ X₁₁}
    {γ₀ : X₀₀ ⟶ X₁₀} {ε₁ : X₁₁ ⟶ X₁₀} {γ₁' : X₁₁ ⟶ Y₁} {γ₀' : X₁₀ ⟶ Y₀} {ε₂ : Y₁ ⟶ Y₀}
    {g₀ : X₀₀ ⟶ Y₀} {g₁ : X ⟶ Y₁} {p₁ : P₁ ⟶ X₀₀} {q₁ : P₁ ⟶ X₁₁} {p₂ : P₂ ⟶ X₁₀} {q₂ : P₂ ⟶ Y₁}
    {p : P ⟶ X₀₀} {q : P ⟶ Y₁} (h₁ : IsPullback p₁ q₁ γ₀ ε₁) (h₂ : IsPullback p₂ q₂ γ₀' ε₂)
    (h : IsPullback p q g₀ ε₂) (eg₀ : γ₀ ≫ γ₀' = g₀) (eg₁ : γ₁ ≫ γ₁' = g₁)
    (δ₁ : X ⟶ P₁) (a₁ : δ₁ ≫ p₁ = ε₀) (b₁ : δ₁ ≫ q₁ = γ₁)
    (δ₂ : X₁₁ ⟶ P₂) (a₂ : δ₂ ≫ p₂ = ε₁) (b₂ : δ₂ ≫ q₂ = γ₁')
    (δ : X ⟶ P) (a : δ ≫ p = ε₀) (b : δ ≫ q = g₁)
    (hδ₁ : (T.adm ⊓ K.coAdm) δ₁) (hδ₂ : (T.adm ⊓ K.coAdm) δ₂) (hδ : (T.adm ⊓ K.coAdm) δ)
    (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁) (hε₂ : K.coAdm ε₂) (hγ₀ : T.vert γ₀) (hγ₁ : T.vert γ₁)
    (hγ₀' : T.vert γ₀') (hγ₁' : T.vert γ₁') (hg₀ : T.vert g₀) (hg₁ : T.vert g₁) :
    E.squareCell h δ a b hδ hε₀ hε₂ hg₀ hg₁ =
      (K.starCoAdm Φ).map (K.coAdm.locHomOp ε₀ hε₀) ◁
        ((Corr.restrictVert Φ).mapComp' (T.vert.locHom γ₁ hγ₁) (T.vert.locHom γ₁' hγ₁')
          (T.vert.locHom g₁ hg₁) (by subst eg₁; rfl)).hom ≫ (α_ _ _ _).inv ≫
      E.squareCell h₁ δ₁ a₁ b₁ hδ₁ hε₀ hε₁ hγ₀ hγ₁ ▷
        (Corr.restrictVert Φ).map (T.vert.locHom γ₁' hγ₁') ≫ (α_ _ _ _).hom ≫
      (Corr.restrictVert Φ).map (T.vert.locHom γ₀ hγ₀) ◁
        E.squareCell h₂ δ₂ a₂ b₂ hδ₂ hε₁ hε₂ hγ₀' hγ₁' ≫ (α_ _ _ _).inv ≫
      ((Corr.restrictVert Φ).mapComp' (T.vert.locHom γ₀ hγ₀) (T.vert.locHom γ₀' hγ₀')
          (T.vert.locHom g₀ hg₀) (by subst eg₀; rfl)).inv ▷
        (K.starCoAdm Φ).map (K.coAdm.locHomOp ε₂ hε₂) := by
  have hp₁ := coAdm_fst h₁ hγ₀ hε₁
  have hq₁ := vert_snd h₁ hγ₀ hε₁
  have hp₂ := coAdm_fst h₂ hγ₀' hε₂
  have hp := coAdm_fst h hg₀ hε₂
  have hq := vert_snd h hg₀ hε₂
  -- `r : P → P₂` is the base change of `γ₀`, and `d : P₁ → P` is the base change of `δ₂` along `r`
  obtain ⟨r, d, hr₂, hpr, hr, hd₁, hd, hdW, e⟩ := exists_defect_vert h₁ h₂ h eg₀ eg₁ δ₁ a₁ b₁ δ₂ a₂
    b₂ δ a b hδ₂ hγ₀ hp₂
  have hdq : d ≫ q = q₁ ≫ γ₁' := by rw [← hr₂, reassoc_of% hd.w, b₂]
  have hk : T.vert (q₁ ≫ γ₁') := T.vert.comp_mem _ _ hq₁ hγ₁'
  have H₁ := (((isCell_squareCell E h₁ δ₁ a₁ b₁ hδ₁ hε₀ hε₁ hγ₀ hγ₁ hp₁ hq₁).whiskerRight
    (Φ.map (vertSpan K γ₁' hγ₁'))).congr_left
      (x' := Φ.map (horizSpan K p hp) ≫ Φ.map (horizSpan K d hdW.2))
      (horizHoriz hd₁ _ _ _).inv).congr_right
      (y' := Φ.map (vertSpan K d (T.adm_le_vert _ hdW.1)) ≫ Φ.map (vertSpan K q hq))
      ((vertVert rfl _ _ hk).hom ≫ (vertVert hdq _ _ _).inv)
  have H₂ := (isCell_vert E hd hδ₂ hdW hr hq₁ (((isCell_squareCell E h₂ δ₂ a₂ b₂ hδ₂ hε₁ hε₂ hγ₀'
    hγ₁' hp₂ (vert_snd h₂ hγ₀' hε₂)).whiskerLeft (Φ.map (vertSpan K γ₀ hγ₀))).congr_left
      (x' := Φ.map (horizSpan K p hp) ≫ Φ.map (vertSpan K r hr))
      ((vertHoriz hpr _ _ hp hr).hom ≫ (horizVert _ _ _ _).inv))).congr_right
      (y' := Φ.map (vertSpan K q hq)) (vertVert hr₂ _ _ _).hom
  have : Mono d := K.mono_of_adm_of_coAdm _ hdW
  have : Mono δ := K.mono_of_adm_of_coAdm _ hδ
  have hv : IsRigid ((vertSpan K γ₀ hγ₀ ≫ horizSpan K ε₁ hε₁) ≫ vertSpan K γ₁' hγ₁') :=
    (isRigid_span_of_isPullback h d hd₁ hdq hp₁ hk).of_hom
      ((compIso (.of_id_fst (f := q₁)) (Category.id_comp _) rfl _ _).inv ≫
        (vertHoriz h₁ _ _ hp₁ hq₁).inv ▷ _)
  exact ((isCell_squareCell E h δ a b hδ hε₀ hε₂ hg₀ hg₁ hp hq).eq_of_isRigid
    (((isCell_comp E e hδ₁ hdW hδ H₁ (H₂.comp_left (α_ _ _ _).hom) hv).comp_left
      (Φ.map (horizSpan K ε₀ hε₀) ◁ (vertComp Φ eg₁ hγ₁ hγ₁' hg₁).hom ≫ (α_ _ _ _).inv)).comp_right
      ((α_ _ _ _).inv ≫ (vertComp Φ eg₀ hγ₀ hγ₀' hg₀).inv ▷ Φ.map (horizSpan K ε₂ hε₂)))
    ((isRigid_span_of_isPullback h δ a b hε₀ hg₁).of_hom (horizVert _ _ _ _).inv)
    (isRigid_vertHoriz h hg₀ hε₂)).trans (pasting_aux _ _ _ _ _ _ _)

/-- The 2-morphism of two squares pasted along co-admissible maps, `ε₀'` followed by `ε₀` and `ε₁'`
followed by `ε₁`, is the composite of the 2-morphisms of the squares. -/
theorem squareCell_horiz {X X' X₀₀ X₁₁ X₁₀ X₁₂ P₁ P₂ P : C} {ε₀ : X ⟶ X₀₀} {γ₁ : X ⟶ X₁₁}
    {γ₀ : X₀₀ ⟶ X₁₀} {ε₁ : X₁₁ ⟶ X₁₀} {ε₀' : X' ⟶ X} {γ₂ : X' ⟶ X₁₂} {ε₁' : X₁₂ ⟶ X₁₁}
    {e₀ : X' ⟶ X₀₀} {e₁ : X₁₂ ⟶ X₁₀} {p₁ : P₁ ⟶ X₀₀} {q₁ : P₁ ⟶ X₁₁} {p₂ : P₂ ⟶ X}
    {q₂ : P₂ ⟶ X₁₂} {p : P ⟶ X₀₀} {q : P ⟶ X₁₂} (h₁ : IsPullback p₁ q₁ γ₀ ε₁)
    (h₂ : IsPullback p₂ q₂ γ₁ ε₁') (h : IsPullback p q γ₀ e₁) (ee₀ : ε₀' ≫ ε₀ = e₀)
    (ee₁ : ε₁' ≫ ε₁ = e₁) (δ₁ : X ⟶ P₁) (a₁ : δ₁ ≫ p₁ = ε₀) (b₁ : δ₁ ≫ q₁ = γ₁)
    (δ₂ : X' ⟶ P₂) (a₂ : δ₂ ≫ p₂ = ε₀') (b₂ : δ₂ ≫ q₂ = γ₂)
    (δ : X' ⟶ P) (a : δ ≫ p = e₀) (b : δ ≫ q = γ₂)
    (hδ₁ : (T.adm ⊓ K.coAdm) δ₁) (hδ₂ : (T.adm ⊓ K.coAdm) δ₂) (hδ : (T.adm ⊓ K.coAdm) δ)
    (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁) (hε₀' : K.coAdm ε₀') (hε₁' : K.coAdm ε₁')
    (he₀ : K.coAdm e₀) (he₁ : K.coAdm e₁) (hγ₀ : T.vert γ₀) (hγ₁ : T.vert γ₁) (hγ₂ : T.vert γ₂) :
    E.squareCell h δ a b hδ he₀ he₁ hγ₀ hγ₂ =
      ((K.starCoAdm Φ).mapComp' (K.coAdm.locHomOp ε₀ hε₀) (K.coAdm.locHomOp ε₀' hε₀')
          (K.coAdm.locHomOp e₀ he₀) (by subst ee₀; rfl)).hom ▷
        (Corr.restrictVert Φ).map (T.vert.locHom γ₂ hγ₂) ≫ (α_ _ _ _).hom ≫
      (K.starCoAdm Φ).map (K.coAdm.locHomOp ε₀ hε₀) ◁
        E.squareCell h₂ δ₂ a₂ b₂ hδ₂ hε₀' hε₁' hγ₁ hγ₂ ≫ (α_ _ _ _).inv ≫
      E.squareCell h₁ δ₁ a₁ b₁ hδ₁ hε₀ hε₁ hγ₀ hγ₁ ▷
        (K.starCoAdm Φ).map (K.coAdm.locHomOp ε₁' hε₁') ≫ (α_ _ _ _).hom ≫
      (Corr.restrictVert Φ).map (T.vert.locHom γ₀ hγ₀) ◁
        ((K.starCoAdm Φ).mapComp' (K.coAdm.locHomOp ε₁ hε₁) (K.coAdm.locHomOp ε₁' hε₁')
          (K.coAdm.locHomOp e₁ he₁) (by subst ee₁; rfl)).inv := by
  have hq₁ := vert_snd h₁ hγ₀ hε₁
  have hp₂ := coAdm_fst h₂ hγ₁ hε₁'
  have hq₂ := vert_snd h₂ hγ₁ hε₁'
  have hp := coAdm_fst h hγ₀ he₁
  have hq := vert_snd h hγ₀ he₁
  -- `s : P → P₁` is the base change of `ε₁'`, and `d : P₂ → P` is the base change of `δ₁` along `s`
  obtain ⟨s, hs₁, hs₂⟩ := h₁.exists_lift p (q ≫ ε₁') (by rw [Category.assoc, ee₁, h.w])
  have hsq : IsPullback s q q₁ ε₁' := .of_right (by rwa [hs₁, ee₁]) hs₂ h₁
  have hs := coAdm_fst hsq hq₁ hε₁'
  obtain ⟨d, hd₁, hd₂⟩ := hsq.exists_lift (p₂ ≫ δ₁) q₂ (by rw [Category.assoc, b₁, h₂.w])
  have hd : IsPullback p₂ d δ₁ s := .of_bot (by rwa [hd₂, b₁]) hd₁.symm hsq
  have hdp : d ≫ p = p₂ ≫ ε₀ := by rw [← hs₁, reassoc_of% hd₁, a₁]
  have hdW : (T.adm ⊓ K.coAdm) d :=
    ⟨(T.adm_isStableUnderBaseChangeAgainst_horiz.isStableUnderBaseChangeAlong _
      (K.coAdm_le_horiz _ hs)).of_isPullback hd hδ₁.1,
      K.coAdm_hasOfPostcompProperty.of_postcomp d s hs
        (by rw [hd₁]; exact K.coAdm.comp_mem _ _ hp₂ hδ₁.2)⟩
  have e : δ₂ ≫ d = δ := h.hom_ext (by rw [Category.assoc, hdp, reassoc_of% a₂, ee₀, a])
    (by rw [Category.assoc, hd₂, b₂, b])
  have hk : K.coAdm (p₂ ≫ ε₀) := K.coAdm.comp_mem _ _ hp₂ hε₀
  have H₂ := (((isCell_squareCell E h₂ δ₂ a₂ b₂ hδ₂ hε₀' hε₁' hγ₁ hγ₂ hp₂ hq₂).whiskerLeft
    (Φ.map (horizSpan K ε₀ hε₀))).congr_left
      (x' := Φ.map (horizSpan K p hp) ≫ Φ.map (horizSpan K d hdW.2))
      ((horizHoriz rfl _ _ hk).hom ≫ (horizHoriz hdp _ _ _).inv)).congr_right
      (y' := Φ.map (vertSpan K d (T.adm_le_vert _ hdW.1)) ≫ Φ.map (vertSpan K q hq))
      (vertVert hd₂ _ _ _).inv
  have H₁ := (isCell_horiz E hd hδ₁ hdW hs hp₂ (((isCell_squareCell E h₁ δ₁ a₁ b₁ hδ₁ hε₀ hε₁ hγ₀
    hγ₁ (coAdm_fst h₁ hγ₀ hε₁) hq₁).whiskerRight (Φ.map (horizSpan K ε₁' hε₁'))).congr_right
      (y' := Φ.map (horizSpan K s hs) ≫ Φ.map (vertSpan K q hq))
      ((vertHoriz hsq _ _ hs hq).hom ≫ (horizVert _ _ _ _).inv))).congr_left
      (x' := Φ.map (horizSpan K p hp)) (horizHoriz hs₁ _ _ _).hom
  have : Mono d := K.mono_of_adm_of_coAdm _ hdW
  have : Mono δ := K.mono_of_adm_of_coAdm _ hδ
  have hv : IsRigid (horizSpan K ε₀ hε₀ ≫ vertSpan K γ₁ hγ₁ ≫ horizSpan K ε₁' hε₁') :=
    (isRigid_span_of_isPullback h d hdp hd₂ hk hq₂).of_hom
      ((compIso (.of_id_snd (f := p₂)) rfl (Category.id_comp _) _ _).inv ≫
        _ ◁ (vertHoriz h₂ _ _ hp₂ hq₂).inv)
  exact ((isCell_squareCell E h δ a b hδ he₀ he₁ hγ₀ hγ₂ hp hq).eq_of_isRigid
    (((isCell_comp E e hδ₂ hdW hδ H₂ (H₁.comp_left (α_ _ _ _).inv) hv).comp_left
      ((horizComp Φ ee₀ hε₀' hε₀ he₀).hom ▷ Φ.map (vertSpan K γ₂ hγ₂) ≫ (α_ _ _ _).hom)).comp_right
      ((α_ _ _ _).hom ≫ Φ.map (vertSpan K γ₀ hγ₀) ◁ (horizComp Φ ee₁ hε₁' hε₁ he₁).inv))
    ((isRigid_span_of_isPullback h δ a b he₀ hγ₂).of_hom (horizVert _ _ _ _).inv)
    (isRigid_vertHoriz h hγ₀ he₁)).trans (pasting_aux _ _ _ _ _ _ _)

end ComplementaryLemmas.TriDiagram
