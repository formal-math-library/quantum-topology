import Canon.Lemmas.ComplementaryLemmas.TriDiagram.Pasting

/-!
# The 2-morphisms of Cartesian squares and of identity squares

On a Cartesian square the 2-morphism that the extension `E` attaches to the square is the base
change isomorphism (`squareCell_of_isPullback`). On an identity square, in either direction, it is
the identity (`squareCell_id_vert`, `squareCell_id_horiz`). It does not depend on the choice of the
fibre product (`squareCell_eq`).
-/

universe v u w w' w''

open CategoryTheory Bicategory Limits

namespace ComplementaryLemmas.TriDiagram

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} {K : CoAdmissibleClass T}
  {S : Type w} [Bicategory.{w', w''} S] {Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S}
  (E : K.AdmExtension Φ) {X Y P : C}

/-- The counit of `Φ(δ) ⊣ Φ*(δ)` is a value of `Φ` if `δ` is an isomorphism. -/
theorem isImage_counit (δ : X ⟶ Y) [IsIso δ] (hδ : (T.adm ⊓ K.coAdm) δ) :
    IsImage Φ (adjunction E δ hδ).counit := by
  let e : X ≅ Y := asIso δ
  let i : span K δ δ hδ.2 (T.adm_le_vert _ hδ.1) ≅ 𝟙 (⟨Y⟩ : Corr _) :=
    Core.isoMk (Span.mkIso e (Category.comp_id δ) (Category.comp_id δ))
  rw [counit_eq_of_isImage Φ (adjunction E δ hδ) (isRigid_vertSpan _ _)
    ((Φ.mapComp _ _).inv ≫ Φ.map₂ ((horizVert _ _ _ _).hom ≫ i.hom) ≫ (Φ.mapId _).hom)]
  infer_instance

section

variable {X₀₀ X₁₁ X₁₀ : C} {ε₀ : X ⟶ X₀₀} {γ₁ : X ⟶ X₁₁} {γ₀ : X₀₀ ⟶ X₁₀} {ε₁ : X₁₁ ⟶ X₁₀}
  {p : P ⟶ X₀₀} {q : P ⟶ X₁₁} (h : IsPullback p q γ₀ ε₁)

/-- On a Cartesian square, the 2-morphism that the extension attaches to the square is the base
change isomorphism. -/
theorem squareCell_of_isPullback (h' : IsPullback ε₀ γ₁ γ₀ ε₁) (δ : X ⟶ P) (a : δ ≫ p = ε₀)
    (b : δ ≫ q = γ₁) (hδ : (T.adm ⊓ K.coAdm) δ) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁)
    (hγ₀ : T.vert γ₀) (hγ₁ : T.vert γ₁) :
    E.squareCell h δ a b hδ hε₀ hε₁ hγ₀ hγ₁ = K.baseChangeTwoCell Φ h' hε₀ hε₁ hγ₀ hγ₁ := by
  have : IsIso δ := by
    have : δ = (h'.isoIsPullback _ _ h).hom := h.hom_ext
      (by rw [a, h'.isoIsPullback_hom_fst]) (by rw [b, h'.isoIsPullback_hom_snd])
    rw [this]
    infer_instance
  have := isImage_counit E δ hδ
  have := (isCell_squareCell E h δ a b hδ hε₀ hε₁ hγ₀ hγ₁ (coAdm_fst h hγ₀ hε₁)
    (vert_snd h hγ₀ hε₁)).isImage
  exact IsImage.eq_right Φ (x := Φ.map (horizSpan K ε₀ hε₀) ≫ Φ.map (vertSpan K γ₁ hγ₁))
    (y := Φ.map (vertSpan K γ₀ hγ₀) ≫ Φ.map (horizSpan K ε₁ hε₁)) (isRigid_vertHoriz h hγ₀ hε₁)
    _ (baseChange Φ h' hε₀ hε₁ hγ₀ hγ₁)

/-- The 2-morphism of a square does not depend on the choice of the fibre product. -/
theorem squareCell_eq {P' : C} {p' : P' ⟶ X₀₀} {q' : P' ⟶ X₁₁} (h' : IsPullback p' q' γ₀ ε₁)
    (δ : X ⟶ P) (a : δ ≫ p = ε₀) (b : δ ≫ q = γ₁) (hδ : (T.adm ⊓ K.coAdm) δ) (δ' : X ⟶ P')
    (a' : δ' ≫ p' = ε₀) (b' : δ' ≫ q' = γ₁) (hδ' : (T.adm ⊓ K.coAdm) δ') (hε₀ : K.coAdm ε₀)
    (hε₁ : K.coAdm ε₁) (hγ₀ : T.vert γ₀) (hγ₁ : T.vert γ₁) :
    E.squareCell h δ a b hδ hε₀ hε₁ hγ₀ hγ₁ = E.squareCell h' δ' a' b' hδ' hε₀ hε₁ hγ₀ hγ₁ := by
  have hp' := coAdm_fst h' hγ₀ hε₁
  have hq' := vert_snd h' hγ₀ hε₁
  let φ : P ≅ P' := h.isoIsPullback _ _ h'
  have hφ₁ : φ.hom ≫ p' = p := h.isoIsPullback_hom_fst _ _ h'
  have hφ₂ : φ.hom ≫ q' = q := h.isoIsPullback_hom_snd _ _ h'
  have hφ : (T.adm ⊓ K.coAdm) φ.hom := ⟨T.adm.of_isIso _, K.coAdm.of_isIso _⟩
  have e : δ ≫ φ.hom = δ' := h'.hom_ext (by rw [Category.assoc, hφ₁, a, a'])
    (by rw [Category.assoc, hφ₂, b, b'])
  have := isImage_counit E φ.hom hφ
  have : Mono δ := K.mono_of_adm_of_coAdm _ hδ
  have H := ((isCell_squareCell E h δ a b hδ hε₀ hε₁ hγ₀ hγ₁ (coAdm_fst h hγ₀ hε₁)
    (vert_snd h hγ₀ hε₁)).congr_left
      (x' := Φ.map (horizSpan K p' hp') ≫ Φ.map (horizSpan K φ.hom hφ.2))
      (horizHoriz hφ₁ _ _ _).inv).congr_right
      (y' := Φ.map (vertSpan K φ.hom (T.adm_le_vert _ hφ.1)) ≫ Φ.map (vertSpan K q' hq'))
      (vertVert hφ₂ _ _ _).inv
  have H' : IsCell Φ (adjunction E φ.hom hφ).counit (Φ.map (horizSpan K p' hp'))
      (Φ.map (vertSpan K q' hq')) (𝟙 (Φ.map (vertSpan K γ₀ hγ₀) ≫ Φ.map (horizSpan K ε₁ hε₁))) :=
    IsCell.of_isImage _ ((horizVert _ _ _ _).hom ≫ (vertHoriz h' _ _ hp' hq').inv)
  have hv := isRigid_vertHoriz h hγ₀ hε₁
  exact (Category.comp_id _).symm.trans ((isCell_comp E e hδ hφ hδ' H H' hv).eq_of_isRigid
    (isCell_squareCell E h' δ' a' b' hδ' hε₀ hε₁ hγ₀ hγ₁ hp' hq')
    ((isRigid_span_of_isPullback h δ a b hε₀ hγ₁).of_hom (horizVert _ _ _ _).inv) hv)

end

/-- The 2-morphism of a square whose co-admissible maps are identities is the identity. -/
theorem squareCell_id_horiz {ε₀ : X ⟶ X} {γ : X ⟶ Y} {ε₁ : Y ⟶ Y} {p : P ⟶ X} {q : P ⟶ Y}
    (h : IsPullback p q γ ε₁) (e₀ : ε₀ = 𝟙 X) (e₁ : ε₁ = 𝟙 Y) (δ : X ⟶ P) (a : δ ≫ p = ε₀)
    (b : δ ≫ q = γ) (hδ : (T.adm ⊓ K.coAdm) δ) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁)
    (hγ : T.vert γ) :
    E.squareCell h δ a b hδ hε₀ hε₁ hγ hγ =
      ((K.starCoAdm Φ).mapId' (K.coAdm.locHomOp ε₀ hε₀) (by subst e₀; rfl)).hom ▷
        (Corr.restrictVert Φ).map (T.vert.locHom γ hγ) ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
      (Corr.restrictVert Φ).map (T.vert.locHom γ hγ) ◁
        ((K.starCoAdm Φ).mapId' (K.coAdm.locHomOp ε₁ hε₁) (by subst e₁; rfl)).inv := by
  have h' : IsPullback ε₀ γ γ ε₁ := by
    subst e₀ e₁
    exact .of_id_fst
  let m : Φ.map (horizSpan K ε₀ hε₀) ≅ 𝟙 (Φ.obj ⟨X⟩) :=
    (K.starCoAdm Φ).mapId' (K.coAdm.locHomOp ε₀ hε₀) (by subst e₀; rfl)
  let n : Φ.map (horizSpan K ε₁ hε₁) ≅ 𝟙 (Φ.obj ⟨Y⟩) :=
    (K.starCoAdm Φ).mapId' (K.coAdm.locHomOp ε₁ hε₁) (by subst e₁; rfl)
  have : IsImage Φ m.hom := isImage_mapId' (Corr.horizFunctor
    (K := K.coAdmTriple.toCorrespondenceClasses) K.coAdm le_rfl) Φ (K.coAdm.locHomOp ε₀ hε₀)
      (by subst e₀; rfl)
  have : IsImage Φ n.hom := isImage_mapId' (Corr.horizFunctor
    (K := K.coAdmTriple.toCorrespondenceClasses) K.coAdm le_rfl) Φ (K.coAdm.locHomOp ε₁ hε₁)
      (by subst e₁; rfl)
  rw [squareCell_of_isPullback E h h']
  exact IsImage.eq_right Φ (isRigid_vertHoriz h hγ hε₁) (baseChange Φ h' hε₀ hε₁ hγ hγ)
    (m.hom ▷ Φ.map (vertSpan K γ hγ) ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ Φ.map (vertSpan K γ hγ) ◁ n.inv)

/-- The 2-morphism of a square whose vertical maps are identities is the identity. -/
theorem squareCell_id_vert {ε : X ⟶ Y} {γ₁ : X ⟶ X} {γ₀ : Y ⟶ Y} {p : P ⟶ Y} {q : P ⟶ X}
    (h : IsPullback p q γ₀ ε) (e₀ : γ₀ = 𝟙 Y) (e₁ : γ₁ = 𝟙 X) (δ : X ⟶ P) (a : δ ≫ p = ε)
    (b : δ ≫ q = γ₁) (hδ : (T.adm ⊓ K.coAdm) δ) (hε : K.coAdm ε) (hγ₀ : T.vert γ₀)
    (hγ₁ : T.vert γ₁) :
    E.squareCell h δ a b hδ hε hε hγ₀ hγ₁ =
      (K.starCoAdm Φ).map (K.coAdm.locHomOp ε hε) ◁
        ((Corr.restrictVert Φ).mapId' (T.vert.locHom γ₁ hγ₁) (by subst e₁; rfl)).hom ≫
        (ρ_ _).hom ≫ (λ_ _).inv ≫
      ((Corr.restrictVert Φ).mapId' (T.vert.locHom γ₀ hγ₀) (by subst e₀; rfl)).inv ▷
        (K.starCoAdm Φ).map (K.coAdm.locHomOp ε hε) := by
  have h' : IsPullback ε γ₁ γ₀ ε := by
    subst e₀ e₁
    exact .of_id_snd
  let m : Φ.map (vertSpan K γ₁ hγ₁) ≅ 𝟙 (Φ.obj ⟨X⟩) :=
    (Corr.restrictVert Φ).mapId' (T.vert.locHom γ₁ hγ₁) (by subst e₁; rfl)
  let n : Φ.map (vertSpan K γ₀ hγ₀) ≅ 𝟙 (Φ.obj ⟨Y⟩) :=
    (Corr.restrictVert Φ).mapId' (T.vert.locHom γ₀ hγ₀) (by subst e₀; rfl)
  have : IsImage Φ m.hom := isImage_mapId' (Corr.vertFunctor
    (K := K.coAdmTriple.toCorrespondenceClasses) T.vert le_rfl) Φ (T.vert.locHom γ₁ hγ₁)
      (by subst e₁; rfl)
  have : IsImage Φ n.hom := isImage_mapId' (Corr.vertFunctor
    (K := K.coAdmTriple.toCorrespondenceClasses) T.vert le_rfl) Φ (T.vert.locHom γ₀ hγ₀)
      (by subst e₀; rfl)
  rw [squareCell_of_isPullback E h h']
  exact IsImage.eq_right Φ (isRigid_vertHoriz h hγ₀ hε) (baseChange Φ h' hε hε hγ₀ hγ₁)
    (Φ.map (horizSpan K ε hε) ◁ m.hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
      n.inv ▷ Φ.map (horizSpan K ε hε))

end ComplementaryLemmas.TriDiagram
