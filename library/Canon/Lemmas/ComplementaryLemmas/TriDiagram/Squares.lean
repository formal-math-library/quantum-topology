import Canon.Lemmas.ComplementaryLemmas.TriDiagram.Identity
import Canon.Lemmas.ComplementaryLemmas.TriDiagram.MatePasting

/-!
# The 2-morphisms of squares, for the chosen fibre products

The pasting laws and the identity laws of the 2-morphism that the extension `E` attaches to a
commutative square with defect in `adm ∩ co-adm`, in terms of the chosen fibre product.
-/

universe v u w w' w''

open CategoryTheory Bicategory Limits

namespace ComplementaryLemmas.TriDiagram

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} {K : CoAdmissibleClass T}
  {S : Type w} [Bicategory.{w', w''} S] {Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S}
  {X Y Z X' Y' Z' : C}

/-- Composites of vertical maps. -/
theorem locHom_comp {γ : X ⟶ Y} {γ' : Y ⟶ Z} {γ'' : X ⟶ Z} (h : γ ≫ γ' = γ'') (hγ : T.vert γ)
    (hγ' : T.vert γ') (hγ'' : T.vert γ'') :
    T.vert.locHom γ hγ ≫ T.vert.locHom γ' hγ' = T.vert.locHom γ'' hγ'' := by
  subst h
  rfl

/-- Identities as vertical maps. -/
theorem locHom_id {γ : X ⟶ X} (h : γ = 𝟙 X) (hγ : T.vert γ) : T.vert.locHom γ hγ = 𝟙 _ := by
  subst h
  rfl

section

variable (Φ)

/-- `Φ` of an identity map. -/
noncomputable def vertId {γ : X ⟶ X} (h : γ = 𝟙 X) (hγ : T.vert γ) :
    Φ.map (vertSpan K γ hγ) ≅ 𝟙 (Φ.obj ⟨X⟩) :=
  (Corr.restrictVert Φ).mapId' (T.vert.locHom γ hγ) (locHom_id h hγ)

/-- `Φ*` of an identity map. -/
noncomputable def horizId {ε : X ⟶ X} (h : ε = 𝟙 X) (hε : K.coAdm ε) :
    Φ.map (horizSpan K ε hε) ≅ 𝟙 (Φ.obj ⟨X⟩) :=
  (K.starCoAdm Φ).mapId' (K.coAdm.locHomOp ε hε) (by subst h; rfl)

end

/-- A vertical and a co-admissible map with the same target have a fibre product. -/
theorem hasPullback {γ : X ⟶ Z} {ε : Y ⟶ Z} (hγ : T.vert γ) (hε : K.coAdm ε) : HasPullback γ ε :=
  have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert) (K.coAdm_le_horiz _ hε) hγ
  hasPullback_symmetry ε γ

/-- The defect of two squares pasted along vertical maps lies in `adm ∩ co-adm` if the defects of
the squares do. -/
theorem defectIn_vert {ε₀ : X ⟶ X'} {ε₁ : Y ⟶ Y'} {ε₂ : Z ⟶ Z'} {γ₁ : X ⟶ Y} {γ₁' : Y ⟶ Z}
    {g₁ : X ⟶ Z} {γ₀ : X' ⟶ Y'} {γ₀' : Y' ⟶ Z'} {g₀ : X' ⟶ Z'} (s : CommSq ε₀ γ₁ γ₀ ε₁)
    (s' : CommSq ε₁ γ₁' γ₀' ε₂) (s'' : CommSq ε₀ g₁ g₀ ε₂) (eg₀ : γ₀ ≫ γ₀' = g₀)
    (eg₁ : γ₁ ≫ γ₁' = g₁) (hε₁ : K.coAdm ε₁) (hε₂ : K.coAdm ε₂) (hγ₀ : T.vert γ₀)
    (hγ₀' : T.vert γ₀') (hg₀ : T.vert g₀)
    (hδ : T.DefectIn (T.adm ⊓ K.coAdm) s hγ₀ (K.coAdm_le_horiz _ hε₁))
    (hδ' : T.DefectIn (T.adm ⊓ K.coAdm) s' hγ₀' (K.coAdm_le_horiz _ hε₂)) :
    T.DefectIn (T.adm ⊓ K.coAdm) s'' hg₀ (K.coAdm_le_horiz _ hε₂) := by
  have := hasPullback hγ₀ hε₁
  have := hasPullback hγ₀' hε₂
  have := hasPullback hg₀ hε₂
  obtain ⟨r, d, -, -, -, -, -, hd, e⟩ := exists_defect_vert (.of_hasPullback γ₀ ε₁)
    (.of_hasPullback γ₀' ε₂) (.of_hasPullback g₀ ε₂) eg₀ eg₁ s.defect (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) s'.defect (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    s''.defect (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hδ' hγ₀
    (coAdm_fst (.of_hasPullback γ₀' ε₂) hγ₀' hε₂)
  change (T.adm ⊓ K.coAdm) s''.defect
  rw [← e]
  exact ⟨T.adm.comp_mem _ _ hδ.1 hd.1, K.coAdm.comp_mem _ _ hδ.2 hd.2⟩

variable (E : K.AdmExtension Φ)

/-- The 2-morphism of two squares pasted along vertical maps, for the chosen fibre products. -/
theorem defectCell_vert {ε₀ : X ⟶ X'} {ε₁ : Y ⟶ Y'} {ε₂ : Z ⟶ Z'} {γ₁ : X ⟶ Y} {γ₁' : Y ⟶ Z}
    {g₁ : X ⟶ Z} {γ₀ : X' ⟶ Y'} {γ₀' : Y' ⟶ Z'} {g₀ : X' ⟶ Z'} (s : CommSq ε₀ γ₁ γ₀ ε₁)
    (s' : CommSq ε₁ γ₁' γ₀' ε₂) (s'' : CommSq ε₀ g₁ g₀ ε₂) (eg₀ : γ₀ ≫ γ₀' = g₀)
    (eg₁ : γ₁ ≫ γ₁' = g₁) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁) (hε₂ : K.coAdm ε₂)
    (hγ₀ : T.vert γ₀) (hγ₁ : T.vert γ₁) (hγ₀' : T.vert γ₀') (hγ₁' : T.vert γ₁') (hg₀ : T.vert g₀)
    (hg₁ : T.vert g₁) (hδ) (hδ') (hδ'') :
    E.defectCell s'' hε₀ hε₂ hg₀ hg₁ hδ'' =
      Φ.map (horizSpan K ε₀ hε₀) ◁ (vertComp Φ eg₁ hγ₁ hγ₁' hg₁).hom ≫
      leftAdjointSquare.hcomp (E.defectCell s hε₀ hε₁ hγ₀ hγ₁ hδ)
        (E.defectCell s' hε₁ hε₂ hγ₀' hγ₁' hδ') ≫
      (vertComp Φ eg₀ hγ₀ hγ₀' hg₀).inv ▷ Φ.map (horizSpan K ε₂ hε₂) := by
  have := hasPullback hγ₀ hε₁
  have := hasPullback hγ₀' hε₂
  have := hasPullback hg₀ hε₂
  exact (squareCell_vert E (.of_hasPullback γ₀ ε₁) (.of_hasPullback γ₀' ε₂) (.of_hasPullback g₀ ε₂)
    eg₀ eg₁ _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) _ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hδ hδ' hδ'' hε₀
    hε₁ hε₂ hγ₀ hγ₁ hγ₀' hγ₁' hg₀ hg₁).trans (comp_hcomp_comp _ _ _ _)

/-- The 2-morphism of two squares pasted along co-admissible maps, for the chosen fibre products. -/
theorem defectCell_horiz {ε : X ⟶ Y} {ε' : Y ⟶ Z} {e : X ⟶ Z} {ζ : X' ⟶ Y'} {ζ' : Y' ⟶ Z'}
    {z : X' ⟶ Z'} {γ₀ : X ⟶ X'} {γ₁ : Y ⟶ Y'} {γ₂ : Z ⟶ Z'} (s : CommSq ε γ₀ γ₁ ζ)
    (s' : CommSq ε' γ₁ γ₂ ζ') (s'' : CommSq e γ₀ γ₂ z) (ee : ε ≫ ε' = e) (ez : ζ ≫ ζ' = z)
    (hε : K.coAdm ε) (hε' : K.coAdm ε') (he : K.coAdm e) (hζ : K.coAdm ζ) (hζ' : K.coAdm ζ')
    (hz : K.coAdm z) (hγ₀ : T.vert γ₀) (hγ₁ : T.vert γ₁) (hγ₂ : T.vert γ₂) (hδ) (hδ') (hδ'') :
    E.defectCell s'' he hz hγ₂ hγ₀ hδ'' =
      (horizComp Φ ee hε hε' he).hom ▷ Φ.map (vertSpan K γ₀ hγ₀) ≫
      leftAdjointSquare.vcomp (E.defectCell s' hε' hζ' hγ₂ hγ₁ hδ')
        (E.defectCell s hε hζ hγ₁ hγ₀ hδ) ≫
      Φ.map (vertSpan K γ₂ hγ₂) ◁ (horizComp Φ ez hζ hζ' hz).inv := by
  have := hasPullback hγ₁ hζ
  have := hasPullback hγ₂ hζ'
  have := hasPullback hγ₂ hz
  exact (squareCell_horiz E (.of_hasPullback γ₂ ζ') (.of_hasPullback γ₁ ζ) (.of_hasPullback γ₂ z) ee
    ez _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) _ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hδ' hδ hδ'' hε'
    hζ' hε hζ he hz hγ₂ hγ₁ hγ₀).trans (comp_vcomp_comp _ _ _ _)

/-- The 2-morphism of a square whose co-admissible maps are identities is the identity. -/
theorem defectCell_id_horiz {ε₀ : X ⟶ X} {γ : X ⟶ Y} {ε₁ : Y ⟶ Y} (s : CommSq ε₀ γ γ ε₁)
    (e₀ : ε₀ = 𝟙 X) (e₁ : ε₁ = 𝟙 Y) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁) (hγ : T.vert γ) (hδ) :
    E.defectCell s hε₀ hε₁ hγ hγ hδ =
      (horizId Φ e₀ hε₀).hom ▷ Φ.map (vertSpan K γ hγ) ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
        Φ.map (vertSpan K γ hγ) ◁ (horizId Φ e₁ hε₁).inv :=
  have := hasPullback hγ hε₁
  squareCell_id_horiz E _ e₀ e₁ _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hδ hε₀ hε₁ hγ

/-- The 2-morphism of a square whose vertical maps are identities is the identity. -/
theorem defectCell_id_vert {ε : X ⟶ Y} {γ₁ : X ⟶ X} {γ₀ : Y ⟶ Y} (s : CommSq ε γ₁ γ₀ ε)
    (e₀ : γ₀ = 𝟙 Y) (e₁ : γ₁ = 𝟙 X) (hε : K.coAdm ε) (hγ₀ : T.vert γ₀) (hγ₁ : T.vert γ₁) (hδ) :
    E.defectCell s hε hε hγ₀ hγ₁ hδ =
      Φ.map (horizSpan K ε hε) ◁ (vertId Φ e₁ hγ₁).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (vertId Φ e₀ hγ₀).inv ▷ Φ.map (horizSpan K ε hε) :=
  have := hasPullback hγ₀ hε
  squareCell_id_vert E _ e₀ e₁ _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hδ hε hγ₀ hγ₁

/-- `Φ` of a commutative square of vertical maps. -/
noncomputable def vertSquare (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S) {f : X ⟶ Y}
    {g : X ⟶ X'} {h : Y ⟶ Y'} {k : X' ⟶ Y'} (w : f ≫ h = g ≫ k) (hf : T.vert f) (hg : T.vert g)
    (hh : T.vert h) (hk : T.vert k) :
    Φ.map (vertSpan K f hf) ≫ Φ.map (vertSpan K h hh) ≅
      Φ.map (vertSpan K g hg) ≫ Φ.map (vertSpan K k hk) :=
  (Corr.restrictVert Φ).isoMapOfCommSq (t := T.vert.locHom f hf) (l := T.vert.locHom g hg)
    (r := T.vert.locHom h hh) (b := T.vert.locHom k hk) (CommSq.toLoc ⟨WideSubcategory.hom_ext _ w⟩)

/-- The relation of a cube with four co-admissible edges `b` and vertical edges `a` and `e`. -/
theorem defectCell_cube {X₀₀ X₁₀ X₀₁ X₁₁ Y₀₀ Y₁₀ Y₀₁ Y₁₁ : C} {b₀₀ : X₀₀ ⟶ Y₀₀} {b₁₀ : X₁₀ ⟶ Y₁₀}
    {b₀₁ : X₀₁ ⟶ Y₀₁} {b₁₁ : X₁₁ ⟶ Y₁₁} {a₀ : X₀₀ ⟶ X₁₀} {a₁ : X₀₁ ⟶ X₁₁} {a₀' : Y₀₀ ⟶ Y₁₀}
    {a₁' : Y₀₁ ⟶ Y₁₁} {e₀ : X₀₀ ⟶ X₀₁} {e₁ : X₁₀ ⟶ X₁₁} {e₀' : Y₀₀ ⟶ Y₀₁} {e₁' : Y₁₀ ⟶ Y₁₁}
    (w : a₀ ≫ e₁ = e₀ ≫ a₁) (w' : a₀' ≫ e₁' = e₀' ≫ a₁') (s₀ : CommSq b₀₀ a₀ a₀' b₁₀)
    (s₁ : CommSq b₀₁ a₁ a₁' b₁₁) (t₀ : CommSq b₀₀ e₀ e₀' b₀₁) (t₁ : CommSq b₁₀ e₁ e₁' b₁₁)
    (hb₀₀ : K.coAdm b₀₀) (hb₁₀ : K.coAdm b₁₀) (hb₀₁ : K.coAdm b₀₁) (hb₁₁ : K.coAdm b₁₁)
    (ha₀ : T.vert a₀) (ha₁ : T.vert a₁) (ha₀' : T.vert a₀') (ha₁' : T.vert a₁') (he₀ : T.vert e₀)
    (he₁ : T.vert e₁) (he₀' : T.vert e₀') (he₁' : T.vert e₁') (hs₀) (hs₁) (ht₀) (ht₁) :
    E.defectCell s₀ hb₀₀ hb₁₀ ha₀' ha₀ hs₀ ▷ Φ.map (vertSpan K e₁ he₁) ≫
        leftAdjointSquare.vcomp (vertSquare Φ w' ha₀' he₀' he₁' ha₁').hom
          (E.defectCell t₁ hb₁₀ hb₁₁ he₁' he₁ ht₁) =
      leftAdjointSquare.vcomp (E.defectCell t₀ hb₀₀ hb₀₁ he₀' he₀ ht₀)
          (vertSquare Φ w ha₀ he₀ he₁ ha₁).hom ≫
        Φ.map (vertSpan K e₀' he₀') ◁ E.defectCell s₁ hb₀₁ hb₁₁ ha₁' ha₁ hs₁ := by
  have hv : T.vert (a₀ ≫ e₁) := T.vert.comp_mem _ _ ha₀ he₁
  have hv' : T.vert (a₀' ≫ e₁') := T.vert.comp_mem _ _ ha₀' he₁'
  have s : CommSq b₀₀ (a₀ ≫ e₁) (a₀' ≫ e₁') b₁₁ := s₀.vert_comp t₁
  have hδ := defectIn_vert s₀ t₁ s rfl rfl hb₁₀ hb₁₁ ha₀' he₁' hv' hs₀ ht₁
  have h₁ := defectCell_vert E s₀ t₁ s rfl rfl hb₀₀ hb₁₀ hb₁₁ ha₀' ha₀ he₁' he₁ hv' hv hs₀ ht₁ hδ
  have h₂ := defectCell_vert E t₀ s₁ s w'.symm w.symm hb₀₀ hb₀₁ hb₁₁ he₀' he₀ ha₁' ha₁ hv' hv ht₀
    hs₁ hδ
  refine cube_of_pasting (vertComp Φ rfl ha₀ he₁ hv) (vertComp Φ rfl ha₀' he₁' hv')
    (vertComp Φ w.symm he₀ ha₁ hv) (vertComp Φ w'.symm he₀' ha₁' hv') ?_ ?_ (h₁.symm.trans h₂)
  · exact congrArg Iso.hom
      ((Corr.restrictVert Φ).isoMapOfCommSq_eq _ _ (locHom_comp rfl ha₀ he₁ hv))
  · exact congrArg Iso.hom
      ((Corr.restrictVert Φ).isoMapOfCommSq_eq _ _ (locHom_comp rfl ha₀' he₁' hv'))

end ComplementaryLemmas.TriDiagram
