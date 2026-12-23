import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Extension
import Canon.Lemmas.ComplementaryLemmas.TriDiagram.Counit

/-!
# The 2-morphism of a square with defect in `adm ∩ co-adm`

Let `Φ` be a pseudofunctor on the correspondences with vertical maps in `vert` and horizontal maps
in `co-adm`, and `E` its extension to `adm ∩ co-adm`. The 2-morphism that `E` attaches to a square
with fibre product `X₀₀ ←p P →q X₁₁` and defect `δ : X → P` is made of the counit of
`Φ(δ) ⊣ Φ*(δ)`, between `Φ*(p)` and `Φ(q)` (`isCell_squareCell`).
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ v u w w' w''

open CategoryTheory Bicategory Limits

namespace ComplementaryLemmas.TriDiagram

section

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {S : Type u₃} [Bicategory.{w₃, v₃} S] (G : A ⥤ᵖ B) (Φ : B ⥤ᵖ S) {a b c : A}

/-- The composition isomorphism of `G ⋙ Φ` is a value of `Φ`. -/
theorem isImage_mapComp' (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c) (h : f ≫ g = k) :
    IsImage Φ (x := Φ.map (G.map k)) (y := Φ.map (G.map f) ≫ Φ.map (G.map g))
      ((G.comp Φ).mapComp' f g k h).hom := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact IsImage.comp Φ (Φ.map₂ (G.mapComp f g).hom) (Φ.mapComp (G.map f) (G.map g)).hom

/-- The unit isomorphism of `G ⋙ Φ` is a value of `Φ`. -/
theorem isImage_mapId' (f : a ⟶ a) (h : f = 𝟙 a) :
    IsImage Φ (x := Φ.map (G.map f)) (y := 𝟙 (Φ.obj (G.obj a))) ((G.comp Φ).mapId' f h).hom := by
  subst h
  rw [Pseudofunctor.mapId'_eq_mapId]
  exact IsImage.comp Φ (Φ.map₂ (G.mapId a).hom) (Φ.mapId (G.obj a)).hom

end

variable {C : Type u} [Category.{v} C]

/-- All 2-morphisms of `Corr K` are invertible. -/
instance isGroupoid_hom {K : CorrespondenceClasses C} (a b : Corr K) : IsGroupoid (a ⟶ b) :=
  inferInstanceAs (IsGroupoid (Core (Span K.horiz K.vert a.obj b.obj)))

variable {T : AdmissibleTriple C} (K : CoAdmissibleClass T) {X Y Z W P : C}

/-- The correspondence `Y ← X → Z`. -/
def span (ε : X ⟶ Y) (γ : X ⟶ Z) (hε : K.coAdm ε) (hγ : T.vert γ) :
    (⟨Y⟩ : Corr K.coAdmTriple.toCorrespondenceClasses) ⟶ ⟨Z⟩ :=
  ⟨⟨X, ε, γ, hε, hγ⟩⟩

/-- The correspondence `X ← X → Y` of a vertical map. -/
def vertSpan (γ : X ⟶ Y) (hγ : T.vert γ) :
    (⟨X⟩ : Corr K.coAdmTriple.toCorrespondenceClasses) ⟶ ⟨Y⟩ :=
  span K (𝟙 X) γ (K.coAdm.id_mem _) hγ

/-- The correspondence `Y ← X → X` of a co-admissible map. -/
def horizSpan (ε : X ⟶ Y) (hε : K.coAdm ε) :
    (⟨Y⟩ : Corr K.coAdmTriple.toCorrespondenceClasses) ⟶ ⟨X⟩ :=
  span K ε (𝟙 X) hε (T.vert.id_mem _)

variable {K}

/-- The base change of a co-admissible map along a vertical map is co-admissible. -/
theorem coAdm_fst {p : P ⟶ X} {q : P ⟶ Y} {γ : X ⟶ Z} {ε : Y ⟶ Z} (h : IsPullback p q γ ε)
    (hγ : T.vert γ) (hε : K.coAdm ε) : K.coAdm p :=
  (K.coAdm_isStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong _ hγ).of_isPullback h.flip hε

/-- The base change of a vertical map along a co-admissible map is vertical. -/
theorem vert_snd {p : P ⟶ X} {q : P ⟶ Y} {γ : X ⟶ Z} {ε : Y ⟶ Z} (h : IsPullback p q γ ε)
    (hγ : T.vert γ) (hε : K.coAdm ε) : T.vert q :=
  (T.vert_isStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong _
    (K.coAdm_le_horiz _ hε)).of_isPullback h hγ

/-- A correspondence whose legs are jointly monic has no automorphism. -/
theorem isRigid_span {ε : X ⟶ Y} {γ : X ⟶ Z} {hε : K.coAdm ε} {hγ : T.vert γ}
    (h : ∀ g : X ⟶ X, g ≫ ε = ε → g ≫ γ = γ → g = 𝟙 _) : IsRigid (span K ε γ hε hγ) :=
  ⟨fun η θ => Corr.hom₂_ext ((h _ (CoreHom.iso η).hom.hom_l (CoreHom.iso η).hom.hom_r).trans
    (h _ (CoreHom.iso θ).hom.hom_l (CoreHom.iso θ).hom.hom_r).symm)⟩

/-- The correspondence of a vertical map has no automorphism. -/
theorem isRigid_vertSpan (γ : X ⟶ Y) (hγ : T.vert γ) : IsRigid (vertSpan K γ hγ) :=
  isRigid_span fun g h _ => (Category.comp_id g).symm.trans h

/-- The correspondence of a co-admissible map has no automorphism. -/
theorem isRigid_horizSpan (ε : X ⟶ Y) (hε : K.coAdm ε) : IsRigid (horizSpan K ε hε) :=
  isRigid_span fun g _ h => (Category.comp_id g).symm.trans h

/-- The composite of two correspondences, by a fibre product. -/
noncomputable def compIso {A A' : C} {ε : A ⟶ X} {γ : A ⟶ Y} {hε : K.coAdm ε} {hγ : T.vert γ}
    {ε' : A' ⟶ Y} {γ' : A' ⟶ Z} {hε' : K.coAdm ε'} {hγ' : T.vert γ'} {p : P ⟶ A} {q : P ⟶ A'}
    (h : IsPullback p q γ ε') {ε'' : P ⟶ X} {γ'' : P ⟶ Z} (hp : p ≫ ε = ε'') (hq : q ≫ γ' = γ'')
    (hε'' : K.coAdm ε'') (hγ'' : T.vert γ'') :
    span K ε γ hε hγ ≫ span K ε' γ' hε' hγ' ≅ span K ε'' γ'' hε'' hγ'' :=
  Core.isoMk (Corr.compIsoOfIsPullback (K := K.coAdmTriple.toCorrespondenceClasses)
    (s := ⟨A, ε, γ, hε, hγ⟩) (t := ⟨A', ε', γ', hε', hγ'⟩) ⟨P, ε'', γ'', hε'', hγ''⟩ h hp hq)

/-- `Y ← X → X` followed by `X ← X → Z` is `Y ← X → Z`. -/
noncomputable def horizVert (ε : X ⟶ Y) (γ : X ⟶ Z) (hε : K.coAdm ε) (hγ : T.vert γ) :
    horizSpan K ε hε ≫ vertSpan K γ hγ ≅ span K ε γ hε hγ :=
  compIso (IsPullback.of_id_fst (f := 𝟙 X)) (Category.id_comp _) (Category.id_comp _) _ _

/-- `X ← X → Y` followed by `Y ← Z → Z` is the correspondence of the fibre product. -/
noncomputable def vertHoriz {p : W ⟶ X} {q : W ⟶ Z} {γ : X ⟶ Y} {ε : Z ⟶ Y}
    (h : IsPullback p q γ ε) (hγ : T.vert γ) (hε : K.coAdm ε) (hp : K.coAdm p) (hq : T.vert q) :
    vertSpan K γ hγ ≫ horizSpan K ε hε ≅ span K p q hp hq :=
  compIso h (Category.comp_id _) (Category.comp_id _) _ _

/-- The correspondence of a composite of vertical maps. -/
noncomputable def vertVert {γ : X ⟶ Y} {γ' : Y ⟶ Z} {γ'' : X ⟶ Z} (h : γ ≫ γ' = γ'')
    (hγ : T.vert γ) (hγ' : T.vert γ') (hγ'' : T.vert γ'') :
    vertSpan K γ hγ ≫ vertSpan K γ' hγ' ≅ vertSpan K γ'' hγ'' :=
  compIso (IsPullback.of_id_fst (f := γ)) (Category.id_comp _) h _ _

/-- The correspondence of a composite of co-admissible maps. -/
noncomputable def horizHoriz {ε : X ⟶ Y} {ε' : Y ⟶ Z} {ε'' : X ⟶ Z} (h : ε ≫ ε' = ε'')
    (hε : K.coAdm ε) (hε' : K.coAdm ε') (hε'' : K.coAdm ε'') :
    horizSpan K ε' hε' ≫ horizSpan K ε hε ≅ horizSpan K ε'' hε'' :=
  compIso (IsPullback.of_id_snd (f := ε)) h (Category.id_comp _) _ _

/-- The correspondence of a subobject of a fibre product has no automorphism. -/
theorem isRigid_span_of_isPullback {p : P ⟶ X} {q : P ⟶ Y} {γ : X ⟶ Z} {ε : Y ⟶ Z}
    (h : IsPullback p q γ ε) (δ : W ⟶ P) [Mono δ] {ε' : W ⟶ X} {γ' : W ⟶ Y} (a : δ ≫ p = ε')
    (b : δ ≫ q = γ') (hε' : K.coAdm ε') (hγ' : T.vert γ') : IsRigid (span K ε' γ' hε' hγ') :=
  isRigid_span fun g e₁ e₂ => by
    rw [← cancel_mono δ, Category.id_comp]
    exact h.hom_ext (by rw [Category.assoc, a, e₁]) (by rw [Category.assoc, b, e₂])

/-- The composite `X ← X → Y` followed by `Y ← Z → Z` has no automorphism. -/
theorem isRigid_vertHoriz {p : P ⟶ X} {q : P ⟶ Y} {γ : X ⟶ Z} {ε : Y ⟶ Z}
    (h : IsPullback p q γ ε) (hγ : T.vert γ) (hε : K.coAdm ε) :
    IsRigid (vertSpan K γ hγ ≫ horizSpan K ε hε) :=
  (isRigid_span_of_isPullback h (𝟙 P) (Category.id_comp p) (Category.id_comp q) (coAdm_fst h hγ hε)
    (vert_snd h hγ hε)).of_hom (vertHoriz h _ _ _ _).inv

variable {S : Type w} [Bicategory.{w', w''} S]
  (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S)

/-- `Φ` of a composite of vertical maps. -/
noncomputable def vertComp {γ : X ⟶ Y} {γ' : Y ⟶ Z} {γ'' : X ⟶ Z} (h : γ ≫ γ' = γ'')
    (hγ : T.vert γ) (hγ' : T.vert γ') (hγ'' : T.vert γ'') :
    Φ.map (vertSpan K γ'' hγ'') ≅ Φ.map (vertSpan K γ hγ) ≫ Φ.map (vertSpan K γ' hγ') :=
  (Corr.restrictVert Φ).mapComp' (T.vert.locHom γ hγ) (T.vert.locHom γ' hγ')
    (T.vert.locHom γ'' hγ'') (by subst h; rfl)

/-- `vertComp` is a value of `Φ`. -/
instance isImage_vertComp {γ : X ⟶ Y} {γ' : Y ⟶ Z} {γ'' : X ⟶ Z} (h : γ ≫ γ' = γ'')
    (hγ : T.vert γ) (hγ' : T.vert γ') (hγ'' : T.vert γ'') :
    IsImage Φ (vertComp Φ h hγ hγ' hγ'').hom :=
  isImage_mapComp' (Corr.vertFunctor (K := K.coAdmTriple.toCorrespondenceClasses) T.vert le_rfl) Φ
    (T.vert.locHom γ hγ) (T.vert.locHom γ' hγ') (T.vert.locHom γ'' hγ'') (by subst h; rfl)

/-- `Φ*` of a composite of co-admissible maps. -/
noncomputable def horizComp {ε : X ⟶ Y} {ε' : Y ⟶ Z} {ε'' : X ⟶ Z} (h : ε ≫ ε' = ε'')
    (hε : K.coAdm ε) (hε' : K.coAdm ε') (hε'' : K.coAdm ε'') :
    Φ.map (horizSpan K ε'' hε'') ≅ Φ.map (horizSpan K ε' hε') ≫ Φ.map (horizSpan K ε hε) :=
  (K.starCoAdm Φ).mapComp' (K.coAdm.locHomOp ε' hε') (K.coAdm.locHomOp ε hε)
    (K.coAdm.locHomOp ε'' hε'') (by subst h; rfl)

/-- `horizComp` is a value of `Φ`. -/
instance isImage_horizComp {ε : X ⟶ Y} {ε' : Y ⟶ Z} {ε'' : X ⟶ Z} (h : ε ≫ ε' = ε'')
    (hε : K.coAdm ε) (hε' : K.coAdm ε') (hε'' : K.coAdm ε'') :
    IsImage Φ (horizComp Φ h hε hε' hε'').hom :=
  isImage_mapComp' (Corr.horizFunctor (K := K.coAdmTriple.toCorrespondenceClasses) K.coAdm le_rfl)
    Φ (K.coAdm.locHomOp ε' hε') (K.coAdm.locHomOp ε hε) (K.coAdm.locHomOp ε'' hε'')
    (by subst h; rfl)

/-- The base change isomorphism of a Cartesian square. -/
noncomputable def baseChange {ε₀ : W ⟶ X} {γ₁ : W ⟶ Y} {γ₀ : X ⟶ Z} {ε₁ : Y ⟶ Z}
    (h : IsPullback ε₀ γ₁ γ₀ ε₁) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁) (hγ₀ : T.vert γ₀)
    (hγ₁ : T.vert γ₁) : Φ.map (horizSpan K ε₀ hε₀) ≫ Φ.map (vertSpan K γ₁ hγ₁) ⟶
      Φ.map (vertSpan K γ₀ hγ₀) ≫ Φ.map (horizSpan K ε₁ hε₁) :=
  K.baseChangeTwoCell Φ h hε₀ hε₁ hγ₀ hγ₁

/-- Base change is a value of `Φ`. -/
instance isImage_baseChange {ε₀ : W ⟶ X} {γ₁ : W ⟶ Y} {γ₀ : X ⟶ Z} {ε₁ : Y ⟶ Z}
    (h : IsPullback ε₀ γ₁ γ₀ ε₁) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁) (hγ₀ : T.vert γ₀)
    (hγ₁ : T.vert γ₁) : IsImage Φ (baseChange Φ h hε₀ hε₁ hγ₀ hγ₁) := by
  obtain ⟨d, hd⟩ : ∃ d, baseChange Φ h hε₀ hε₁ hγ₀ hγ₁ =
    (Φ.mapComp _ _).inv ≫ Φ.map₂ d ≫ (Φ.mapComp _ _).hom := ⟨_, rfl⟩
  rw [hd]
  infer_instance

variable {Φ} (E : K.AdmExtension Φ)

/-- The adjunction `Φ(δ) ⊣ Φ*(δ)` of the extension. -/
noncomputable def adjunction (δ : X ⟶ Y) (hδ : (T.adm ⊓ K.coAdm) δ) :
    Φ.map (vertSpan K δ (T.adm_le_vert _ hδ.1)) ⊣ Φ.map (horizSpan K δ hδ.2) :=
  E.adj δ hδ

/-- The unit of `Φ(δ) ⊣ Φ*(δ)` is a value of `Φ`. -/
instance isImage_unit (δ : X ⟶ Y) (hδ : (T.adm ⊓ K.coAdm) δ) :
    IsImage Φ (adjunction E δ hδ).unit := by
  obtain ⟨u, hu⟩ : ∃ u, (adjunction E δ hδ).unit = (Φ.mapId _).inv ≫ Φ.map₂ u ≫
      (Φ.mapComp (vertSpan K δ (T.adm_le_vert _ hδ.1)) (horizSpan K δ hδ.2)).hom :=
    ⟨_, E.unit_eq δ hδ⟩
  rw [hu]
  infer_instance

/-- The form of the 2-morphism of a square, in an arbitrary bicategory. -/
private theorem squareCell_aux {a b c d : S} {e : a ⟶ b} {g : b ⟶ d} {x : a ⟶ c} {y : c ⟶ d}
    {l : b ⟶ c} {r : c ⟶ b} {v : a ⟶ d} (m₁ : e ⟶ x ≫ r) (m₂ : g ⟶ l ≫ y) (c : r ≫ l ⟶ 𝟙 c)
    (β : x ≫ y ⟶ v) :
    (m₁ ▷ g ≫ (x ≫ r) ◁ m₂ ≫ (α_ _ _ _).hom ≫ x ◁ (α_ _ _ _).inv) ≫ x ◁ c ▷ y ≫
      x ◁ (λ_ _).hom ≫ β =
    m₁ ▷ g ≫ (x ≫ r) ◁ m₂ ≫ (α_ _ _ _).hom ≫ x ◁ ((α_ _ _ _).inv ≫ c ▷ y ≫ (λ_ _).hom) ≫ β := by
  simp only [Category.assoc, whiskerLeft_comp]

/-- The 2-morphism of a square is made of the counit of its defect `δ`, between `Φ*(p)` and `Φ(q)`,
for the fibre product `X₀₀ ←p P →q X₁₁`. -/
theorem isCell_squareCell {X X₀₀ X₁₁ X₁₀ : C} {ε₀ : X ⟶ X₀₀} {γ₁ : X ⟶ X₁₁} {γ₀ : X₀₀ ⟶ X₁₀}
    {ε₁ : X₁₁ ⟶ X₁₀} {p : P ⟶ X₀₀} {q : P ⟶ X₁₁} (h : IsPullback p q γ₀ ε₁) (δ : X ⟶ P)
    (h₁ : δ ≫ p = ε₀) (h₂ : δ ≫ q = γ₁) (hδ : (T.adm ⊓ K.coAdm) δ) (hε₀ : K.coAdm ε₀)
    (hε₁ : K.coAdm ε₁) (hγ₀ : T.vert γ₀) (hγ₁ : T.vert γ₁) (hp : K.coAdm p) (hq : T.vert q) :
    IsCell Φ (adjunction E δ hδ).counit (Φ.map (horizSpan K p hp)) (Φ.map (vertSpan K q hq))
      (u := Φ.map (horizSpan K ε₀ hε₀) ≫ Φ.map (vertSpan K γ₁ hγ₁))
      (v := Φ.map (vertSpan K γ₀ hγ₀) ≫ Φ.map (horizSpan K ε₁ hε₁))
      (E.squareCell h δ h₁ h₂ hδ hε₀ hε₁ hγ₀ hγ₁) :=
  IsCell.mk' (i := (horizComp Φ h₁ hδ.2 hp hε₀).hom ▷ Φ.map (vertSpan K γ₁ hγ₁) ≫
      (Φ.map (horizSpan K p hp) ≫ Φ.map (horizSpan K δ hδ.2)) ◁
        (vertComp Φ h₂ (T.adm_le_vert _ hδ.1) hq hγ₁).hom ≫
      (α_ _ _ _).hom ≫ Φ.map (horizSpan K p hp) ◁ (α_ _ _ _).inv)
    (j := Φ.map (horizSpan K p hp) ◁ (λ_ _).hom ≫ baseChange Φ h hp hε₁ hγ₀ hq)
    (squareCell_aux _ _ _ _)

end ComplementaryLemmas.TriDiagram
