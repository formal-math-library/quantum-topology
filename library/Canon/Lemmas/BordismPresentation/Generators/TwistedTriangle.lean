/-
Twisted cells break the triangle law.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid
import Canon.Lemmas.Bicategory.UnitTriangle

/-!
# Twisted cells break the triangle law

For a 2-cell `θ` on the identity of `A` the cells `η ≫ twistAt θ g`, for `η : f ⟶ g` into `A`,
are `η` followed by `θ` at the target.  If the triangle law holds for an associator and for the
associator followed by `θ` at its target, then `θ` is the identity, because the unitors are
equivalences and the multiplication has a section up to isomorphism.

## Main results

* `BordismPresentation.GeneratorsWitnesses.eq_id_of_triangleLaw`: the statement above.
* `BordismPresentation.GeneratorsWitnesses.eq_id_of_triangleLaw_leftUnitor`,
  `eq_id_of_triangleLaw_rightUnitor`: the same for a unitor followed by `θ` at its target.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace BordismPresentation.GeneratorsWitnesses

variable {B : Type u} [Bicategory.{w, v} B]

/-- The cell `θ` put at the target of a 1-cell. -/
def twistAt {A : B} (θ : 𝟙 A ⟶ 𝟙 A) {X : B} (f : X ⟶ A) : f ⟶ f :=
  (ρ_ f).inv ≫ f ◁ θ ≫ (ρ_ f).hom

variable {A : B} {θ : 𝟙 A ⟶ 𝟙 A}

/-- A twist at the target of a composite is whiskered from the last factor. -/
theorem twistAt_comp {X Y : B} (h : X ⟶ Y) (f : Y ⟶ A) :
    twistAt θ (h ≫ f) = h ◁ twistAt θ f := by
  simp only [twistAt]
  bicategory

/-- The twist at the target commutes with all 2-cells. -/
theorem twistAt_naturality {X : B} {f g : X ⟶ A} (η : f ⟶ g) :
    η ≫ twistAt θ g = twistAt θ f ≫ η := by
  simp only [twistAt, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- A twist which is trivial at a 1-cell is trivial at an isomorphic one. -/
theorem twistAt_eq_id_of_iso {X : B} {f g : X ⟶ A} (e : f ≅ g) (h : twistAt θ f = 𝟙 f) :
    twistAt θ g = 𝟙 g := by
  have := twistAt_naturality (θ := θ) e.hom
  rw [h, Category.id_comp] at this
  exact (cancel_epi e.hom).1 (this.trans (Category.comp_id _).symm)

variable {S : TensorAssociator B} {U : TensorUnit S}

/-- The component of an equivalence of pseudofunctors has a section. -/
def sectionIso {C D : Type*} [Bicategory C] [Bicategory D] {F G : C ⥤ᵖ D}
    (e : Bicategory.Equivalence F G) (a : C) : e.inv.app a ≫ e.hom.app a ≅ 𝟙 (G.obj a) where
  hom := e.counit.hom.as.app a
  inv := e.counit.inv.as.app a
  hom_inv_id := congrArg (fun m => m.as.app a) e.counit.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app a) e.counit.inv_hom_id

/-- **Twisted cells break the triangle law.** -/
theorem eq_id_of_triangleLaw {ν : TwoUnitors U} {m : S.tensorObj A A ⟶ A} {u : U.unit ⟶ A}
    {α α' : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m}
    {l : S.tensorHom u (𝟙 A) ≫ m ≅ U.lApp A} {r : S.tensorHom (𝟙 A) u ≫ m ≅ U.rApp A}
    (hα' : α'.hom = α.hom ≫ twistAt θ (S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m))
    (h : Pseudomonoid.TriangleLaw ν m u α l r) (h' : Pseudomonoid.TriangleLaw ν m u α' l r) :
    θ = 𝟙 (𝟙 A) := by
  let p := S.tensorHom (S.tensorHom (𝟙 A) u) (𝟙 A)
  have h₁ : p ◁ twistAt θ (S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m) = 𝟙 _ := by
    have e := h'.trans h.symm
    rw [hα'] at e
    simp [bicategoricalComp, cancel_epi] at e
    exact (cancel_mono_id _).1 e
  rw [← twistAt_comp] at h₁
  have i : p ≫ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m ≅
      S.tensorHom (U.rApp A) (𝟙 A) ≫ m :=
    whiskerLeftIso p α.symm ≪≫ (α_ p (S.tensorHom m (𝟙 A)) m).symm ≪≫
      whiskerRightIso ((S.tensorCompRight _ m A).symm ≪≫ S.tensorHomIso r (Iso.refl (𝟙 A))) m
  have h₂ := twistAt_eq_id_of_iso i h₁
  rw [twistAt_comp] at h₂
  have j : S.tensorHom (U.rightUnitor.inv.app A) (𝟙 A) ≫ S.tensorHom (U.rApp A) (𝟙 A) ≅
      𝟙 (S.tensorObj A A) :=
    (S.tensorCompRight _ (U.rApp A) A).symm ≪≫
      S.tensorHomIso (sectionIso U.rightUnitor A) (Iso.refl (𝟙 A)) ≪≫ S.tensorIdIso A A
  have h₃ : twistAt θ m = 𝟙 m :=
    whiskerLeft_cancel_of_retract j (h₂.trans (whiskerLeft_id _ _).symm)
  have k : (U.leftUnitor.inv.app A ≫ S.tensorHom u (𝟙 A)) ≫ m ≅ 𝟙 A :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ l ≪≫ sectionIso U.leftUnitor A
  have h₄ : m ◁ θ = m ◁ 𝟙 (𝟙 A) := by
    have := h₃
    simp only [twistAt] at this
    simpa [Iso.inv_comp_eq, ← Iso.eq_comp_inv] using this
  exact whiskerLeft_cancel_of_retract k h₄

section Unitors

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- If a 2-cell of the image of `η` dies before `m`, so does that of `h ◁ η`. -/
theorem map₂_whiskerLeft_cancel (F : C ⥤ᵖ B) {a b c : C} {A : B} {m : F.obj c ⟶ A} (h : a ⟶ b)
    {f : b ⟶ c} {η : f ⟶ f} (e : F.map₂ η ▷ m = 𝟙 _) : F.map₂ (h ◁ η) ▷ m = 𝟙 _ := by
  rw [Pseudofunctor.map₂_whisker_left]
  simp [comp_whiskerRight, whisker_assoc, e]

/-- If `η ▷ h` is `k ◁ η'` up to an isomorphism and the image of `η'` dies before `m`, then
that of `η` dies before `F h ≫ m`. -/
theorem map₂_whiskerRight_cancel (F : C ⥤ᵖ B) {a b b' c : C} {A : B} {m : F.obj c ⟶ A}
    {f : a ⟶ b} {h : b ⟶ c} {k : a ⟶ b'} {f' : b' ⟶ c} {η : f ⟶ f} {η' : f' ⟶ f'}
    (i : f ≫ h ≅ k ≫ f') (hi : η ▷ h ≫ i.hom = i.hom ≫ k ◁ η')
    (e : F.map₂ η' ▷ m = 𝟙 _) : F.map₂ η ▷ (F.map h ≫ m) = 𝟙 _ := by
  have h₁ : F.map₂ (η ▷ h) ▷ m = 𝟙 _ := by
    rw [← cancel_mono ((F.map₂Iso i).hom ▷ m), ← comp_whiskerRight, F.map₂Iso_hom,
      ← F.map₂_comp, hi, F.map₂_comp, comp_whiskerRight, map₂_whiskerLeft_cancel F k e]
    simp
  rw [Pseudofunctor.map₂_whisker_right] at h₁
  rw [comp_whiskerRight, comp_whiskerRight] at h₁
  have h₂ : F.map₂ η ▷ F.map h ▷ m = 𝟙 _ := by
    rw [← cancel_epi ((F.mapComp f h).hom ▷ m), ← cancel_mono ((F.mapComp f h).inv ▷ m),
      Category.assoc, h₁]
    simp
  simp [h₂]

/-- The twist at an identity is the cell itself. -/
theorem twistAt_one : twistAt θ (𝟙 A) = θ := by
  simp only [twistAt]
  bicategory

/-- If the image of a twist at a 1-cell with a section dies before `m`, so does that of `θ`. -/
theorem map₂_cancel_of_section (F : B ⥤ᵖ C) {X : C} {m : F.obj A ⟶ X} {Y : B} {f : Y ⟶ A}
    {g : A ⟶ Y} (s : g ≫ f ≅ 𝟙 A) (e : F.map₂ (twistAt θ f) ▷ m = 𝟙 _) :
    F.map₂ θ ▷ m = 𝟙 _ := by
  have n := twistAt_naturality (θ := θ) s.hom
  rw [twistAt_one, twistAt_comp] at n
  rw [← cancel_epi (whiskerRightIso (F.map₂Iso s) m).hom, whiskerRightIso_hom,
    ← comp_whiskerRight, F.map₂Iso_hom, ← F.map₂_comp, n, F.map₂_comp, comp_whiskerRight,
    map₂_whiskerLeft_cancel F g e]
  simp

/-- A twist at the right unitor, tensored on the right and dying before `m`, is trivial. -/
theorem eq_id_of_twisted_rightUnitor {m : S.tensorObj A A ⟶ A} {u : U.unit ⟶ A}
    (r : S.tensorHom (𝟙 A) u ≫ m ≅ U.rApp A)
    (e : ((Bicategory.Prod.sectL B A).toPseudofunctor.comp S.tensor).map₂
      (twistAt θ (U.rApp A)) ▷ m = 𝟙 _) : θ = 𝟙 (𝟙 A) := by
  let F := (Bicategory.Prod.sectL B A).toPseudofunctor.comp S.tensor
  have e₂ : F.map₂ θ ▷ m = 𝟙 _ := map₂_cancel_of_section F (sectionIso U.rightUnitor A) e
  have e₃ : S.tensor.map₂ ((θ ×ₘ 𝟙 (𝟙 U.unit)) :
      (𝟙 A ×ₘ 𝟙 U.unit : (A, U.unit) ⟶ (A, U.unit)) ⟶ _)
      ▷ (S.tensorHom (𝟙 A) u ≫ m) = 𝟙 _ :=
    map₂_whiskerRight_cancel S.tensor (k := (𝟙 A ×ₘ u : (A, U.unit) ⟶ (A, A)))
      (η' := θ ×ₘ 𝟙 (𝟙 A))
      (Iso.prod (Iso.refl _) (λ_ u ≪≫ (ρ_ u).symm))
      (Prod.ext (by simp) (by simp)) e₂
  have e₄ : S.tensor.map₂ ((θ ×ₘ 𝟙 (𝟙 U.unit)) :
      (𝟙 A ×ₘ 𝟙 U.unit : (A, U.unit) ⟶ (A, U.unit)) ⟶ _) ▷ U.rApp A = 𝟙 _ := by
    have x := whisker_exchange (S.tensor.map₂ ((θ ×ₘ 𝟙 (𝟙 U.unit)) :
      (𝟙 A ×ₘ 𝟙 U.unit : (A, U.unit) ⟶ (A, U.unit)) ⟶ _)) r.hom
    rw [e₃, Category.id_comp] at x
    exact (cancel_epi (whiskerLeftIso _ r).hom).1
      (x.trans (Category.comp_id _).symm)
  have n := U.rightUnitor.hom.naturality_naturality θ
  erw [e₄] at n
  exact whiskerLeft_cancel_of_retract (sectionIso U.rightUnitor A)
    (((cancel_epi (U.rightUnitor.hom.naturality (𝟙 A)).hom).1
      ((n.symm.trans (Category.id_comp _)).trans (Category.comp_id _).symm)).trans
      (whiskerLeft_id _ _).symm)

/-- A twist at the left unitor, tensored on the left and dying before `m`, is trivial. -/
theorem eq_id_of_twisted_leftUnitor {m : S.tensorObj A A ⟶ A} {u : U.unit ⟶ A}
    (l : S.tensorHom u (𝟙 A) ≫ m ≅ U.lApp A)
    (e : ((Bicategory.Prod.sectR A B).toPseudofunctor.comp S.tensor).map₂
      (twistAt θ (U.lApp A)) ▷ m = 𝟙 _) : θ = 𝟙 (𝟙 A) := by
  let F := (Bicategory.Prod.sectR A B).toPseudofunctor.comp S.tensor
  have e₂ : F.map₂ θ ▷ m = 𝟙 _ := map₂_cancel_of_section F (sectionIso U.leftUnitor A) e
  have e₃ : S.tensor.map₂ ((𝟙 (𝟙 U.unit) ×ₘ θ) :
      (𝟙 U.unit ×ₘ 𝟙 A : (U.unit, A) ⟶ (U.unit, A)) ⟶ _)
      ▷ (S.tensorHom u (𝟙 A) ≫ m) = 𝟙 _ :=
    map₂_whiskerRight_cancel S.tensor (k := (u ×ₘ 𝟙 A : (U.unit, A) ⟶ (A, A)))
      (η' := 𝟙 (𝟙 A) ×ₘ θ)
      (Iso.prod (λ_ u ≪≫ (ρ_ u).symm) (Iso.refl _))
      (Prod.ext (by simp) (by simp)) e₂
  have e₄ : S.tensor.map₂ ((𝟙 (𝟙 U.unit) ×ₘ θ) :
      (𝟙 U.unit ×ₘ 𝟙 A : (U.unit, A) ⟶ (U.unit, A)) ⟶ _) ▷ U.lApp A = 𝟙 _ := by
    have x := whisker_exchange (S.tensor.map₂ ((𝟙 (𝟙 U.unit) ×ₘ θ) :
      (𝟙 U.unit ×ₘ 𝟙 A : (U.unit, A) ⟶ (U.unit, A)) ⟶ _)) l.hom
    rw [e₃, Category.id_comp] at x
    exact (cancel_epi (whiskerLeftIso _ l).hom).1 (x.trans (Category.comp_id _).symm)
  have n := U.leftUnitor.hom.naturality_naturality θ
  erw [e₄] at n
  exact whiskerLeft_cancel_of_retract (sectionIso U.leftUnitor A)
    (((cancel_epi (U.leftUnitor.hom.naturality (𝟙 A)).hom).1
      ((n.symm.trans (Category.id_comp _)).trans (Category.comp_id _).symm)).trans
      (whiskerLeft_id _ _).symm)

/-- The triangle law determines a twist of the right unitor. -/
theorem eq_id_of_triangleLaw_rightUnitor {ν : TwoUnitors U} {m : S.tensorObj A A ⟶ A}
    {u : U.unit ⟶ A}
    {α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m}
    {l : S.tensorHom u (𝟙 A) ≫ m ≅ U.lApp A} {r r' : S.tensorHom (𝟙 A) u ≫ m ≅ U.rApp A}
    (hr' : r'.hom = r.hom ≫ twistAt θ (U.rApp A))
    (h : Pseudomonoid.TriangleLaw ν m u α l r) (h' : Pseudomonoid.TriangleLaw ν m u α l r') :
    θ = 𝟙 (𝟙 A) := by
  refine eq_id_of_twisted_rightUnitor r ?_
  have e := h'.symm.trans h
  obtain ⟨T, hT⟩ : ∃ T : S.tensorHom (U.rApp A) (𝟙 A) ⟶ S.tensorHom (U.rApp A) (𝟙 A), T =
      ((Bicategory.Prod.sectL B A).toPseudofunctor.comp S.tensor).map₂
        (twistAt θ (U.rApp A)) := ⟨_, rfl⟩
  have hc : (S.tensorHomIso r' (Iso.refl (𝟙 A))).hom = (S.tensorHomIso r (Iso.refl (𝟙 A))).hom ≫
      T := by
    subst hT
    refine Eq.trans ?_ (S.tensor.map₂_comp _ _)
    exact congrArg S.tensor.map₂ (Prod.ext hr' (Category.comp_id _).symm)
  simp only [Iso.trans_hom, comp_whiskerRight] at e
  rw [hc, comp_whiskerRight] at e
  simp [bicategoricalComp, cancel_epi] at e
  have e' : T ▷ m = 𝟙 _ := (cancel_epi (whiskerRightIso (S.tensorHomIso r _) m).hom).1
    (e.trans (Category.comp_id _).symm)
  subst hT
  exact e'

/-- The triangle law determines a twist of the left unitor. -/
theorem eq_id_of_triangleLaw_leftUnitor {ν : TwoUnitors U} {m : S.tensorObj A A ⟶ A}
    {u : U.unit ⟶ A}
    {α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m}
    {l l' : S.tensorHom u (𝟙 A) ≫ m ≅ U.lApp A} {r : S.tensorHom (𝟙 A) u ≫ m ≅ U.rApp A}
    (hl' : l'.hom = l.hom ≫ twistAt θ (U.lApp A))
    (h : Pseudomonoid.TriangleLaw ν m u α l r) (h' : Pseudomonoid.TriangleLaw ν m u α l' r) :
    θ = 𝟙 (𝟙 A) := by
  refine eq_id_of_twisted_leftUnitor l
    (whiskerLeft_cancel_of_retract (S.assocCounitIso A U.unit A) ?_)
  have e := h'.trans h.symm
  obtain ⟨T, hT⟩ : ∃ T : S.tensorHom (𝟙 A) (U.lApp A) ⟶ S.tensorHom (𝟙 A) (U.lApp A), T =
      ((Bicategory.Prod.sectR A B).toPseudofunctor.comp S.tensor).map₂
        (twistAt θ (U.lApp A)) := ⟨_, rfl⟩
  have hc : (S.tensorHomIso (Iso.refl (𝟙 A)) l').hom = (S.tensorHomIso (Iso.refl (𝟙 A)) l).hom ≫
      T := by
    subst hT
    refine Eq.trans ?_ (S.tensor.map₂_comp _ _)
    exact congrArg S.tensor.map₂ (Prod.ext (Category.comp_id _).symm hl')
  simp only [Iso.trans_hom, comp_whiskerRight, whiskerLeft_comp] at e
  rw [hc, comp_whiskerRight, whiskerLeft_comp] at e
  simp [bicategoricalComp, cancel_epi] at e
  rw [← Category.assoc] at e
  have e' : S.assocApp A U.unit A ◁ T ▷ m = 𝟙 _ := by
    rw [← cancel_mono (α_ _ _ m).inv, ← cancel_mono (whiskerRightIso (ν.middleApp A A) m).hom]
    simpa using e
  subst hT
  exact e'.trans (whiskerLeft_id _ _).symm

end Unitors

end BordismPresentation.GeneratorsWitnesses
