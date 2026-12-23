/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.SheetFaces

/-!
# The value of a state on a planar surface

A state on a planar surface has a value in every sheet with this surface in its wells. These values
do not depend on the sheet, and they do not change if a lower part of the surface is counted with
the state.

## Main definitions and results

* `AdditionalLemmas.CircleCore.SheetOver.value`: the values of states in a sheet.
* `AdditionalLemmas.CircleCore.SheetOver.change`: they do not depend on the sheet.
* `AdditionalLemmas.CircleCore.SheetOver.faceAt`: they do not change if a level is forgotten.
* `AdditionalLemmas.CircleCore.SheetOver.levelAt`, `AdditionalLemmas.CircleCore.SheetOver.levelValue`: they do
  not change along a surface.
* `AdditionalLemmas.CircleCore.SheetOver.levelAt_of_map`: the surface may move.
* `AdditionalLemmas.CircleCore.SheetOver.levelAt_comp`: the surface may be cut in two.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {b : ℕ}

/-- Strict field theories that are constant on plain sheets and on clusters. -/
structure IsAdapted (f : PBordFrGamma 3 3 ⟶ R) (x : (R.obj (1 : ℕ)).Obj) : Prop where
  target : IsStrictTarget R
  sheets : IsConstantOnSheets f x
  clusters : IsConstantOnClusters f 3

variable (h : IsAdapted f x)

/-- The labels of all sheets over a surface. -/
abbrev IsAdapted.cover (s : (Discs.Bord 1 b).Obj) :=
  sheetCover h.target.point h.sheets h.clusters (by norm_num) s

/-- There are sheets over every surface. -/
theorem Chart.nonempty_sheets {s : (Discs.Bord 1 b).Obj} (c : Chart s) : Nonempty c.Sheets := by
  have h := c.colouring.isBetween_site c.ground
  obtain ⟨u, hu, -⟩ := Colouring.exists_isSurface (Y₁ := c.colouring) rfl rfl h h h
  exact ⟨⟨u, hu⟩⟩

/-- **A sheet over the surface `s`**, with any pits. -/
abbrev SheetOver (s : (Discs.Bord 1 b).Obj) : Type := Σ c : Chart s, c.Sheets

variable {B : Type*} [Category* B] (F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B)

/-- Naturality at objects with equal images. -/
theorem map_comp_app {C C' : Type*} [Category* C] [Category* C'] {G : C ⥤ C'} {V' : C' ⥤ B}
    {V : C ⥤ B} (η : G ⋙ V' ≅ V) {X X' : C} {Y Y' : C'} (k : G.obj X = Y) (k' : G.obj X' = Y')
    {φ : X ⟶ X'} {ψ : Y ⟶ Y'} (hφ : HEq (G.map φ) ψ) :
    V'.map ψ ≫ (eqToIso (congrArg V'.obj k'.symm) ≪≫ η.app X').hom =
      (eqToIso (congrArg V'.obj k.symm) ≪≫ η.app X).hom ≫ V.map φ := by
  subst k k'
  obtain rfl := eq_of_heq hφ
  simpa using η.hom.naturality φ

/-- The values of isomorphic labels without a level. -/
theorem map_comp_faceIso {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hR : IsStrictTarget R)
    {x : (R.obj (1 : ℕ)).Obj} (F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B) {i : Fin (b + 2)}
    {M M' : ((labelledWells (b + 1)).space x ⦋1⦌).Obj} {l l' : ((labelledWells b).space x ⦋1⦌).Obj}
    (k : objMap (labelledWells.face i) M = l) (k' : objMap (labelledWells.face i) M' = l')
    {φ : hoCat.mk M ⟶ hoCat.mk M'} {ψ : hoCat.mk l ⟶ hoCat.mk l'}
    (hφ : HEq ((hoCat.map (labelledWells.face i)).map φ) ψ) :
    (sheetValue hR F b).map ψ ≫ (faceIso hR F i M' k').hom =
      (faceIso hR F i M k).hom ≫ (sheetValue hR F (b + 1)).map φ :=
  map_comp_app (sheetValueFace hR F i) (congrArg hoCat.mk k) (congrArg hoCat.mk k') hφ

theorem trans_trans_symm {C : Type*} [Category* C] {X Y Z W : C} (i : X ≅ Z) (j : Y ≅ Z)
    (k : Z ≅ W) : (i ≪≫ k) ≪≫ (j ≪≫ k).symm = i ≪≫ j.symm := by
  ext
  simp

/-- The edges of a triangle with vertices `X₀`, `X₁` and `X₂`. -/
theorem triangle_trans {C : Type*} [Category* C] {X₀ X₁ X₂ Y₀ Y₁ Y₂ Z : C} {i₀ : Y₀ ≅ Z}
    {i₁ : Y₁ ≅ Z} {i₂ : Y₂ ≅ Z} {j₀ : X₀ ≅ Y₁} {j₀' : X₀ ≅ Y₂} {j₁ : X₁ ≅ Y₀} {j₁' : X₁ ≅ Y₂}
    {j₂ : X₂ ≅ Y₀} {j₂' : X₂ ≅ Y₁} (h₀ : j₀' ≪≫ i₂ = j₀ ≪≫ i₁) (h₁ : j₁' ≪≫ i₂ = j₁ ≪≫ i₀)
    (h₂ : j₂' ≪≫ i₁ = j₂ ≪≫ i₀) :
    (j₂ ≪≫ j₁.symm) ≪≫ j₁' ≪≫ j₀'.symm = j₂' ≪≫ j₀.symm := by
  have h₀' := (trans_trans_symm j₂' j₀ i₁).symm
  have h₁' := trans_trans_symm j₁' j₀' i₂
  rw [h₀', ← h₁', h₀, h₁, h₂]
  ext
  simp

namespace SheetOver

section Change

variable {s : (Discs.Bord 1 b).Obj} (e e' e'' : SheetOver s)

/-- The label of a sheet over a surface with a state. -/
def label : Fill f s ⟶ (labelledWells b).space x ⦋1⦌ :=
  ((h.cover s).family e.1).obj e.2

/-- **The value of states in a sheet.** -/
def value : hoCat (Fill f s) ⥤ B :=
  hoCat.map (e.label h) ⋙ sheetValue h.target F b

/-- The labels of two sheets are isomorphic. -/
def changeAt (T : (Fill f s).Obj) :
    hoCat.mk (objMap (e.label h) T) ≅ hoCat.mk (objMap (e'.label h) T) :=
  SimplexCover.iso (S := h.cover s) rfl rfl

theorem changeAt_trans (T : (Fill f s).Obj) :
    e.changeAt h e' T ≪≫ e'.changeAt h e'' T = e.changeAt h e'' T :=
  SimplexCover.iso_trans _ _ _

theorem changeAt_natural {T T' : (Fill f s).Obj} (φ : hoCat.mk T ⟶ hoCat.mk T') :
    (hoCat.map (e.label h)).map φ ≫ (e.changeAt h e' T').hom =
      (e.changeAt h e' T).hom ≫ (hoCat.map (e'.label h)).map φ :=
  SimplexCover.iso_natural rfl rfl φ

/-- The labels of two sheets are isomorphic as functors. -/
def changeLabel : hoCat.map (e.label h) ≅ hoCat.map (e'.label h) :=
  NatIso.ofComponents (fun T => e.changeAt h e' T.as) fun φ => e.changeAt_natural h e' φ

theorem changeLabel_trans :
    e.changeLabel h e' ≪≫ e'.changeLabel h e'' = e.changeLabel h e'' :=
  Iso.ext (NatTrans.ext (funext fun T => congrArg Iso.hom (e.changeAt_trans h e' e'' T.as)))

/-- **The value does not depend on the sheet.** -/
def change : e.value h F ≅ e'.value h F :=
  Functor.isoWhiskerRight (e.changeLabel h e') (sheetValue h.target F b)

theorem change_trans : e.change h F e' ≪≫ e'.change h F e'' = e.change h F e'' :=
  (Functor.isoWhiskerRight_trans _ _ _).symm.trans
    (congrArg (Functor.isoWhiskerRight · _) (e.changeLabel_trans h e' e''))

end Change

section Face

variable {s : (Discs.Bord 1 (b + 1)).Obj} {s' : (Discs.Bord 1 b).Obj} {i : Fin (b + 2)}
  (hs : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s = s') (e e₁ : SheetOver s)
  (e' e₁' : SheetOver s')

/-- The sheet without the level `i`. -/
def face : SheetOver s' :=
  ⟨e.1.face i hs, e.1.faceSheet i hs e.2⟩

theorem label_comp_face :
    e.label h ≫ labelledWells.face i = Fill.face f i hs ≫ (e.face hs).label h :=
  (isMap_face i hs h.target.point h.sheets h.clusters (by norm_num) e.1).obj e.2

/-- The isomorphisms between sheets are compatible with forgetting a level. -/
theorem map_changeAt (T : (Fill f s).Obj) :
    HEq ((hoCat.map (labelledWells.face i)).map (e.changeAt h e₁ T).hom)
      ((e.face hs).changeAt h (e₁.face hs) (objMap (Fill.face f i hs) T)).hom := by
  have key {l l' : ((labelledWells b).space x ⦋1⦌).Obj}
      (g : objMap ((e.face hs).label h) (objMap (Fill.face f i hs) T) = l)
      (g' : objMap ((e₁.face hs).label h) (objMap (Fill.face f i hs) T) = l')
      (k : objMap (labelledWells.face i) (objMap (e.label h) T) = l)
      (k' : objMap (labelledWells.face i) (objMap (e₁.label h) T) = l') :
      HEq ((hoCat.map (labelledWells.face i)).map (e.changeAt h e₁ T).hom)
        (SimplexCover.iso (S := h.cover s') g g').hom := by
    subst k k'
    exact heq_of_eq (congrArg Iso.hom (map_face_iso i hs _ _))
  exact key rfl rfl (congrArg (fun t => objMap t T) (e.label_comp_face h hs))
    (congrArg (fun t => objMap t T) (e₁.label_comp_face h hs))

theorem objMap_label {T : (Fill f s).Obj} {t : (Fill f s').Obj}
    (ht : objMap (Fill.face f i hs) T = t) :
    objMap (labelledWells.face i) (objMap (e.label h) T) = objMap ((e.face hs).label h) t :=
  (congrArg (fun g => objMap g T) (e.label_comp_face h hs)).trans
    (congrArg (objMap ((e.face hs).label h)) ht)

/-- **The value of a state does not change if a level is forgotten.** -/
def faceAt (T : (Fill f s).Obj) {t : (Fill f s').Obj} (ht : objMap (Fill.face f i hs) T = t) :
    (e'.value h F).obj (hoCat.mk t) ≅ (e.value h F).obj (hoCat.mk T) :=
  (sheetValue h.target F b).mapIso (e'.changeAt h (e.face hs) t) ≪≫
    faceIso h.target F i (objMap (e.label h) T) (e.objMap_label h hs ht)

variable {T T' : (Fill f s).Obj} {t : (Fill f s').Obj} (ht : objMap (Fill.face f i hs) T = t)

theorem change_comp_faceAt :
    (e₁'.change h F e').app (hoCat.mk t) ≪≫ e.faceAt h F hs e' T ht = e.faceAt h F hs e₁' T ht := by
  refine (Iso.trans_assoc _ _ _).symm.trans (congrArg (· ≪≫ _) ?_)
  exact ((sheetValue h.target F b).mapIso_trans _ _).symm.trans
    (congrArg (sheetValue h.target F b).mapIso (e₁'.changeAt_trans h e' (e.face hs) t))

/-- Isomorphisms of labels that are trivial without the level `i`. -/
theorem faceAt_comp_map {s₁ : (Discs.Bord 1 (b + 1)).Obj}
    (hs₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s₁ = s') (e₁ : SheetOver s₁)
    {T₁ : (Fill f s₁).Obj} (ht₁ : objMap (Fill.face f i hs₁) T₁ = t)
    (φ : hoCat.mk (objMap (e.label h) T) ≅ hoCat.mk (objMap (e₁.label h) T₁))
    (hφ : HEq ((hoCat.map (labelledWells.face i)).map φ.hom)
      ((e.face hs).changeAt h (e₁.face hs₁) t).hom) :
    e.faceAt h F hs e' T ht ≪≫ (sheetValue h.target F (b + 1)).mapIso φ =
      e₁.faceAt h F hs₁ e' T₁ ht₁ := by
  have h₁ : (sheetValue h.target F b).mapIso ((e.face hs).changeAt h (e₁.face hs₁) t) ≪≫
      faceIso h.target F i _ (e₁.objMap_label h hs₁ ht₁) =
        faceIso h.target F i _ (e.objMap_label h hs ht) ≪≫
          (sheetValue h.target F (b + 1)).mapIso φ :=
    Iso.ext (map_comp_faceIso h.target F _ _ hφ)
  refine (Iso.trans_assoc _ _ _).trans ((congrArg (_ ≪≫ ·) h₁.symm).trans ?_)
  refine (Iso.trans_assoc _ _ _).symm.trans (congrArg (· ≪≫ _) ?_)
  exact ((sheetValue h.target F b).mapIso_trans _ _).symm.trans
    (congrArg (sheetValue h.target F b).mapIso (e'.changeAt_trans h (e.face hs) (e₁.face hs₁) _))

theorem faceAt_comp_change :
    e.faceAt h F hs e' T ht ≪≫ (e.change h F e₁).app (hoCat.mk T) = e₁.faceAt h F hs e' T ht := by
  subst ht
  exact e.faceAt_comp_map h F hs e' rfl hs e₁ rfl _ (e.map_changeAt h hs e₁ T)

theorem faceAt_natural (φ : hoCat.mk T ⟶ hoCat.mk T') :
    (e'.value h F).map ((hoCat.map (Fill.face f i hs)).map φ) ≫ (e.faceAt h F hs e' T' rfl).hom =
      (e.faceAt h F hs e' T rfl).hom ≫ (e.value h F).map φ := by
  have h₁ := faceIso_natural h.target F (e.label_comp_face h hs) φ
  have h₂ := (e'.change h F (e.face hs)).hom.naturality ((hoCat.map (Fill.face f i hs)).map φ)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine Eq.trans (congrArg (· ≫ _) (congrArg (sheetValue h.target F b).map ?_)) h₁
  exact map_comp_map_hom (Fill.face f i hs) ((e.face hs).label h) φ

theorem faceAt_self :
    e.faceAt h F hs (e.face hs) T ht = faceIso h.target F i _ (e.objMap_label h hs ht) := by
  refine (congrArg (· ≪≫ _) (congrArg (sheetValue h.target F b).mapIso
    (SimplexCover.iso_of_eq (S := h.cover s') rfl rfl rfl))).trans ?_
  exact (congrArg (· ≪≫ _) ((sheetValue h.target F b).mapIso_refl _)).trans (Iso.refl_trans _)

theorem faceAt_eq {l : ((labelledWells b).space x ⦋1⦌).Obj}
    (hl : objMap ((e.face hs).label h) t = l) : e.faceAt h F hs e' T ht =
      (sheetValue h.target F b).mapIso (SimplexCover.iso (S := h.cover s') (i := e'.1) (c := e'.2)
        (d := (e.face hs).2) rfl hl) ≪≫
          faceIso h.target F i _ ((e.objMap_label h hs ht).trans hl) := by
  subst hl
  rfl

end Face

section Faces

variable {s : (Discs.Bord 1 (b + 2)).Obj} {s₁ s₂ : (Discs.Bord 1 (b + 1)).Obj}
  {s' : (Discs.Bord 1 b).Obj} {i j : Fin (b + 2)} (hij : i ≤ j)
  (h₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ j.succ)) s = s₁)
  (h₁' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s₁ = s')
  (h₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i.castSucc)) s = s₂)
  (h₂' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ j)) s₂ = s')
  (e : SheetOver s) (e₁ : SheetOver s₁) (e₂ : SheetOver s₂) (e' : SheetOver s')

include hij in
/-- A sheet without two levels. -/
theorem face_face : ((e.face h₁).face h₁').2.1 = ((e.face h₂).face h₂').2.1 := by
  refine ((e.1.face _ h₁).faceSheet_val i h₁' _).trans
    (Eq.trans ?_ ((e.1.face _ h₂).faceSheet_val j h₂' _).symm)
  have h₃ := e.1.faceSheet_val _ h₁ e.2
  have h₄ := e.1.faceSheet_val _ h₂ e.2
  refine Prod.ext (funext fun a => funext fun k => ?_)
    ((congrArg Prod.snd h₃).trans (congrArg Prod.snd h₄).symm)
  refine (congrFun (congrFun (congrArg Prod.fst h₃) a) _).trans
    (Eq.trans (congrArg (e.2.1.1 a) ?_) (congrFun (congrFun (congrArg Prod.fst h₄) a) _).symm)
  match a with
  | 0 => rfl
  | 1 => exact DFunLike.congr_fun (congrArg (·.toOrderHom)
      (SimplexCategory.δ_comp_δ (Fin.castSucc_le_castSucc_iff.2 hij))) k
  | 2 => rfl

include hij in
/-- **Two levels may be forgotten in any order.** -/
theorem faceAt_comp {T : (Fill f s).Obj} {t₁ : (Fill f s₁).Obj} {t₂ : (Fill f s₂).Obj}
    {t : (Fill f s').Obj} (ht₁ : objMap (Fill.face f _ h₁) T = t₁)
    (ht₁' : objMap (Fill.face f _ h₁') t₁ = t) (ht₂ : objMap (Fill.face f _ h₂) T = t₂)
    (ht₂' : objMap (Fill.face f _ h₂') t₂ = t) :
    e₁.faceAt h F h₁' e' t₁ ht₁' ≪≫ e.faceAt h F h₁ e₁ T ht₁ =
      e₂.faceAt h F h₂' e' t₂ ht₂' ≪≫ e.faceAt h F h₂ e₂ T ht₂ := by
  have hl := SimplexCover.objMap_eq (S := h.cover s') (w := t)
    (face_face hij h₁ h₁' h₂ h₂' e) rfl
  have key : SimplexCover.iso (S := h.cover s') (i := e'.1) (c := e'.2)
      (d := ((e.face h₁).face h₁').2) (w := t) rfl rfl =
        SimplexCover.iso (S := h.cover s') (d := ((e.face h₂).face h₂').2) rfl hl :=
    (Iso.trans_refl _).symm.trans ((congrArg (_ ≪≫ ·) (SimplexCover.iso_of_eq
      (face_face hij h₁ h₁' h₂ h₂' e) rfl hl).symm).trans (SimplexCover.iso_trans rfl rfl hl))
  have h₃ := faceIso_comp h.target F hij (objMap (e.label h) T)
    ((e.face h₁).objMap_label h h₁' ht₁') (((e.face h₂).objMap_label h h₂' ht₂').trans hl)
    (e.objMap_label h h₁ ht₁) (e.objMap_label h h₂ ht₂)
  rw [← e.change_comp_faceAt h F h₁ (e.face h₁) e₁, ← Iso.trans_assoc,
    e₁.faceAt_comp_change, ← e.change_comp_faceAt h F h₂ (e.face h₂) e₂, ← Iso.trans_assoc,
    e₂.faceAt_comp_change, faceAt_self, faceAt_self,
    (e.face h₁).faceAt_eq h F h₁' e' ht₁' rfl, (e.face h₂).faceAt_eq h F h₂' e' ht₂' hl]
  exact (Iso.trans_assoc _ _ _).trans ((congrArg₂ (· ≪≫ ·)
    (congrArg (sheetValue h.target F b).mapIso key) h₃).trans (Iso.trans_assoc _ _ _).symm)

end Faces

section Level

variable {s : (Discs.Bord 1 1).Obj} {s₀ s₁ : (Discs.Bord 1 0).Obj}
  (h₀ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s = s₀)
  (h₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s = s₁)
  (e e' : SheetOver s) (e₀ e₀' : SheetOver s₀) (e₁ e₁' : SheetOver s₁)

/-- **The value of a state does not change along a surface**: the state that the surface with a
state below it gives has the value of the state below it. -/
def levelAt (T : (Fill f s).Obj) {t₀ : (Fill f s₀).Obj} {t₁ : (Fill f s₁).Obj}
    (ht₀ : objMap (Fill.face f 0 h₀) T = t₀) (ht₁ : objMap (Fill.face f 1 h₁) T = t₁) :
    (e₀.value h F).obj (hoCat.mk t₀) ≅ (e₁.value h F).obj (hoCat.mk t₁) :=
  e.faceAt h F h₀ e₀ T ht₀ ≪≫ (e.faceAt h F h₁ e₁ T ht₁).symm

variable {T T' : (Fill f s).Obj} {t₀ : (Fill f s₀).Obj} {t₁ : (Fill f s₁).Obj}
  (ht₀ : objMap (Fill.face f 0 h₀) T = t₀) (ht₁ : objMap (Fill.face f 1 h₁) T = t₁)

theorem levelAt_comp_change : e.levelAt h F h₀ h₁ e₀ e₁ T ht₀ ht₁ ≪≫
    (e₁.change h F e₁').app (hoCat.mk t₁) = e.levelAt h F h₀ h₁ e₀ e₁' T ht₀ ht₁ := by
  have h₂ := e.change_comp_faceAt h F h₁ e₁' e₁ ht₁
  unfold levelAt
  rw [← h₂]
  simp

/-- Surfaces with states below them whose labels are joined by a path that is trivial at both ends.
-/
theorem levelAt_of_map {s' : (Discs.Bord 1 1).Obj}
    (h₀' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s' = s₀)
    (h₁' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s' = s₁) (e' : SheetOver s')
    {T' : (Fill f s').Obj} (ht₀' : objMap (Fill.face f 0 h₀') T' = t₀)
    (ht₁' : objMap (Fill.face f 1 h₁') T' = t₁)
    (φ : hoCat.mk (objMap (e.label h) T) ≅ hoCat.mk (objMap (e'.label h) T'))
    (hφ₀ : HEq ((hoCat.map (labelledWells.face 0)).map φ.hom)
      ((e.face h₀).changeAt h (e'.face h₀') t₀).hom)
    (hφ₁ : HEq ((hoCat.map (labelledWells.face 1)).map φ.hom)
      ((e.face h₁).changeAt h (e'.face h₁') t₁).hom) :
    e.levelAt h F h₀ h₁ e₀ e₁ T ht₀ ht₁ = e'.levelAt h F h₀' h₁' e₀ e₁ T' ht₀' ht₁' := by
  have h₂ := e.faceAt_comp_map h F h₀ e₀ ht₀ h₀' e' ht₀' φ hφ₀
  have h₃ := e.faceAt_comp_map h F h₁ e₁ ht₁ h₁' e' ht₁' φ hφ₁
  exact (trans_trans_symm _ _ _).symm.trans (congrArg₂ (fun t t' => t ≪≫ t'.symm) h₂ h₃)

/-- It does not depend on the sheet over the surface. -/
theorem levelAt_eq :
    e.levelAt h F h₀ h₁ e₀ e₁ T ht₀ ht₁ = e'.levelAt h F h₀ h₁ e₀ e₁ T ht₀ ht₁ := by
  subst ht₀ ht₁
  exact e.levelAt_of_map h F h₀ h₁ e₀ e₁ rfl rfl h₀ h₁ e' rfl rfl _ (e.map_changeAt h h₀ e' T)
    (e.map_changeAt h h₁ e' T)

theorem levelAt_natural (φ : hoCat.mk T ⟶ hoCat.mk T') :
    (e₀.value h F).map ((hoCat.map (Fill.face f 0 h₀)).map φ) ≫
        (e.levelAt h F h₀ h₁ e₀ e₁ T' rfl rfl).hom =
      (e.levelAt h F h₀ h₁ e₀ e₁ T rfl rfl).hom ≫
        (e₁.value h F).map ((hoCat.map (Fill.face f 1 h₁)).map φ) := by
  have h₂ := e.faceAt_natural h F h₀ e₀ φ
  have h₃ := e.faceAt_natural h F h₁ e₁ φ
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  exact (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 h₃)).symm

/-- The same for faces with given names. -/
theorem levelAt_natural_of_eq {t₀' : (Fill f s₀).Obj} {t₁' : (Fill f s₁).Obj}
    (ht₀' : objMap (Fill.face f 0 h₀) T' = t₀') (ht₁' : objMap (Fill.face f 1 h₁) T' = t₁')
    (φ : hoCat.mk T ⟶ hoCat.mk T') :
    (e₀.value h F).map (eqToHom (congrArg hoCat.mk ht₀.symm) ≫
        (hoCat.map (Fill.face f 0 h₀)).map φ ≫ eqToHom (congrArg hoCat.mk ht₀')) ≫
          (e.levelAt h F h₀ h₁ e₀ e₁ T' ht₀' ht₁').hom =
      (e.levelAt h F h₀ h₁ e₀ e₁ T ht₀ ht₁).hom ≫
        (e₁.value h F).map (eqToHom (congrArg hoCat.mk ht₁.symm) ≫
          (hoCat.map (Fill.face f 1 h₁)).map φ ≫ eqToHom (congrArg hoCat.mk ht₁')) := by
  subst ht₀ ht₁ ht₀' ht₁'
  exact (congrArg (fun t => (e₀.value h F).map t ≫ _)
    ((Category.id_comp _).trans (Category.comp_id _))).trans
      ((e.levelAt_natural h F h₀ h₁ e₀ e₁ φ).trans (congrArg (fun t => _ ≫ (e₁.value h F).map t)
        ((Category.id_comp _).trans (Category.comp_id _))).symm)

/-- The values of states along a surface, as an isomorphism of functors. -/
def levelValue : hoCat.map (Fill.face f 0 h₀) ⋙ e₀.value h F ≅
    hoCat.map (Fill.face f 1 h₁) ⋙ e₁.value h F :=
  NatIso.ofComponents (fun T => e.levelAt h F h₀ h₁ e₀ e₁ T.as rfl rfl)
    fun φ => e.levelAt_natural h F h₀ h₁ e₀ e₁ φ

end Level

section Levels

variable {s : (Discs.Bord 1 2).Obj} {s₀ s₁ s₂ : (Discs.Bord 1 1).Obj}
  {v₀ v₁ v₂ : (Discs.Bord 1 0).Obj}
  (h₀ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s = s₀)
  (h₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s = s₁)
  (h₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 2)) s = s₂)
  (h₀₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s₀ = v₁)
  (h₀₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s₀ = v₂)
  (h₁₀ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s₁ = v₀)
  (h₁₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s₁ = v₂)
  (h₂₀ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s₂ = v₀)
  (h₂₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s₂ = v₁)
  (e : SheetOver s) (e₀ : SheetOver s₀) (e₁ : SheetOver s₁) (e₂ : SheetOver s₂) (c₀ : SheetOver v₀)
  (c₁ : SheetOver v₁) (c₂ : SheetOver v₂)

include e in
/-- **The value along two surfaces, one on top of the other**, is that along each of them. -/
theorem levelAt_comp {T : (Fill f s).Obj} {t₀ : (Fill f s₀).Obj} {t₁ : (Fill f s₁).Obj}
    {t₂ : (Fill f s₂).Obj} {r₀ : (Fill f v₀).Obj} {r₁ : (Fill f v₁).Obj} {r₂ : (Fill f v₂).Obj}
    (ht₀ : objMap (Fill.face f 0 h₀) T = t₀) (ht₁ : objMap (Fill.face f 1 h₁) T = t₁)
    (ht₂ : objMap (Fill.face f 2 h₂) T = t₂) (g₀₁ : objMap (Fill.face f 1 h₀₁) t₀ = r₁)
    (g₀₂ : objMap (Fill.face f 0 h₀₂) t₀ = r₂) (g₁₀ : objMap (Fill.face f 1 h₁₀) t₁ = r₀)
    (g₁₂ : objMap (Fill.face f 0 h₁₂) t₁ = r₂) (g₂₀ : objMap (Fill.face f 1 h₂₀) t₂ = r₀)
    (g₂₁ : objMap (Fill.face f 0 h₂₁) t₂ = r₁) :
    e₀.levelAt h F h₀₂ h₀₁ c₂ c₁ t₀ g₀₂ g₀₁ ≪≫ e₂.levelAt h F h₂₁ h₂₀ c₁ c₀ t₂ g₂₁ g₂₀ =
      e₁.levelAt h F h₁₂ h₁₀ c₂ c₀ t₁ g₁₂ g₁₀ :=
  triangle_trans
    (faceAt_comp h F (le_refl (1 : Fin 2)) h₂ h₂₀ h₁ h₁₀ e e₂ e₁ c₀ ht₂ g₂₀ ht₁ g₁₀)
    (faceAt_comp h F (Fin.zero_le (1 : Fin 2)) h₂ h₂₁ h₀ h₀₁ e e₂ e₀ c₁ ht₂ g₂₁ ht₀ g₀₁)
    (faceAt_comp h F (le_refl (0 : Fin 2)) h₁ h₁₂ h₀ h₀₂ e e₁ e₀ c₂ ht₁ g₁₂ ht₀ g₀₂)

end Levels

end SheetOver

end AdditionalLemmas.CircleCore

end
