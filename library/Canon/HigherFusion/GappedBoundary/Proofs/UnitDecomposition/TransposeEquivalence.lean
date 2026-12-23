/-
Transposition at composites read in a bicategory.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.ArrowFrames
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Framed
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Vertical
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Transposition at any composites

For an adjunction `f ⊣ g` in a bicategory that the compositions are read in, whiskering the arrows
out of a composite of `g` and `x` by `f`, after an arrow read as the whiskered unit, is an
equivalence onto the arrows out of `x`. The composites need not lie under one triple.

* `HigherFusion.isEquivalence_whiskerFst_unit`, and for arrows
  `HigherFusion.isEquivalence_whiskerFst_unit_arrows`.
-/

universe v w₁ v₁ u₁

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {A A₁ B U D D₁ : NUpleSimplicialSpace.{v} (n + 2)} {K : Type u₁}
  [Bicategory.{w₁, v₁} K] {a b c : K} {mq : CompSpan A₁ B U} {mp : CompSpan B A D}
  {mc : CompSpan B A₁ D₁} {la : CompSpan U A A} {ra : CompSpan A₁ D A} {dd : CompSpan D₁ D D}
  (hA : IsCompleteNFoldSegal A) (hD : IsCompleteNFoldSegal D)
  {FA₁ : hoCat A₁ ⥤ (a ⟶ b)} {FB : hoCat B ⥤ (b ⟶ a)} {FU : hoCat U ⥤ (a ⟶ a)}
  {FA : hoCat A ⥤ (a ⟶ c)} {FD : hoCat D ⥤ (b ⟶ c)} {FD₁ : hoCat D₁ ⥤ (b ⟶ b)}

open Bicategory in
/-- The unit at isomorphic adjoints, whiskered and moved to the given ones. -/
theorem unit_transport {f f₀ : a ⟶ b} {g g₀ : b ⟶ a} {x x₀ : a ⟶ c} {p p₀ : b ⟶ c} {z : a ⟶ c}
    (u : 𝟙 a ⟶ f ≫ g) (iF : f₀ ≅ f) (iG : g₀ ≅ g) (X : x₀ ⟶ x) (τ₀ : p₀ ≅ g₀ ≫ x₀)
    (P : g ≫ x ⟶ p) (Z : f ≫ p ⟶ z) :
    ((u ≫ iF.inv ▷ g) ≫ f₀ ◁ iG.inv) ▷ x₀ ≫ (α_ f₀ g₀ x₀).hom ≫ f₀ ◁ τ₀.inv ≫ iF.hom ▷ p₀ ≫
        f ◁ (τ₀.hom ≫ iG.hom ▷ x₀ ≫ g ◁ X ≫ P) ≫ Z =
      (λ_ x₀).hom ≫ X ≫ (λ_ x).inv ≫ u ▷ x ≫ (α_ f g x).hom ≫ f ◁ P ≫ Z := by
  have h₁ : f₀ ◁ τ₀.inv ≫ iF.hom ▷ p₀ ≫ f ◁ (τ₀.hom ≫ iG.hom ▷ x₀ ≫ g ◁ X ≫ P) ≫ Z =
      iF.hom ▷ (g₀ ≫ x₀) ≫ f ◁ (iG.hom ▷ x₀ ≫ g ◁ X ≫ P) ≫ Z := by
    rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc]
  have h₂ : ((u ≫ iF.inv ▷ g) ≫ f₀ ◁ iG.inv) ≫ iF.hom ▷ g₀ ≫ f ◁ iG.hom = u := by
    rw [Category.assoc, Category.assoc, whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp,
      Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id, inv_hom_whiskerRight,
      Category.comp_id]
  rw [h₁, ← associator_naturality_left_assoc, Bicategory.whiskerLeft_comp]
  simp only [Category.assoc] at h₂ ⊢
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [h₂, Bicategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
  simp

include hD in
/-- **Transposition is an equivalence at any composites.** -/
theorem isEquivalence_whiskerFst_unit [FA.Full] [FA.Faithful] [FD.Full] [FD.Faithful]
    [FD₁.Full] [FU.Full] (Fq : mq.Frame FA₁ FB FU) (Fp : mp.Frame FB FA FD)
    (Fc : mc.Frame FB FA₁ FD₁) (Fl : la.Frame FU FA FA) (Fr : ra.Frame FA₁ FD FA)
    (Fd : dd.Frame FD₁ FD FD)
    (T : CompSpan.Assoc mq ra la mp) (hT : T.IsFramed Fq Fr Fl Fp)
    (S : CompSpan.Assoc mc mp dd ra) (hS : S.IsFramed Fc Fp Fd Fr)
    {oU : A.Obj → U.Obj} (σ : ∀ x, la.Point (oU x) x x)
    (hσ : ∀ x x', ∃ e : hoCat (U.homSpace (oU x) (oU x')), IsIso (hoCat.homMk e.as) ∧
      Nonempty (la.whiskerFst (σ x) (σ x') e ≅ 𝟭 _))
    (iU : ∀ x, Nonempty (FU.obj (hoCat.mk (oU x)) ≅ 𝟙 a))
    {oD : D.Obj → D₁.Obj} (δ : ∀ z, dd.Point (oD z) z z)
    (hδ : ∀ z z', ∃ e : hoCat (D₁.homSpace (oD z) (oD z')), IsIso (hoCat.homMk e.as) ∧
      Nonempty (dd.whiskerFst (δ z) (δ z') e ≅ 𝟭 _))
    (iD : ∀ z, Nonempty (FD₁.obj (hoCat.mk (oD z)) ≅ 𝟙 b))
    {f f' : A₁.Obj} {g : B.Obj} {x r v : A.Obj} {p o : D.Obj} (τ : ra.Point f p r)
    (τ' : ra.Point f' o v) (l : hoCat (A₁.homSpace f f')) [IsIso (hoCat.homMk l.as)]
    (adj : Bicategory.Adjunction (FA₁.obj (hoCat.mk f)) (FB.obj (hoCat.mk g)))
    (ψ : FD.obj (hoCat.mk p) ≅ FB.obj (hoCat.mk g) ≫ FA.obj (hoCat.mk x))
    (L : hoCat (A.homSpace x r))
    (hL : FA.map (hoCat.homMk L.as) = (λ_ _).inv ≫ adj.unit ▷ FA.obj (hoCat.mk x) ≫
      (α_ _ _ _).hom ≫ FA₁.obj (hoCat.mk f) ◁ ψ.inv ≫ (Fr.iso τ).inv) :
    (ra.whiskerFst τ τ' l ⋙ compLeft hA v L).IsEquivalence := by
  have hA₁ := ra.isPairSpan.fst_complete
  have hU := la.isPairSpan.fst_complete
  have := T.isPairSpan.isEquivalence
  have := mp.isPairSpan.isEquivalence
  -- a triple near `(f, g, x)`
  let M := Functor.prod' (hoCat.map mp.first) (hoCat.map mp.second)
  let y := (M.objPreimage (hoCat.mk g, hoCat.mk x)).as
  let iy : M.obj (hoCat.mk y) ≅ (hoCat.mk g, hoCat.mk x) := M.objObjPreimageIso _
  let F := Functor.prod' (hoCat.map (T.face₃ ≫ mq.first)) (hoCat.map T.face₀)
  let t := (F.objPreimage (hoCat.mk f, hoCat.mk y)).as
  let it : F.obj (hoCat.mk t) ≅ (hoCat.mk f, hoCat.mk y) := F.objObjPreimageIso _
  let P₀ : mp.Point (objMap (T.face₀ ≫ mp.first) t) (objMap (T.face₀ ≫ mp.second) t)
      (objMap (T.face₀ ≫ mp.third) t) := ⟨objMap T.face₀ t, rfl, rfl, rfl⟩
  let P₃ : mq.Point (objMap (T.face₃ ≫ mq.first) t) (objMap (T.face₀ ≫ mp.first) t)
      (objMap (T.face₃ ≫ mq.third) t) :=
    ⟨objMap T.face₃ t, rfl, (congrArg (fun h => objMap h t) T.second_eq).symm, rfl⟩
  let P₂ : ra.Point (objMap (T.face₃ ≫ mq.first) t) (objMap (T.face₀ ≫ mp.third) t)
      (objMap (T.face₁ ≫ la.third) t) :=
    ⟨objMap T.face₂ t, (congrArg (fun h => objMap h t) T.first_eq).symm,
      (congrArg (fun h => objMap h t) T.right_eq).symm,
      (congrArg (fun h => objMap h t) T.total_eq).symm⟩
  let P₁ : la.Point (objMap (T.face₃ ≫ mq.third) t) (objMap (T.face₀ ≫ mp.second) t)
      (objMap (T.face₁ ≫ la.third) t) :=
    ⟨objMap T.face₁ t, (congrArg (fun h => objMap h t) T.left_eq).symm,
      (congrArg (fun h => objMap h t) T.last_eq).symm, rfl⟩
  let iF : hoCat.mk (objMap (T.face₃ ≫ mq.first) t) ≅ hoCat.mk f :=
    (CategoryTheory.Prod.fst _ _).mapIso it
  let iG : hoCat.mk (objMap (T.face₀ ≫ mp.first) t) ≅ hoCat.mk g :=
    (hoCat.map mp.first).mapIso ((CategoryTheory.Prod.snd _ _).mapIso it) ≪≫
      (CategoryTheory.Prod.fst _ _).mapIso iy
  let iX : hoCat.mk (objMap (T.face₀ ≫ mp.second) t) ≅ hoCat.mk x :=
    (hoCat.map mp.second).mapIso ((CategoryTheory.Prod.snd _ _).mapIso it) ≪≫
      (CategoryTheory.Prod.snd _ _).mapIso iy
  -- transposition there
  let adj' := Canon.BicatAdjunction.ofIsoRight
    (Canon.BicatAdjunction.ofIsoLeft adj (FA₁.mapIso iF).symm) (FB.mapIso iG).symm
  obtain ⟨i⟩ := iU (objMap (T.face₀ ≫ mp.second) t)
  obtain ⟨η, hη⟩ := exists_map_homMk_eq FU hU.1 (i.hom ≫ adj'.unit ≫ (Fq.iso P₃).inv)
  obtain ⟨α, hα⟩ := hoCat.exists_homMk_eq hA₁.1.isSegalSpace_zeroSlice iF.hom
  obtain ⟨cl, hcl⟩ := hoCat.exists_homMk_eq hA₁.1.isSegalSpace_zeroSlice
    (iF.hom ≫ hoCat.homMk l.as)
  have : IsIso (hoCat.homMk (hoCat.mk cl).as) := by
    change IsIso (hoCat.homMk cl)
    rw [hcl]
    infer_instance
  have hEq := isEquivalence_transposeArrow_of_frames hA hD Fq Fp Fc Fl Fr Fd T hT S hS σ hσ δ hδ iD
    t P₃ P₂ P₁ P₀ rfl rfl rfl rfl τ' adj' η i hη (hoCat.mk cl)
  -- the change of pairs
  let q := (Fp.iso P₀).hom ≫ FB.map iG.hom ▷ _ ≫ FB.obj (hoCat.mk g) ◁ FA.map iX.hom ≫ ψ.inv
  obtain ⟨β, hβ⟩ := exists_map_homMk_eq FD hD.1 q
  obtain ⟨m, hm⟩ := exists_map_homMk_eq FA hA.1 (((Fl.iso (σ _)).hom ≫ i.hom ▷ _ ≫ (λ_ _).hom) ≫
    FA.map iX.hom)
  have hβ₀ : IsIso (hoCat.homMk β.as) :=
    @isIso_of_reflects_iso _ _ _ _ _ _ _ FD (hβ ▸ inferInstance) _
  have hm₀ : IsIso (hoCat.homMk m.as) :=
    @isIso_of_reflects_iso _ _ _ _ _ _ _ FA (hm ▸ inferInstance) _
  obtain ⟨ei⟩ := nonempty_iso_of_homMk_eq hA₁
    (a := ((compFunctor hA₁ _ _ _).obj (hoCat.mk α, l)).as) (a' := cl)
    ((homMk_compFunctor_obj hA₁ (hoCat.mk α) l).trans
      (show hoCat.homMk α ≫ hoCat.homMk l.as = hoCat.homMk cl by rw [hα, hcl]))
  obtain ⟨e₁⟩ := CompSpan.nonempty_whiskerFst_compLeft ra hA P₂ τ τ' ei β
  let L₀ := (la.comp (σ _) P₁).obj (η, hoCat.mk (A.idHom _))
  let Q := (ra.comp P₂ τ).obj (hoCat.mk α, β)
  obtain ⟨e₂⟩ := nonempty_compLeft_comp hA (d := v) L₀ Q
  obtain ⟨e₃⟩ := nonempty_compLeft_comp hA (d := v) m L
  have hclass : hoCat.homMk L₀.as ≫ hoCat.homMk Q.as = hoCat.homMk m.as ≫ hoCat.homMk L.as := by
    apply FA.map_injective
    have hid : FA.map (hoCat.homMk (hoCat.mk (A.idHom (objMap (T.face₀ ≫ mp.second) t))).as) =
        𝟙 _ := (congrArg FA.map (hoCat.homMk_idHom _)).trans (FA.map_id _)
    have h₁₂ := (Fl.iso P₁).inv ≫= hT t P₃ P₂ P₁ P₀ rfl rfl rfl rfl
    rw [Iso.inv_hom_id_assoc] at h₁₂
    have hh : (Fl.iso P₁).inv ≫ (Fr.iso P₂).hom = (Fq.iso P₃).hom ▷ FA.obj _ ≫
        (α_ _ _ _).hom ≫ FA₁.obj _ ◁ (Fp.iso P₀).inv := by
      rw [reassoc_of% h₁₂, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
        Bicategory.whiskerLeft_id, Category.comp_id]
    simp only [Functor.map_comp, L₀, Q, Fl.map_comp, Fr.map_comp, hid, Bicategory.whiskerLeft_id,
      Category.comp_id, hη, hβ, hm, hL, Category.assoc]
    rw [show hoCat.homMk (hoCat.mk α).as = iF.hom from hα]
    rw [reassoc_of% hh]
    simp only [Bicategory.comp_whiskerRight, Category.assoc,
      Bicategory.inv_hom_whiskerRight_assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    refine Eq.trans ?_ (unit_transport adj.unit (FA₁.mapIso iF) (FB.mapIso iG) (FA.map iX.hom)
      (Fp.iso P₀) ψ.inv (Fr.iso τ).inv)
    simp [adj', q, Canon.BicatAdjunction.ofIsoRight, Canon.BicatAdjunction.ofIsoLeft]
  obtain ⟨e₄⟩ := nonempty_iso_of_homMk_eq hA
    (a := ((compFunctor hA _ _ _).obj (L₀, Q)).as) (a' := ((compFunctor hA _ _ _).obj (m, L)).as)
    ((homMk_compFunctor_obj hA L₀ Q).trans (hclass.trans (homMk_compFunctor_obj hA m L).symm))
  let e₅ : compLeft hA v ((compFunctor hA _ _ _).obj (L₀, Q)) ≅
      compLeft hA v ((compFunctor hA _ _ _).obj (m, L)) :=
    Functor.isoWhiskerRight (NatIso.ofComponents (fun k => e₄.prod (Iso.refl k)) fun h =>
      Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id h).trans (Category.id_comp h).symm)) _
  have hl := isEquivalence_compLeft hD (c := o) β.as
  have hm' := isEquivalence_compLeft hA (c := v) m.as
  refine @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _ (compLeft hA v m) hm' ?_
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (e₂ ≪≫ e₅ ≪≫ e₃.symm) ≪≫
        (Functor.associator _ _ _).symm)
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hl hEq)

section Arrows

variable {m : ℕ} {X : NUpleSimplicialSpace.{v} (m + 3)} (hX : IsCompleteNFoldSegal X)
  {a b c : X.Obj}

/-- **Transposition of arrows is an equivalence**: arrows from a composite of `g` and `y` are those
from `y` to the composites with `f`, for `f ⊣ g`. -/
theorem isEquivalence_whiskerFst_unit_arrows {f f' : (X.homSpace a b).Obj}
    {g : (X.homSpace b a).Obj} {y r v : (X.homSpace a c).Obj} {p o : (X.homSpace b c).Obj}
    (τ : (arrowSpan hX a b c).Point f p r) (τ' : (arrowSpan hX a b c).Point f' o v)
    (l : hoCat ((X.homSpace a b).homSpace f f')) [IsIso (hoCat.homMk l.as)]
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk g)))
    (ψ : (arrowHom hX b c).obj (hoCat.mk p) ≅
      (arrowHom hX b a).obj (hoCat.mk g) ≫ (arrowHom hX a c).obj (hoCat.mk y))
    (L : hoCat ((X.homSpace a c).homSpace y r))
    (hL : (arrowHom hX a c).map (hoCat.homMk L.as) = (λ_ _).inv ≫
      adj.unit ▷ (arrowHom hX a c).obj (hoCat.mk y) ≫ (α_ _ _ _).hom ≫
        (arrowHom hX a b).obj (hoCat.mk f) ◁ ψ.inv ≫ ((arrowFrame hX a b c).iso τ).inv) :
    ((arrowSpan hX a b c).whiskerFst τ τ' l ⋙
      compLeft (isCompleteNFoldSegal_homSpace hX a c) v L).IsEquivalence :=
  isEquivalence_whiskerFst_unit (isCompleteNFoldSegal_homSpace hX a c)
    (isCompleteNFoldSegal_homSpace hX b c) (arrowFrame hX a b a) (arrowFrame hX b a c)
    (arrowFrame hX b a b) (arrowFrame hX a a c) (arrowFrame hX a b c) (arrowFrame hX b b c)
    (tripleAssoc hX a b a c) (isFramed_tripleAssoc hX a b a c) (tripleAssoc hX b a b c)
    (isFramed_tripleAssoc hX b a b c) (leftUnitPoint hX a c)
    (exists_whiskerFst_leftUnitPoint hX a c) (fun _ => nonempty_pathArrow_iso_id hX a _)
    (leftUnitPoint hX b c) (exists_whiskerFst_leftUnitPoint hX b c)
    (fun _ => nonempty_pathArrow_iso_id hX b _) τ τ' l adj ψ L hL

end Arrows

end HigherFusion
