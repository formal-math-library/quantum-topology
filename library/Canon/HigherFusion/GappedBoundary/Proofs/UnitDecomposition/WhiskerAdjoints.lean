/-
Whiskering by an arrow with a left adjoint is an adjoint on both sides.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Framed
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Vertical
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.FixedComposition
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Whiskering as an adjoint

For an adjunction `f ⊣ g` in a bicategory that the compositions are read in, whiskering by `g`
followed by transposition is composition with a fixed arrow. If the arrows of the whiskered space
have adjoints on both sides, whiskering by `g` is therefore a left and a right adjoint; so it keeps
coproducts and zero objects.

* `HigherFusion.adjoints_whiskerFst`.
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

include hD in
/-- **Whiskering by a right adjoint is an adjoint on both sides.** -/
theorem adjoints_whiskerFst [FA.Full] [FA.Faithful] [FD.Full] [FD.Faithful]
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
    (hadj : ∀ {x y : A.Obj} (h : markedObj hA x ⟶ markedObj hA y),
      (∃ l, Nonempty (Bicategory.Adjunction l h)) ∧ ∃ r, Nonempty (Bicategory.Adjunction h r))
    {f : A₁.Obj} {g : B.Obj} {w : A.Obj} {p : D.Obj} (τ : mp.Point g w p)
    (adj : Bicategory.Adjunction (FA₁.obj (hoCat.mk f)) (FB.obj (hoCat.mk g))) :
    (mp.whiskerFst τ τ (hoCat.mk (B.idHom g))).IsLeftAdjoint ∧
      (mp.whiskerFst τ τ (hoCat.mk (B.idHom g))).IsRightAdjoint := by
  have hA₁ := ra.isPairSpan.fst_complete
  have hB := mp.isPairSpan.fst_complete
  have hU := la.isPairSpan.fst_complete
  have := T.isPairSpan.isEquivalence
  -- a triple near `(f, τ)`
  let F := Functor.prod' (hoCat.map (T.face₃ ≫ mq.first)) (hoCat.map T.face₀)
  let t := (F.objPreimage (hoCat.mk f, hoCat.mk τ.pt)).as
  let it : F.obj (hoCat.mk t) ≅ (hoCat.mk f, hoCat.mk τ.pt) := F.objObjPreimageIso _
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
      eqToIso (congrArg hoCat.mk τ.fst_eq)
  let iW : hoCat.mk (objMap (T.face₀ ≫ mp.second) t) ≅ hoCat.mk w :=
    (hoCat.map mp.second).mapIso ((CategoryTheory.Prod.snd _ _).mapIso it) ≪≫
      eqToIso (congrArg hoCat.mk τ.snd_eq)
  -- transposition there, after whiskering
  let adj' := Canon.BicatAdjunction.ofIsoRight
    (Canon.BicatAdjunction.ofIsoLeft adj (FA₁.mapIso iF).symm) (FB.mapIso iG).symm
  obtain ⟨i⟩ := iU (objMap (T.face₀ ≫ mp.second) t)
  obtain ⟨η, hη⟩ := exists_map_homMk_eq FU hU.1 (i.hom ≫ adj'.unit ≫ (Fq.iso P₃).inv)
  have hc : IsIso (hoCat.homMk
      (hoCat.mk (A₁.idHom (objMap (T.face₃ ≫ mq.first) t))).as) := by
    change IsIso (hoCat.homMk (A₁.idHom _))
    rw [hoCat.homMk_idHom]
    infer_instance
  have hEq := isEquivalence_transposeArrow_of_frames hA hD Fq Fp Fc Fl Fr Fd T hT S hS σ hσ δ hδ iD
    t P₃ P₂ P₁ P₀ rfl rfl rfl rfl P₂ adj' η i hη (hoCat.mk (A₁.idHom _))
  obtain ⟨e, he, hes⟩ := hσ (objMap (T.face₀ ≫ mp.second) t) (objMap (T.face₀ ≫ mp.second) t)
  obtain ⟨u⟩ := nonempty_compFunctor_leftUnit hA₁ (a := objMap (T.face₃ ≫ mq.first) t)
    (b := objMap (T.face₃ ≫ mq.first) t)
  let q₃ := (mq.comp P₃ P₃).obj
    (hoCat.mk (A₁.idHom _), hoCat.mk (B.idHom (objMap (T.face₀ ≫ mp.first) t)))
  obtain ⟨μ, hμ⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice
    (inv (hoCat.homMk e.as) ≫ hoCat.homMk η.as ≫ hoCat.homMk q₃.as)
  obtain ⟨eμ⟩ := nonempty_iso_of_homMk_eq hU
    ((homMk_compFunctor_obj hU e (hoCat.mk μ)).trans
      ((show hoCat.homMk e.as ≫ hoCat.homMk μ = hoCat.homMk η.as ≫ hoCat.homMk q₃.as by
          rw [hμ, IsIso.hom_inv_id_assoc]).trans (homMk_compFunctor_obj hU η q₃).symm))
  obtain ⟨c₁⟩ := nonempty_transposeArrow_whisker hA hD T t t P₃ P₂ P₁ P₀ P₃ P₂ P₁ P₀ rfl rfl rfl
    rfl rfl rfl rfl rfl (σ _) (σ _) hes P₂ η (hoCat.mk μ) (hoCat.mk (B.idHom _))
    (u.app (hoCat.mk (A₁.idHom _))) eμ (hoCat.mk (D.idHom (objMap (T.face₀ ≫ mp.third) t)))
  have : (compRight hD (objMap (T.face₀ ≫ mp.third) t)
      (hoCat.mk (D.idHom (objMap (T.face₀ ≫ mp.third) t)))).IsEquivalence := by
    have : IsIso (hoCat.homMk (D.idHom (objMap (T.face₀ ≫ mp.third) t))) := by
      rw [hoCat.homMk_idHom]
      infer_instance
    exact isEquivalence_compRight hD _
  have hcomp : ∀ {x y z : A.Obj} (k : hoCat (A.homSpace y z)),
      (compRight hA x k).IsLeftAdjoint ∧ (compRight hA x k).IsRightAdjoint := fun k => by
    obtain ⟨⟨l, ⟨adjl⟩⟩, r, ⟨adjr⟩⟩ := hadj ((markedHom hA _ _).obj k)
    exact adjoints_compRight hA k adjl adjr
  have h₀ := @adjoints_of_comp _ _ _ _ _ _ _ _ this _ (Iso.refl _)
    (@adjoints_of_comp _ _ _ _ _ _ _ _ hEq _ c₁ (hcomp _))
  -- change of the pair
  obtain ⟨m, hm⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice iW.hom
  obtain ⟨lg, hlg⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice iG.hom
  have hm₀ : IsIso (hoCat.homMk m) := hm ▸ inferInstance
  have hlg₀ : IsIso (hoCat.homMk lg) := hlg ▸ inferInstance
  have hQ : IsIso (hoCat.homMk ((mp.comp P₀ τ).obj (hoCat.mk lg, hoCat.mk m)).as) :=
    CompSpan.isIso_homMk_comp mp _ _ hlg₀ hm₀
  obtain ⟨u₁⟩ := nonempty_compFunctor_leftUnit hB (a := objMap (T.face₀ ≫ mp.first) t) (b := g)
  obtain ⟨u₂⟩ := nonempty_compFunctor_rightUnit hB (a := objMap (T.face₀ ≫ mp.first) t) (b := g)
  obtain ⟨d₁⟩ := CompSpan.nonempty_whiskerFst_compRight mp hD P₀ P₀ τ (u₁.app (hoCat.mk lg))
    (hoCat.mk m)
  obtain ⟨d₂⟩ := CompSpan.nonempty_whiskerFst_compLeft mp hD P₀ τ τ (u₂.app (hoCat.mk lg))
    (hoCat.mk m)
  let Q := (mp.comp P₀ τ).obj (hoCat.mk lg, hoCat.mk m)
  have : (Prod.sectL (hoCat (D.homSpace (objMap (T.face₀ ≫ mp.third) t)
      (objMap (T.face₀ ≫ mp.third) t))) Q ⋙ compFunctor hD _ _ p).IsEquivalence :=
    isEquivalence_compRight hD Q.as
  have : (Prod.sectL (hoCat (A.homSpace (objMap (T.face₀ ≫ mp.second) t)
      (objMap (T.face₀ ≫ mp.second) t))) (hoCat.mk m) ⋙ compFunctor hA _ _ w).IsEquivalence :=
    isEquivalence_compRight hA m
  have : (Prod.sectR Q (hoCat (D.homSpace p p)) ⋙ compFunctor hD _ p p).IsEquivalence :=
    isEquivalence_compLeft hD Q.as
  have : (Prod.sectR (hoCat.mk m) (hoCat (A.homSpace w w)) ⋙ compFunctor hA _ w w).IsEquivalence :=
    isEquivalence_compLeft hA m
  obtain ⟨_, _⟩ := h₀
  have h₁ := adjoints_of_comp_left d₁.symm ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := h₁
  exact adjoints_of_comp d₂ ⟨inferInstance, inferInstance⟩

end HigherFusion
