/-
Whiskering followed by a counit, for compositions read in a bicategory.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Framed
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Whiskering followed by a counit

For an adjunction `f ⊣ g` in a bicategory that the compositions are read in, whiskering the arrows
from `y` to the composite of `f` and `o` by `g`, followed by an arrow read as the whiskered counit,
is an equivalence onto the arrows from the composite of `g` and `y` to `o`. It is inverse to
transposition up to compositions with invertible arrows.

* `HigherFusion.isEquivalence_whiskerFst_counit`: the equivalence.
* `HigherFusion.opAdjunction`, `HigherFusion.isEquivalence_whiskerSnd_counit`: the mirror, with
  whiskering on the right, through the opposite bicategory.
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

include hA in
/-- **Whiskering followed by a counit is an equivalence**, for compositions read in a
bicategory. -/
theorem isEquivalence_whiskerFst_counit [FA.Full] [FA.Faithful] [FD.Full] [FD.Faithful]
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
    {f : A₁.Obj} {g g' : B.Obj} {y w : A.Obj} {p p' o : D.Obj} (τ : mp.Point g y p)
    (τ' : mp.Point g' w p') (l : hoCat (B.homSpace g g')) [IsIso (hoCat.homMk l.as)]
    (adj : Bicategory.Adjunction (FA₁.obj (hoCat.mk f)) (FB.obj (hoCat.mk g)))
    (ψ : FA.obj (hoCat.mk w) ≅ FA₁.obj (hoCat.mk f) ≫ FD.obj (hoCat.mk o))
    (e₀ : hoCat (D.homSpace p' o))
    (he₀ : FD.map (hoCat.homMk e₀.as) = (Fp.iso τ').hom ≫
      inv (FB.map (hoCat.homMk l.as)) ▷ FA.obj (hoCat.mk w) ≫ FB.obj (hoCat.mk g) ◁ ψ.hom ≫
        (α_ _ _ _).inv ≫ adj.counit ▷ FD.obj (hoCat.mk o) ≫ (λ_ _).hom) :
    (mp.whiskerFst τ τ' l ⋙ compRight hD p e₀).IsEquivalence := by
  have hA₁ := ra.isPairSpan.fst_complete
  have hB := mp.isPairSpan.fst_complete
  have hU := la.isPairSpan.fst_complete
  have := T.isPairSpan.isEquivalence
  have := ra.isPairSpan.isEquivalence
  -- triples near `(f, τ)` and `(f, τ')`, and a pair near `(f, o)`
  let F := Functor.prod' (hoCat.map (T.face₃ ≫ mq.first)) (hoCat.map T.face₀)
  let tt : hoCat mp.apex → T.apex.Obj := fun q => (F.objPreimage (hoCat.mk f, q)).as
  let it : ∀ q, F.obj (hoCat.mk (tt q)) ≅ (hoCat.mk f, q) := fun q => F.objObjPreimageIso _
  let P₀ : ∀ t, mp.Point (objMap (T.face₀ ≫ mp.first) t) (objMap (T.face₀ ≫ mp.second) t)
      (objMap (T.face₀ ≫ mp.third) t) := fun t => ⟨objMap T.face₀ t, rfl, rfl, rfl⟩
  let P₃ : ∀ t, mq.Point (objMap (T.face₃ ≫ mq.first) t) (objMap (T.face₀ ≫ mp.first) t)
      (objMap (T.face₃ ≫ mq.third) t) :=
    fun t => ⟨objMap T.face₃ t, rfl, (congrArg (fun h => objMap h t) T.second_eq).symm, rfl⟩
  let P₂ : ∀ t, ra.Point (objMap (T.face₃ ≫ mq.first) t) (objMap (T.face₀ ≫ mp.third) t)
      (objMap (T.face₁ ≫ la.third) t) :=
    fun t => ⟨objMap T.face₂ t, (congrArg (fun h => objMap h t) T.first_eq).symm,
      (congrArg (fun h => objMap h t) T.right_eq).symm,
      (congrArg (fun h => objMap h t) T.total_eq).symm⟩
  let P₁ : ∀ t, la.Point (objMap (T.face₃ ≫ mq.third) t) (objMap (T.face₀ ≫ mp.second) t)
      (objMap (T.face₁ ≫ la.third) t) :=
    fun t => ⟨objMap T.face₁ t, (congrArg (fun h => objMap h t) T.left_eq).symm,
      (congrArg (fun h => objMap h t) T.last_eq).symm, rfl⟩
  let iF : ∀ q, hoCat.mk (objMap (T.face₃ ≫ mq.first) (tt q)) ≅ hoCat.mk f :=
    fun q => (CategoryTheory.Prod.fst _ _).mapIso (it q)
  let iG : ∀ q, hoCat.mk (objMap (T.face₀ ≫ mp.first) (tt q)) ≅
      hoCat.mk (objMap mp.first q.as) :=
    fun q => (hoCat.map mp.first).mapIso ((CategoryTheory.Prod.snd _ _).mapIso (it q))
  let iY : ∀ q, hoCat.mk (objMap (T.face₀ ≫ mp.second) (tt q)) ≅
      hoCat.mk (objMap mp.second q.as) :=
    fun q => (hoCat.map mp.second).mapIso ((CategoryTheory.Prod.snd _ _).mapIso (it q))
  let t := tt (hoCat.mk τ.pt)
  let t' := tt (hoCat.mk τ'.pt)
  let ig : hoCat.mk (objMap (T.face₀ ≫ mp.first) t) ≅ hoCat.mk g :=
    iG _ ≪≫ eqToIso (congrArg hoCat.mk τ.fst_eq)
  let ig' : hoCat.mk (objMap (T.face₀ ≫ mp.first) t') ≅ hoCat.mk g' :=
    iG _ ≪≫ eqToIso (congrArg hoCat.mk τ'.fst_eq)
  let iy : hoCat.mk (objMap (T.face₀ ≫ mp.second) t) ≅ hoCat.mk y :=
    iY _ ≪≫ eqToIso (congrArg hoCat.mk τ.snd_eq)
  let iw : hoCat.mk (objMap (T.face₀ ≫ mp.second) t') ≅ hoCat.mk w :=
    iY _ ≪≫ eqToIso (congrArg hoCat.mk τ'.snd_eq)
  let R := Functor.prod' (hoCat.map ra.first) (hoCat.map ra.second)
  let z := (R.objPreimage (hoCat.mk f, hoCat.mk o)).as
  let iz : R.obj (hoCat.mk z) ≅ (hoCat.mk f, hoCat.mk o) := R.objObjPreimageIso _
  let σx : ra.Point (objMap ra.first z) (objMap ra.second z) (objMap ra.third z) :=
    ⟨z, rfl, rfl, rfl⟩
  let izF : hoCat.mk (objMap ra.first z) ≅ hoCat.mk f := (CategoryTheory.Prod.fst _ _).mapIso iz
  let izD : hoCat.mk (objMap ra.second z) ≅ hoCat.mk o := (CategoryTheory.Prod.snd _ _).mapIso iz
  let ic : hoCat.mk (objMap (T.face₃ ≫ mq.first) t) ≅ hoCat.mk (objMap ra.first z) :=
    iF (hoCat.mk τ.pt) ≪≫ izF.symm
  -- the classes of these isomorphisms
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hA₁.1.isSegalSpace_zeroSlice
    ((iF (hoCat.mk τ.pt)).hom ≫ (iF (hoCat.mk τ'.pt)).inv :
      hoCat.mk (objMap (T.face₃ ≫ mq.first) t) ⟶ hoCat.mk (objMap (T.face₃ ≫ mq.first) t'))
  obtain ⟨k', hk'⟩ := hoCat.exists_homMk_eq hA₁.1.isSegalSpace_zeroSlice
    ((iF (hoCat.mk τ'.pt)).hom ≫ izF.inv)
  obtain ⟨cx, hcx⟩ := hoCat.exists_homMk_eq hA₁.1.isSegalSpace_zeroSlice ic.hom
  obtain ⟨lt, hlt⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice ig.hom
  obtain ⟨lg, hlg⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice ig'.hom
  obtain ⟨L, hL⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice
    (ig.hom ≫ hoCat.homMk l.as ≫ ig'.inv)
  obtain ⟨L', hL'⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice
    (ig.hom ≫ hoCat.homMk l.as)
  obtain ⟨m, hm⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice iy.hom
  obtain ⟨m', hm'⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice iw.hom
  obtain ⟨γ, hγ⟩ := hoCat.exists_homMk_eq hD.1.isSegalSpace_zeroSlice
    izD.inv
  have hk₀ : IsIso (hoCat.homMk k) := hk ▸ inferInstance
  have hcx₀ : IsIso (hoCat.homMk (hoCat.mk cx).as) := hcx ▸ ic.isIso_hom
  have hcx₁ : IsIso (hoCat.homMk cx) := hcx₀
  have hlt₀ : IsIso (hoCat.homMk lt) := hlt ▸ inferInstance
  have hL₀ : IsIso (hoCat.homMk L) := hL ▸ inferInstance
  have hm₀ : IsIso (hoCat.homMk m) := hm ▸ inferInstance
  have hm'₀ : IsIso (hoCat.homMk m') := hm' ▸ inferInstance
  have hγ₀ : IsIso (hoCat.homMk γ) := hγ ▸ Iso.isIso_inv _
  -- transposition at the triple
  let iL : FA₁.obj (hoCat.mk f) ≅ FA₁.obj (hoCat.mk (objMap (T.face₃ ≫ mq.first) t)) :=
    (FA₁.mapIso (iF (hoCat.mk τ.pt))).symm
  let iR : FB.obj (hoCat.mk g) ≅ FB.obj (hoCat.mk (objMap (T.face₀ ≫ mp.first) t)) :=
    (FB.mapIso ig).symm
  let adj' := Canon.BicatAdjunction.ofIsoRight (Canon.BicatAdjunction.ofIsoLeft adj iL) iR
  obtain ⟨i⟩ := iU (objMap (T.face₀ ≫ mp.second) t)
  obtain ⟨η, hη⟩ := exists_map_homMk_eq FU hU.1 (i.hom ≫ adj'.unit ≫ (Fq.iso (P₃ t)).inv)
  have hEq : (transposeArrow hA (σ _) (P₁ t) (P₂ t) σx η (hoCat.mk cx)).IsEquivalence :=
    isEquivalence_transposeArrow_of_frames hA hD Fq Fp Fc Fl Fr Fd T hT S hS σ hσ δ hδ iD t
      (P₃ t) (P₂ t) (P₁ t) (P₀ t) rfl rfl rfl rfl σx adj' η i hη (hoCat.mk cx)
  -- whiskering at the triples, followed by the transported counit
  obtain ⟨e, he, hes⟩ := hσ (objMap (T.face₀ ≫ mp.second) t) (objMap (T.face₀ ≫ mp.second) t')
  let q₃ := (mq.comp (P₃ t) (P₃ t')).obj (hoCat.mk k, hoCat.mk L)
  obtain ⟨μ, hμ⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice
    (inv (hoCat.homMk e.as) ≫ hoCat.homMk η.as ≫ hoCat.homMk q₃.as)
  have hμ' : hoCat.homMk e.as ≫ hoCat.homMk μ = hoCat.homMk η.as ≫ hoCat.homMk q₃.as := by
    rw [hμ, IsIso.hom_inv_id_assoc]
  have hkk : hoCat.homMk k ≫ hoCat.homMk k' = hoCat.homMk cx := by
    rw [hk, hk', hcx]
    simp [ic]
  obtain ⟨ek⟩ := nonempty_iso_of_homMk_eq hA₁
    (a := ((compFunctor hA₁ _ _ _).obj (hoCat.mk k, hoCat.mk k')).as) (a' := cx)
    ((homMk_compFunctor_obj hA₁ (hoCat.mk k) (hoCat.mk k')).trans hkk)
  obtain ⟨eμ⟩ := nonempty_iso_of_homMk_eq hU
    ((homMk_compFunctor_obj hU e (hoCat.mk μ)).trans
      (hμ'.trans (homMk_compFunctor_obj hU η q₃).symm))
  let Q' := (mp.comp (P₀ t') τ').obj (hoCat.mk lg, hoCat.mk m')
  let e₁ := (compFunctor hD _ _ _).obj (Q', e₀)
  let e₂ := (compFunctor hD _ _ _).obj (e₁, hoCat.mk γ)
  obtain ⟨c₁⟩ := nonempty_transposeArrow_whisker hA hD T t t' (P₃ t) (P₂ t) (P₁ t) (P₀ t) (P₃ t')
    (P₂ t') (P₁ t') (P₀ t') rfl rfl rfl rfl rfl rfl rfl rfl (σ _) (σ _) hes σx η (hoCat.mk μ)
    (hoCat.mk L) ek eμ e₂
  have hX : IsIso (hoCat.homMk ((compFunctor hA _ _ _).obj
      ((la.comp (σ (objMap (T.face₀ ≫ mp.second) t')) (P₁ t')).obj
          (hoCat.mk μ, hoCat.mk (A.idHom _)),
        ((ra.comp (P₂ t') σx).obj (hoCat.mk k', e₂)))).as) := by
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ FA ?_ _
    have hid : ∀ x, FA.map (hoCat.homMk (hoCat.mk (A.idHom x)).as) = 𝟙 _ := fun x =>
      (congrArg FA.map (hoCat.homMk_idHom x)).trans (FA.map_id _)
    simp only [homMk_compFunctor_obj, Functor.map_comp, Fl.map_comp, Fr.map_comp, hid,
      Bicategory.whiskerLeft_id, Category.comp_id]
    have hmu := congrArg FU.map hμ'
    rw [Functor.map_comp, Functor.map_comp, Fq.map_comp] at hmu
    refine isIso_transpose adj' (Fl.iso (σ _)) (Fl.iso (P₁ t')) (Fr.iso (P₂ t')) (Fq.iso (P₃ t))
      (Fq.iso (P₃ t')) (Fp.iso (P₀ t')) (Fr.iso σx) (hT t' (P₃ t') (P₂ t') (P₁ t') (P₀ t') rfl rfl
        rfl rfl) i hη (FU.map (hoCat.homMk e.as)) (FA₁.map (hoCat.homMk k))
      (FA₁.map (hoCat.homMk k')) (cx := FA₁.map (hoCat.homMk cx))
      (by rw [← Functor.map_comp, hkk]) (FB.map (hoCat.homMk L)) hmu
      (FA.map (hoCat.homMk m') ≫ ψ.hom ≫ FA₁.obj (hoCat.mk f) ◁ FD.map (hoCat.homMk γ) ≫
        iL.hom ▷ FD.obj (hoCat.mk (objMap ra.second z))) ?_
    have hn : FB.map (hoCat.homMk lg) ≫ inv (FB.map (hoCat.homMk l.as)) ≫ iR.hom =
        inv (FB.map (hoCat.homMk L)) := by
      refine IsIso.eq_inv_of_hom_inv_id ?_
      simp only [← Functor.map_inv, iR, Iso.symm_hom, Functor.mapIso_inv, ← Functor.map_comp]
      rw [hlg, hL]
      simp
    have ht := counit_transport adj.counit iL iR
      (FB.map (hoCat.homMk lg) ≫ inv (FB.map (hoCat.homMk l.as))) (FA.map (hoCat.homMk m')) ψ.hom
      (FD.map (hoCat.homMk γ))
    rw [Category.assoc, hn] at ht
    change FD.map (hoCat.homMk e₂.as) = _ ≫ _ ≫ _ ≫ _ ≫
      (iR.inv ▷ _ ≫ _ ◁ iL.inv ≫ adj.counit) ▷ _ ≫ _
    rw [← ht]
    simp only [e₂, e₁, Q', homMk_compFunctor_obj, Functor.map_comp, Fp.map_comp, he₀,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [Bicategory.comp_whiskerRight, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact Bicategory.whisker_exchange_assoc (inv (FB.map (hoCat.homMk l.as)))
      (FA.map (hoCat.homMk m')) _
  have h₂ := @Functor.isEquivalence_of_comp_right _ _ _ _ _ _
    (mp.whiskerFst (P₀ t) (P₀ t') (hoCat.mk L) ⋙ compRight hD _ e₂) _ hEq
    (@Functor.isEquivalence_of_iso _ _ _ _ _ _ c₁.symm
      (@isEquivalence_compRight _ _ hA _ _ _ _ hX))
  -- change of the pairs
  obtain ⟨el⟩ := nonempty_iso_of_homMk_eq hB
    (a := ((compFunctor hB _ _ _).obj (hoCat.mk L, hoCat.mk lg)).as) (a' := L')
    ((homMk_compFunctor_obj hB (hoCat.mk L) (hoCat.mk lg)).trans
      (show hoCat.homMk L ≫ hoCat.homMk lg = hoCat.homMk L' by simp [hL, hlg, hL']))
  obtain ⟨el'⟩ := nonempty_iso_of_homMk_eq hB
    (a := ((compFunctor hB _ _ _).obj (hoCat.mk lt, l)).as) (a' := L')
    ((homMk_compFunctor_obj hB (hoCat.mk lt) l).trans
      (show hoCat.homMk lt ≫ hoCat.homMk l.as = hoCat.homMk L' by rw [hlt, hL']))
  obtain ⟨d₁⟩ := CompSpan.nonempty_whiskerFst_compRight mp hD (P₀ t) (P₀ t') τ' el (hoCat.mk m')
  obtain ⟨d₂⟩ := nonempty_compRight_comp hD (a := objMap (T.face₀ ≫ mp.third) t) e₁ (hoCat.mk γ)
  obtain ⟨d₃⟩ := nonempty_compRight_comp hD (a := objMap (T.face₀ ≫ mp.third) t) Q' e₀
  let M' := compRight hA (objMap (T.face₀ ≫ mp.second) t) (hoCat.mk m')
  let Ψ := mp.whiskerFst (P₀ t) τ' (hoCat.mk L') ⋙ compRight hD _ e₀
  have h₃ : (M' ⋙ Ψ ⋙ compRight hD _ (hoCat.mk γ)).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (Functor.isoWhiskerLeft _ (d₂.symm ≪≫ Functor.isoWhiskerRight d₃.symm _) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight d₁ _ ≪≫ Functor.associator _ _ _) _ ≪≫
          Functor.associator _ _ _) h₂
  have h₄ := @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ M' _
    (isEquivalence_compRight hA m') h₃
  have h₅ : Ψ.IsEquivalence := @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ Ψ _
    (isEquivalence_compRight hD γ) h₄
  obtain ⟨d₄⟩ := CompSpan.nonempty_whiskerFst_compLeft mp hD (P₀ t) τ τ' el' (hoCat.mk m)
  let Q := (mp.comp (P₀ t) τ).obj (hoCat.mk lt, hoCat.mk m)
  have hQ : IsIso (hoCat.homMk Q.as) := CompSpan.isIso_homMk_comp mp _ _ hlt₀ hm₀
  obtain ⟨d₅⟩ := nonempty_compLeft_compRight hD (b := p) Q e₀
  refine @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _ (compLeft hD o Q)
    (isEquivalence_compLeft hD Q.as) ?_
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight d₄.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ d₅ ≪≫
        (Functor.associator _ _ _).symm)
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (isEquivalence_compLeft hA m) h₅)

section Mirror

open _root_.Bicategory.Opposite (opFunctor op2)

instance (a b : K) : (opFunctor a b).Full := ⟨fun η => ⟨η.unop2, rfl⟩⟩

instance (a b : K) : (opFunctor a b).Faithful :=
  ⟨fun h => congrArg _root_.Bicategory.Opposite.Hom2.unop2 h⟩

/-- An adjunction `f ⊣ g` as an adjunction `g ⊣ f` in the opposite bicategory. -/
def opAdjunction {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    Bicategory.Adjunction g.op f.op where
  unit := op2 adj.unit
  counit := op2 adj.counit
  left_triangle := by
    have h := congrArg op2 adj.right_triangle
    simp [Bicategory.leftZigzag, Bicategory.rightZigzag, bicategoricalComp] at h ⊢
    exact h
  right_triangle := by
    have h := congrArg op2 adj.left_triangle
    simp [Bicategory.leftZigzag, Bicategory.rightZigzag, bicategoricalComp] at h ⊢
    exact h

variable {mp' : CompSpan A B D} {mq' : CompSpan B A₁ U} {mc' : CompSpan A₁ B D₁}
  {la' : CompSpan A U A} {ra' : CompSpan D A₁ A} {dd' : CompSpan D D₁ D}
  {GA : hoCat A ⥤ (c ⟶ a)} {GB : hoCat B ⥤ (a ⟶ b)} {GA₁ : hoCat A₁ ⥤ (b ⟶ a)}
  {GU : hoCat U ⥤ (a ⟶ a)} {GD : hoCat D ⥤ (c ⟶ b)} {GD₁ : hoCat D₁ ⥤ (b ⟶ b)}

include hA in
/-- **Whiskering on the right followed by a counit is an equivalence**, for compositions read in a
bicategory: the arrows from `y` to the composite of `o` and a right adjoint of `f` are those from
the composite of `y` and `f` to `o`. -/
theorem isEquivalence_whiskerSnd_counit [GA.Full] [GA.Faithful] [GD.Full] [GD.Faithful]
    [GD₁.Full] [GU.Full] (Fq : mq'.Frame GB GA₁ GU) (Fp : mp'.Frame GA GB GD)
    (Fc : mc'.Frame GA₁ GB GD₁) (Fl : la'.Frame GA GU GA) (Fr : ra'.Frame GD GA₁ GA)
    (Fd : dd'.Frame GD GD₁ GD)
    (T : CompSpan.Assoc mp' la' ra' mq') (hT : T.IsFramed Fp Fl Fr Fq)
    (S : CompSpan.Assoc ra' dd' mp' mc') (hS : S.IsFramed Fr Fd Fp Fc)
    {oU : A.Obj → U.Obj} (σ : ∀ x, la'.swap.Point (oU x) x x)
    (hσ : ∀ x x', ∃ e : hoCat (U.homSpace (oU x) (oU x')), IsIso (hoCat.homMk e.as) ∧
      Nonempty (la'.swap.whiskerFst (σ x) (σ x') e ≅ 𝟭 _))
    (iU : ∀ x, Nonempty (GU.obj (hoCat.mk (oU x)) ≅ 𝟙 a))
    {oD : D.Obj → D₁.Obj} (δ : ∀ z, dd'.swap.Point (oD z) z z)
    (hδ : ∀ z z', ∃ e : hoCat (D₁.homSpace (oD z) (oD z')), IsIso (hoCat.homMk e.as) ∧
      Nonempty (dd'.swap.whiskerFst (δ z) (δ z') e ≅ 𝟭 _))
    (iD : ∀ z, Nonempty (GD₁.obj (hoCat.mk (oD z)) ≅ 𝟙 b))
    {g : A₁.Obj} {f f' : B.Obj} {y w : A.Obj} {p p' o : D.Obj} (τ : mp'.Point y f p)
    (τ' : mp'.Point w f' p') (l : hoCat (B.homSpace f f')) [IsIso (hoCat.homMk l.as)]
    (adj : Bicategory.Adjunction (GB.obj (hoCat.mk f)) (GA₁.obj (hoCat.mk g)))
    (ψ : GA.obj (hoCat.mk w) ≅ GD.obj (hoCat.mk o) ≫ GA₁.obj (hoCat.mk g))
    (e₀ : hoCat (D.homSpace p' o))
    (he₀ : GD.map (hoCat.homMk e₀.as) = (Fp.iso τ').hom ≫
      GA.obj (hoCat.mk w) ◁ inv (GB.map (hoCat.homMk l.as)) ≫ ψ.hom ▷ GB.obj (hoCat.mk f) ≫
        (α_ _ _ _).hom ≫ GD.obj (hoCat.mk o) ◁ adj.counit ≫ (ρ_ _).hom) :
    (mp'.swap.whiskerFst τ.swap τ'.swap l ⋙ compRight hD p e₀).IsEquivalence := by
  have hU := la'.isPairSpan.snd_complete
  have hD₁ := dd'.isPairSpan.snd_complete
  refine isEquivalence_whiskerFst_counit hA hD (Fq.swap hU) (Fp.swap hD) (Fc.swap hD₁)
    (Fl.swap hA) (Fr.swap hA) (Fd.swap hD) T.swap (hT.swap hD hU hA) S.swap (hS.swap hA hD₁ hD)
    σ hσ (fun x => (iU x).map (opFunctor a a).mapIso) δ hδ
    (fun z => (iD z).map (opFunctor b b).mapIso) τ.swap τ'.swap l (opAdjunction adj)
    ((opFunctor c a).mapIso ψ) e₀ ?_
  change op2 (GD.map (hoCat.homMk e₀.as)) = _
  rw [he₀]
  simp only [_root_.Bicategory.Opposite.op2_comp, ← Functor.map_inv]
  rfl

end Mirror

end HigherFusion

end
