/-
Bicolimits of presentable linear categories as universal functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Fibres
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Transformations
import Canon.Bridge.Proofs.FactorizationHomology.Products.Finite

/-!
# Bicolimits are universal functors

The functor from the glued category of a diagram to the apex of a bicolimit cocone is universal,
so finite products of bicolimits classify the functors of several variables.

* `FactorizationHomology.Bridge.glueDescend σ`: the functor.
* `FactorizationHomology.Bridge.isUniversal_glueDescend`
* `FactorizationHomology.Bridge.isUniversal_pi_glueDescend`
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon Canon.PresentableLinearCategory

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]
  {F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}
  {D : PresentableLinearCategory.{w, w, w + 1} k}

/-- The functor on the glued category that a cocone is. -/
def glueDescend (σ : F ⟶ constPseudofunctor _ D) : Glued F ⥤ D.carrier :=
  Localization.Construction.lift (descend σ) fun _ _ a ha => isIso_descend_map σ a ha

theorem glueDescend_map_Q (σ : F ⟶ constPseudofunctor _ D) {X Y : Fibres F} (a : X ⟶ Y) :
    (glueDescend σ).map ((invertedArrows F).Q.map a) = (descend σ).map a :=
  Category.id_comp ((descend σ).map a)

theorem glueDescend_map_glue (σ : F ⟶ constPseudofunctor _ D) {j : J}
    {x y : (F.obj ⟨j⟩).carrier} (u : x ⟶ y) :
    (glueDescend σ).map ((glue F j).map u) = (σ.app ⟨j⟩).functor.map u :=
  (glueDescend_map_Q σ _).trans (descend_map_vert σ u)

theorem glueDescend_map_glueArrow (σ : F ⟶ constPseudofunctor _ D) {i j : J} (f : i ⟶ j)
    (x : (F.obj ⟨i⟩).carrier) :
    (glueDescend σ).map (glueArrow f x).hom = (natIso σ f).inv.app x :=
  (glueDescend_map_Q σ _).trans
    ((congrArg (_ ≫ ·) ((σ.app ⟨j⟩).functor.map_id _)).trans (Category.comp_id _))

/-- The functor to the apex of a bicolimit cocone is universal. -/
theorem isUniversal_glueDescend {σ : F ⟶ constPseudofunctor _ D} (hσ : Canon.IsBicolimit σ) :
    IsUniversal (glueTests F) (idTests (toPr D)) (glueDescend σ) where
  tested {E G} hG := by
    rintro φ ⟨j, rfl⟩
    obtain ⟨_, _, _⟩ := (isTested_id_iff (P := toPr D)).1 hG
    have := (σ.app ⟨j⟩).additive
    have := (σ.app ⟨j⟩).linear
    have := (σ.app ⟨j⟩).preservesColimits
    refine isCocontinuousLinear_of_iso (F := (σ.app ⟨j⟩).functor ⋙ G) (G := glue F j ⋙ _ ⋙ G)
      (NatIso.ofComponents (fun _ => Iso.refl _) fun u => ?_)
      ⟨inferInstance, inferInstance, inferInstance⟩
    exact (Category.comp_id _).trans
      ((congrArg G.map (glueDescend_map_glue σ u)).symm.trans (Category.id_comp _).symm)
  bijective {E G G'} hG hG' := by
    have hG := (isTested_id_iff (P := toPr D)).1 hG
    have hG' := (isTested_id_iff (P := toPr D)).1 hG'
    let φ : D ⟶ ofPr E :=
      { functor := G, additive := hG.additive, linear := hG.linear,
        preservesColimits := hG.preservesColimits }
    let ψ : D ⟶ ofPr E :=
      { functor := G', additive := hG'.additive, linear := hG'.linear,
        preservesColimits := hG'.preservesColimits }
    have key (θ : glueDescend σ ⋙ G ⟶ glueDescend σ ⋙ G') :
        ∃! η : G ⟶ G', ∀ (i : J) (X : (F.obj ⟨i⟩).carrier),
          η.app ((σ.app ⟨i⟩).functor.obj X) = θ.app ((glue F i).obj X) := by
      refine existsUnique_natTrans_of_restrictions hσ (φ := φ) (ψ := ψ)
        (fun i => { app := fun X => θ.app ((glue F i).obj X)
                    naturality := fun X Y u => ?_ }) fun {i j} f X => ?_
      · have h := θ.naturality ((glue F i).map u)
        simp only [Functor.comp_map, glueDescend_map_glue] at h
        exact h
      · have h := θ.naturality (glueArrow f X).hom
        simp only [Functor.comp_map, glueDescend_map_glueArrow] at h
        refine (cancel_epi (φ.functor.map ((natIso σ f).inv.app X))).1 ?_
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) ((G'.map_comp _ _).symm.trans
          ((congrArg G'.map ((natIso σ f).inv_hom_id_app X)).trans (G'.map_id _)))).trans ?_
        refine (Category.comp_id _).trans ?_
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine Eq.trans ?_ (congrArg (· ≫ _) ((G.map_comp _ _).trans rfl))
        exact ((congrArg (· ≫ θ.app _) ((congrArg G.map ((natIso σ f).inv_hom_id_app X)).trans
          (G.map_id _))).trans (Category.id_comp _)).symm
    refine ⟨fun η η' h => (key (Functor.whiskerLeft _ η)).unique (fun i X => rfl)
      fun i X => congr_app h.symm ((glue F i).obj X), fun θ => ?_⟩
    obtain ⟨η, hη, -⟩ := key θ
    refine ⟨η, NatTrans.ext (funext fun X => ?_)⟩
    obtain ⟨⟨j, x⟩, rfl⟩ := (Localization.Construction.objEquiv (invertedArrows F)).surjective X
    exact hη j x
  exists_factor {E H} hH := by
    have hleg (j : J) := isCocontinuousLinear_glue hH j
    let app (j : J) : F.obj ⟨j⟩ ⟶ ofPr E :=
      { functor := glue F j ⋙ H, additive := (hleg j).additive, linear := (hleg j).linear,
        preservesColimits := (hleg j).preservesColimits }
    let iso {i j : J} (f : i ⟶ j) : push F f ⋙ (app j).functor ≅ (app i).functor :=
      NatIso.ofComponents (fun x => (H.mapIso (glueArrow f x)).symm) fun {x y} u => by
        refine (cancel_mono (H.map (glueArrow f y).hom)).1 ?_
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (H.mapIso (glueArrow f y)).inv_hom_id
          ).trans ((Category.comp_id _).trans ?_))
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (((congrArg H.map (glueArrow_natural f u)).trans
          (H.map_comp _ _)).symm.trans (H.map_comp _ _)))
        exact ((H.mapIso (glueArrow f x)).inv_hom_id_assoc _).symm
    let τ : F ⟶ constPseudofunctor _ (ofPr E) := mkCocone app iso
      (fun i x => by
        refine (cancel_epi (H.map (glueArrow (𝟙 i) x).hom)).1 ?_
        exact (H.mapIso (glueArrow (𝟙 i) x)).hom_inv_id.trans ((H.map_id _).symm.trans
          ((congrArg H.map (glueArrow_id i x)).symm.trans (H.map_comp _ _))))
      fun {i j l} f g x => by
        refine (cancel_epi (H.map (glueArrow (f ≫ g) x).hom)).1 ?_
        refine (H.mapIso (glueArrow (f ≫ g) x)).hom_inv_id.trans ?_
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine Eq.trans ?_ (congrArg (· ≫ _) (((congrArg H.map (glueArrow_comp f g x)).trans
          (H.map_comp _ _)).symm.trans (H.map_comp _ _)))
        exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((H.mapIso (glueArrow g _)).hom_inv_id_assoc _)).trans
            (H.mapIso (glueArrow f x)).hom_inv_id)).symm
    obtain ⟨φ, e, he⟩ := exists_factor hσ τ
    have hnat (j : J) {x y : (F.obj ⟨j⟩).carrier} (u : x ⟶ y) :
        (glueDescend σ ⋙ φ.functor).map ((glue F j).map u) ≫ (e j).hom.app y =
          (e j).hom.app x ≫ H.map ((glue F j).map u) :=
      (congrArg (· ≫ _) (congrArg φ.functor.map (glueDescend_map_glue σ u))).trans
        ((e j).hom.naturality u)
    have harr {i j : J} (f : i ⟶ j) (x : (F.obj ⟨i⟩).carrier) :
        (glueDescend σ ⋙ φ.functor).map (glueArrow f x).hom ≫ (e j).hom.app ((push F f).obj x) =
          (e i).hom.app x ≫ H.map (glueArrow f x).hom := by
      have h := he f x
      rw [natIso_mkCocone] at h
      refine (congrArg (· ≫ _) (congrArg φ.functor.map (glueDescend_map_glueArrow σ f x))).trans ?_
      refine (cancel_mono (H.mapIso (glueArrow f x)).inv).1 ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((φ.functor.map_comp _ _).symm.trans
        ((congrArg φ.functor.map ((natIso σ f).inv_hom_id_app x)).trans (φ.functor.map_id _)))).trans
          ((Category.id_comp _).trans ?_))
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (H.mapIso (glueArrow f x)).hom_inv_id).trans (Category.comp_id _))).symm
    let t : (invertedArrows F).Q ⋙ glueDescend σ ⋙ φ.functor ⟶ (invertedArrows F).Q ⋙ H :=
      { app := fun X => (e X.base).hom.app X.fiber
        naturality := fun X Y a => natural_of_pieces (G := glueDescend σ ⋙ φ.functor) (G' := H)
          (fun j x => (e j).hom.app x) hnat harr a }
    have : ∀ X, IsIso ((Localization.Construction.natTransExtension t).app X) := fun X => by
      obtain ⟨p, rfl⟩ := (Localization.Construction.objEquiv (invertedArrows F)).surjective X
      have h : IsIso (t.app p) := ((e p.base).app p.fiber).isIso_hom
      change IsIso (Localization.Construction.NatTransExtension.app t ((invertedArrows F).Q.obj p))
      rwa [Localization.Construction.NatTransExtension.app_eq]
    have : IsIso (Localization.Construction.natTransExtension t) := NatIso.isIso_of_isIso_app _
    exact ⟨φ.functor, isTested_id_iff.2 ⟨φ.additive, φ.linear, φ.preservesColimits⟩,
      ⟨asIso (Localization.Construction.natTransExtension t)⟩⟩

/-- A finite product of bicolimit cocones is universal for the functors of several variables. -/
theorem isUniversal_pi_glueDescend {I : Type} [Finite I] [DecidableEq I] {Ji : I → Type w}
    [∀ i, SmallCategory (Ji i)]
    {Fi : ∀ i, LocallyDiscrete (Ji i) ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}
    {Di : I → PresentableLinearCategory.{w, w, w + 1} k}
    {σi : ∀ i, Fi i ⟶ constPseudofunctor _ (Di i)} (hσ : ∀ i, Canon.IsBicolimit (σi i)) :
    IsUniversal (piTests fun i => glueTests (Fi i)) (piTests fun i => idTests (toPr (Di i)))
      (Functor.pi fun i => glueDescend (σi i)) :=
  IsUniversal.pi fun i => isUniversal_glueDescend (hσ i)

end FactorizationHomology.Bridge

end
