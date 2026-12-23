import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Cocone
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.RepExtension.Extension
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.RepExtension.Families

/-!
# Bicolimits of the disc algebra over a basis

The restriction of a cocone on the disc algebra of representations to a basis of unions of discs
is a bicolimit as soon as the cocone is one: cocones on the basis extend, and modifications extend
uniquely.
-/

open CategoryTheory Limits Bicategory TopologicalSpace
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Canon Canon.PresentableLinearCategory

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {n : ℕ} {M : Type u}
  [TopologicalSpace M] (Q : DiscOpens n M → Prop)

/-- The disc algebra of representations on a family of unions of discs. -/
def repDiscPseudofunctorOn
    (hobj : ∀ U : DiscOpens n M,
      IsLocallyPresentable.{u} (AlgebraicRep (groupFunctorPi k G U.components)))
    (hmap : ∀ ⦃U V : DiscOpens n M⦄ (h : U ≤ V),
      PreservesColimitsOfSize.{u, u} (discRestrict G n M h)) :
    LocallyDiscrete {U : DiscOpens n M // Q U} ⥤ᵖ PresentableLinearCategory.{u, u, u + 1} k :=
  pseudofunctorOfIsLocallyDiscrete
    (fun U ↦
      { carrier := AlgebraicRep (groupFunctorPi k G U.as.1.components)
        isLocallyPresentable := hobj U.as.1 })
    (fun {U V} f ↦
      { functor := discRestrict G n M (U := U.as.1) (V := V.as.1) (leOfHom f.as)
        preservesColimits := hmap (U := U.as.1) (V := V.as.1) (leOfHom f.as) })
    (fun U ↦ PresentableLinearCategory.isoMk (eqToIso (discRestrict_refl G n M U.as.1)))
    (fun {U V W} f g ↦ PresentableLinearCategory.isoMk
      (eqToIso (discRestrict_trans G n M (U := U.as.1) (V := V.as.1) (W := W.as.1)
        (leOfHom f.as) (leOfHom g.as))))
    (fun f g h ↦ hom₂_ext fun X ↦ by
      simp [whiskerLeft_iso_app, whiskerRight_iso_app, associator_iso_app,
        eqToHom_map])
    (fun f ↦ hom₂_ext fun X ↦ by
      simp [whiskerRight_iso_app, leftUnitor_iso_app, eqToHom_map])
    (fun f ↦ hom₂_ext fun X ↦ by
      simp [whiskerLeft_iso_app, rightUnitor_iso_app])

variable {G Q} {E : PresentableLinearCategory.{u, u, u + 1} k}
  {hobj : ∀ U : DiscOpens n M,
    IsLocallyPresentable.{u} (AlgebraicRep (groupFunctorPi k G U.components))}
  {hmap : ∀ ⦃U V : DiscOpens n M⦄ (h : U ≤ V),
    PreservesColimitsOfSize.{u, u} (discRestrict G n M h)}

/-- A cocone on the disc algebra over a family of unions of discs as a system of functors. -/
def BasisSystem.ofCocone
    (τ : repDiscPseudofunctorOn G Q hobj hmap ⟶ constPseudofunctor _ E) :
    BasisSystem G Q E.carrier where
  app U := (τ.app ⟨U⟩).functor
  iso {U V} h := natIso τ (homOfLE (h : U ≤ V))
  iso_refl U W := by
    refine (natIso_id τ U W).trans ?_
    refine (congrArg ((τ.app ⟨U⟩).functor.map) ?_).trans
      (eqToHom_map _ (congrArg (fun L => Functor.obj L W) (discRestrict_refl G n M U.1)))
    exact eqToHom_app (discRestrict_refl G n M U.1) W
  iso_trans {U V V'} h h' W := by
    refine (natIso_comp τ (homOfLE (h : U ≤ V)) (homOfLE (h' : V ≤ V')) W).trans ?_
    refine congrArg (· ≫ _) ?_
    refine (congrArg ((τ.app ⟨V'⟩).functor.map) ?_).trans
      (eqToHom_map _ (congrArg (fun L => Functor.obj L W) (discRestrict_trans G n M h h')))
    exact eqToHom_app (discRestrict_trans G n M h h') W

/-- The restriction of a cocone on the disc algebra to a family of unions of discs. -/
def restrictCocone (σ : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ E) :
    repDiscPseudofunctorOn G Q hobj hmap ⟶ constPseudofunctor _ E :=
  mkCocone (fun U => σ.app ⟨U.1⟩) (fun f => coconeIso σ (leOfHom f : _ ≤ _))
    (fun U W => ((DiscSystem.ofCocone σ).iso_refl U.1 W).trans
      (((congrArg _ (eqToHom_app (discRestrict_refl G n M U.1) W)).trans (eqToHom_map _ _))).symm)
    (fun {U V V'} f g W =>
      ((DiscSystem.ofCocone σ).iso_trans (U := U.1) (V := V.1) (V' := V'.1)
        (leOfHom f) (leOfHom g) W).trans (congrArg (· ≫ _)
        ((congrArg _ (eqToHom_app (discRestrict_trans G n M (U := U.1) (V := V.1) (W := V'.1)
          (leOfHom f) (leOfHom g)) W)).trans (eqToHom_map _ _)).symm))

/-- The restriction of a cocone has its isomorphisms. -/
theorem natIso_restrictCocone (σ : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ E)
    {U V : {U : DiscOpens n M // Q U}} (f : U ⟶ V)
    (W : ((repDiscPseudofunctorOn G Q hobj hmap).obj ⟨U⟩).carrier) :
    (natIso (restrictCocone (Q := Q) σ) f).hom.app W =
      (coconeIso σ (leOfHom f : U.1 ≤ V.1)).hom.app W :=
  (natIso_app (restrictCocone (Q := Q) σ) f W).trans (Category.comp_id _)

/-- The restriction of a cocone composed with a morphism out of its apex has the isomorphisms of
the composite. -/
theorem natIso_restrictCocone_postcomp {D : PresentableLinearCategory.{u, u, u + 1} k}
    (σ : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ D) (φ : D ⟶ E)
    {U V : {U : DiscOpens n M // Q U}} (f : U ⟶ V)
    (W : ((repDiscPseudofunctorOn G Q hobj hmap).obj ⟨U⟩).carrier) :
    (natIso (restrictCocone (Q := Q) σ ≫ constPseudofunctorMap φ) f).hom.app W =
      (coconeIso (σ ≫ constPseudofunctorMap φ) (leOfHom f : U.1 ≤ V.1)).hom.app W :=
  (natIso_postcomp _ φ f W).trans ((congrArg φ.functor.map (natIso_restrictCocone σ f W)).trans
    (coconeIso_postcomp σ φ (leOfHom f : U.1 ≤ V.1) W).symm)

/-- Two squares compose when one of them is read backwards along isomorphisms. -/
theorem iso_comp_square {C : Type*} [Category C] {A A' B B' X Y : C} {a : A ⟶ B} {b : B ⟶ B'}
    {f : A ⟶ A'} {g : A' ⟶ B'} {s : X ⟶ Y} (i : X ≅ B) (j : Y ≅ B') (h₁ : a ≫ b = f ≫ g)
    (h₂ : i.hom ≫ b = s ≫ j.hom) : (a ≫ i.inv) ≫ s = f ≫ g ≫ j.inv := by
  rw [Category.assoc, ← reassoc_of% h₁, show i.inv ≫ s = b ≫ j.inv by
    rw [Iso.inv_comp_eq, reassoc_of% h₂, Iso.hom_inv_id, Category.comp_id]]

/-- A bicolimit of the disc algebra of representations restricts to a bicolimit over every basis
of unions of discs. -/
theorem isBicolimit_restrictCocone (hQ : IsFiniteSubsetBasis Q)
    {D : PresentableLinearCategory.{u, u, u + 1} k}
    {σ : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ D} (hσ : IsBicolimit σ) :
    IsBicolimit (restrictCocone (Q := Q) σ) := by
  intro E
  have := hσ E
  let P := coconePostcomp σ E
  have : (coconePostcomp (restrictCocone (Q := Q) σ) E).Faithful := by
    refine ⟨fun {φ φ' η η'} h => P.map_injective ?_⟩
    refine Pseudofunctor.StrongTrans.homCategory.ext fun U => hom₂_ext fun W => ?_
    refine congrArg (fun z => NatTrans.app z W) (compatible_ext hQ
      (T := DiscSystem.ofCocone (σ ≫ constPseudofunctorMap φ))
      (T' := DiscSystem.ofCocone (σ ≫ constPseudofunctorMap φ'))
      (m := fun U => ((P.map η).as.app ⟨U⟩).iso.hom)
      (m' := fun U => ((P.map η').as.app ⟨U⟩).iso.hom)
      (fun U V h W => modification_app_comm (P.map η) h W)
      (fun U V h W => modification_app_comm (P.map η') h W) ?_ U.as)
    exact fun V hV => congrArg (fun z => (z.as.app ⟨⟨V, hV⟩⟩).iso.hom) h
  have : (coconePostcomp (restrictCocone (Q := Q) σ) E).Full := by
    refine ⟨fun {φ φ'} m' => ?_⟩
    let T := DiscSystem.ofCocone (σ ≫ constPseudofunctorMap φ)
    let T' := DiscSystem.ofCocone (σ ≫ constPseudofunctorMap φ')
    let m : ∀ U : {U : DiscOpens n M // Q U}, T.app U.1 ⟶ T'.app U.1 :=
      fun U => (m'.as.app ⟨U⟩).iso.hom
    have hm : CompatibleOn m := fun U V h W => by
      refine (congrArg (_ ≫ ·)
        (natIso_restrictCocone_postcomp σ φ' (homOfLE (h : U ≤ V)) W).symm).trans ?_
      refine (modification_natIso m' (homOfLE (h : U ≤ V)) W).trans ?_
      exact congrArg (· ≫ _) (natIso_restrictCocone_postcomp σ φ (homOfLE (h : U ≤ V)) W)
    have hi := CompatibleOn.isIso_extend hm hQ fun U => (m'.as.app ⟨U⟩).iso.isIso_hom
    let e : σ ≫ constPseudofunctorMap φ ≅ σ ≫ constPseudofunctorMap φ' :=
      coconeIsoMk (fun U => @asIso _ _ _ _ _ (hi U)) fun U V h W =>
        CompatibleOn.compatible_extend hm hQ h W
    obtain ⟨η, hη⟩ := P.map_surjective e.hom
    refine ⟨η, Pseudofunctor.StrongTrans.homCategory.ext fun U => hom₂_ext fun W => ?_⟩
    refine (congrArg (fun z => (z.as.app ⟨U.as.1⟩).iso.hom.app W) hη).trans ?_
    exact congrArg (fun z => NatTrans.app z W) (CompatibleOn.extend_eq hm hQ U.as)
  have : (coconePostcomp (restrictCocone (Q := Q) σ) E).EssSurj := by
    refine ⟨fun τ => ?_⟩
    let S := BasisSystem.ofCocone τ
    have : ∀ U, (S.app U).Additive := fun U => (τ.app ⟨U⟩).additive
    have : ∀ U, (S.app U).Linear k := fun U => (τ.app ⟨U⟩).linear
    have : ∀ U, PreservesColimitsOfSize.{u, u} (S.app U) :=
      fun U => (τ.app ⟨U⟩).preservesColimits
    have := S.additive_extend hQ
    have := S.linear_extend hQ (k := k)
    have := S.preservesColimits_extend hQ
    let φ := P.objPreimage ((S.extend hQ).toCocone (hobj := hobj) (hmap := hmap))
    let e : σ ≫ constPseudofunctorMap φ ≅ (S.extend hQ).toCocone :=
      P.objObjPreimageIso ((S.extend hQ).toCocone (hobj := hobj) (hmap := hmap))
    let c : ∀ U : DiscOpens n M, (σ.app ⟨U⟩).functor ⋙ φ.functor ≅ (S.extend hQ).app U :=
      fun U => (e.hom.as.app ⟨U⟩).iso
    refine ⟨φ, ⟨coconeIsoOfComponents (fun U => (c U.1 ≪≫ (S.extendIso hQ U).symm : _))
      fun {U V} f W => ?_⟩⟩
    have h : U.1 ≤ V.1 := leOfHom f
    have h₁ : (c V.1).hom.app ((discRestrict G n M h).obj W) ≫
        ((S.extend hQ).iso h).hom.app W =
          (natIso (restrictCocone (Q := Q) σ ≫ constPseudofunctorMap φ) f).hom.app W ≫
            (c U.1).hom.app W := by
      refine Eq.trans ?_ (congrArg (· ≫ _) (natIso_restrictCocone_postcomp σ φ f W)).symm
      refine (congrArg (_ ≫ ·)
        (DiscSystem.coconeIso_toCocone (hobj := hobj) (hmap := hmap) (S.extend hQ) h W).symm).trans ?_
      exact modification_app_comm e.hom h W
    show ((c V.1).hom.app _ ≫ (S.extendIso hQ V).inv.app _) ≫ (S.iso h).hom.app W =
      _ ≫ (c U.1).hom.app W ≫ (S.extendIso hQ U).inv.app W
    exact iso_comp_square ((S.extendIso hQ V).app _) ((S.extendIso hQ U).app W) h₁
      (S.extendIso_comm hQ h W)
  exact Functor.IsEquivalence.mk

end FactorizationHomology.Bridge

end
