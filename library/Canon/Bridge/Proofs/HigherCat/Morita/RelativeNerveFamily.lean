import Canon.Bridge.Proofs.HigherCat.Morita.PredicateFamily
import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Lemmas.HigherCat.AlgDeltaUnique
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterValue
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ValueProduct

/-!
# Families of relative nerves and their spaces of composite algebras

For a family of diagrams of quasicategories on `(Δ^op)^n` along whose maps stably composite
algebras stay stably composite, the relative nerves and the maps given by stably composite
sections form a family of uple spaces of algebras with a property, which is naturally isomorphic
to the space of composite algebras of the family.

## Main definitions and results

* `HigherCat.Bridge.diagramFamily`: the relative nerves of a family of diagrams.
* `HigherCat.Bridge.isStableAlg_comp_map`: stably composite sections stay so along the maps.
* `HigherCat.Bridge.exists_moritaSpace_iso_predFamily`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open scoped SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open Canon (NerveSection MultiSimplex relativeNerve moritaSpace HasStableFamilies
  levelProjection IsStablyCompositeLevel)

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I] {F G : I ⥤ SSet.{u}} {X : SSet.{0}} {p : X ⟶ nerve I}

/-- The map of a pushed forward section is the composite with the map of relative nerves. -/
theorem sectionEquiv_comp_mapNat (s : NerveSection p F) (α : F ⟶ G) :
    (sectionEquiv s).1 ≫ mapNat α = (sectionEquiv (s.push α)).1 :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    show (mapNat α).app m (ofSectionApp s x.down) = ofSectionApp (s.push α) x.down from
    Simplex.ext rfl (heq_of_eq (funext fun j =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (α.naturality (eqToHom (NerveSection.right_chain_map p (initialSegment j).op x.down))) _)
        (s.app (X.map (initialSegment j).op x.down)))))

end Canon.RelativeNerve

namespace HigherCat.Bridge

variable {n : ℕ}

/-- The map of relative nerves of a map of diagrams is over the base. -/
theorem mapNat_diagramBase {F G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (α : F ⟶ G) :
    Canon.RelativeNerve.mapNat α ≫ diagramBase G = diagramBase F :=
  rfl

/-- Every shape consists of the first indices of one with the last index `[0]`. -/
theorem exists_firstIndices_eq (I : MultiSimplex n) :
    ∃ v : MultiSimplex (n + 1), (MultiSimplex.firstIndices n).obj v = I :=
  ⟨(MultiSimplex.snocZero n).obj I,
    funext fun j => MultiSimplex.snocZero_obj_castSucc I j⟩

variable {J : Type} [SmallCategory J] (F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u})

/-- The relative nerves of a family of diagrams. -/
def diagramFamily : J ⥤ SSet.{u} where
  obj j := relativeNerve (F.obj j)
  map f := Canon.RelativeNerve.mapNat (F.map f)
  map_id j := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    show (Canon.RelativeNerve.mapNat (F.map (𝟙 j))).app m s = s from
    Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i =>
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (F.map_id j) (s.base.obj i)) _) (s.fibre i)))
  map_comp f g := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    show (Canon.RelativeNerve.mapNat (F.map (f ≫ g))).app m s =
      (Canon.RelativeNerve.mapNat (F.map g)).app m
        ((Canon.RelativeNerve.mapNat (F.map f)).app m s) from
    Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i =>
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (F.map_comp f g) (s.base.obj i)) _) (s.fibre i)))

variable (hF : ∀ j c, SSet.Quasicategory ((F.obj j).obj c))
  (hst : ∀ j, HasStableFamilies F j)

include hF hst in
/-- Stably composite sections stay so along the maps of a stable family. -/
theorem isStableAlg_comp_map {j j' : J} (f : j ⟶ j') (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ relativeNerve (F.obj j))
    (_ : M ≫ diagramBase (F.obj j) = NDelta.overProj.{u} I) (hM : IsStableAlg (F.obj j) I M) :
    IsStableAlg (F.obj j') I (M ≫ (diagramFamily F).map f) := by
  obtain ⟨s, hs, rfl⟩ := hM
  refine ⟨s.push (F.map f), ?_, ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (Canon.RelativeNerve.sectionEquiv_comp_mapNat s (F.map f)))).symm⟩
  obtain ⟨v, rfl⟩ := exists_firstIndices_eq (I : MultiSimplex n)
  let q : SimplexCategory := ⦋0⦌
  let t : NerveSection (Canon.moritaProjection v q) (F.obj j) := s.pullback (fst _ _)
  let k := (MultiSimplex.firstIndices n).obj v
  have : SSet.KanComplex (SSet.stdSimplex.{u}.obj ⦋0⦌) :=
    have : IsIso (Limits.terminal.from (SSet.stdSimplex.{u}.obj ⦋0⦌)) :=
      Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ Limits.terminalIsTerminal _
    (HomotopicalAlgebra.isFibrant_iff _).2 inferInstance
  let T := t.pullback (Canon.toMoritaDomain v q)
  have hT : NerveSection.IsFamily (p := levelProjection k (v (Fin.last n)))
      IsStablyCompositeLevel T := by
    refine ⟨fun r i => ?_, fun e ⟨⟨a, i⟩, ha⟩ => ?_⟩
    · exact hs
    · exact isEquivalenceEdge_app_of_factor (hF j)
        (fst _ _ ≫ (overChainIso k).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1)
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))))
        (𝟙 (SSet.stdSimplex.{u}.obj ⦋0⦌)) T
        ((congrArg ((paramChainIso k (v (Fin.last n)) q).hom ≫ ·)
          ((congrArg (fun σ => σ) (Canon.RelativeNerve.uliftMap_sectionEquiv s
            (fst _ _ ≫ fst _ _)).symm))).trans
          (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
        e a i ha
  have ht := ((hst j t ((Canon.isMoritaFamily_iff_isFamily t).2 hT)).transport f
    (𝟙 v) (𝟙 q)).toConst
  have h := ((Canon.isMoritaFamily_iff_isFamily _).1 ht).1
    (SSet.stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine (congrArg NerveSection.IsStablyComposite (NerveSection.ext (funext fun m =>
    funext fun x => eq_of_heq ?_))).mp h
  exact NerveSection.app_congr_heq (s.push (F.map f))
    (show (x ⋙ (Over.map (𝟙 k)).op : ComposableArrows _ _) = x by rw [Over.mapId_eq]; rfl)

/-- The simplices of composite algebras of a family, as chains of maps into relative nerves. -/
noncomputable def moritaSpaceIncl :
    (Functor.curry.obj (moritaSpace F) : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) ⟶
      diagramFamily F ⋙ algAmbient n where
  app j :=
    { app := fun K =>
        { app := fun q => ↾fun s => sectionSimplex (F := F.obj j)
            (I := (initFunctor n).obj K.unop) (b := K.unop (Fin.last n))
            (s.1.pullback (Canon.toMoritaDomain K.unop q.unop))
          naturality := fun q q' a => ConcreteCategory.hom_ext _ _ fun s => by
            refine Eq.trans (congrArg sectionSimplex ?_) (map_sectionSimplex _ a.unop).symm
            refine NerveSection.ext (funext fun m => funext fun x => eq_of_heq ?_)
            refine (heq_of_eq (congrArg (fun φ => (((s.1.transport φ (𝟙 _) a.unop).app
              ((Canon.toMoritaDomain K.unop q'.unop).app m x)))) (F.map_id j))).trans ?_
            exact NerveSection.app_congr_heq s.1 (Prod.ext
              (show (x.1.1 ⋙ (Over.map (𝟙 _)).op : ComposableArrows _ _) = x.1.1 by
                rw [Over.mapId_eq]; rfl)
              (Prod.ext (SSet.stdSimplex.objEquiv.injective
                (Category.comp_id (SSet.stdSimplex.objEquiv x.1.2))) rfl)) }
      naturality := fun K K' g => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun s => by
        refine Eq.trans (congrArg sectionSimplex ?_)
          (restrict_sectionSimplex (s.1.pullback (Canon.toMoritaDomain K.unop q.unop))
            ((Canon.MultiSimplex.firstIndices n).map g.unop) (g.unop (Fin.last n))).symm
        refine NerveSection.ext (funext fun m => funext fun x => eq_of_heq ?_)
        refine (heq_of_eq (congrArg (fun φ => (((s.1.transport φ g.unop (𝟙 _)).app
          ((Canon.toMoritaDomain K'.unop q.unop).app m x)))) (F.map_id j))).trans ?_
        exact NerveSection.app_congr_heq s.1 (Prod.ext rfl (Prod.ext rfl
          (SSet.stdSimplex.objEquiv.injective
            (Category.comp_id (SSet.stdSimplex.objEquiv x.2))))) }
  naturality j j' f := NatTrans.ext (funext fun K => SSet.hom_ext fun q =>
    ConcreteCategory.hom_ext _ _ fun s => by
      let t := s.1.pullback (Canon.toMoritaDomain K.unop q.unop)
      have e : sectionSimplex (F := F.obj j') (I := (initFunctor n).obj K.unop)
          (b := K.unop (Fin.last n)) (t.push (F.map f)) =
          (((algAmbient n).map ((diagramFamily F).map f)).app K).app q (sectionSimplex t) :=
        (congrArg (fun σ => SSet.yonedaEquiv (MonoidalClosed.curry (MonoidalClosed.curry σ)))
          ((congrArg (_ ≫ ·) (Canon.RelativeNerve.sectionEquiv_comp_mapNat t (F.map f)).symm).trans
            (Category.assoc _ _ _).symm)).trans
          ((congrArg (fun σ => SSet.yonedaEquiv (MonoidalClosed.curry σ))
            (MonoidalClosed.curry_natural_right _ _)).trans
            ((congrArg SSet.yonedaEquiv (MonoidalClosed.curry_natural_right _ _)).trans
              (SSet.yonedaEquiv_comp _ _)))
      refine Eq.trans (congrArg sectionSimplex ?_) e
      refine NerveSection.ext (funext fun m => funext fun x => eq_of_heq ?_)
      exact NerveSection.app_congr_heq (s.1.push (F.map f)) (Prod.ext
        (show (x.1.1 ⋙ (Over.map (𝟙 _)).op : ComposableArrows _ _) = x.1.1 by
          rw [Over.mapId_eq]; rfl)
        (Prod.ext (SSet.stdSimplex.objEquiv.injective
          (Category.comp_id (SSet.stdSimplex.objEquiv x.1.2)))
          (SSet.stdSimplex.objEquiv.injective
            (Category.comp_id (SSet.stdSimplex.objEquiv x.2))))))

include hF hst in
/-- The levels of the embedding are injective with the images of the chains of algebras given by
stably composite sections. -/
theorem mono_and_range_moritaSpaceIncl (j : J) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    Mono (((moritaSpaceIncl F).app j).app K) ∧
      SSet.Subcomplex.range (((moritaSpaceIncl F).app j).app K) =
        SSet.Subcomplex.range
          (predIncl (diagramBase (F.obj j)) (IsStableAlg (F.obj j)) K.unop) := by
  refine ⟨@NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun q => (mono_iff_injective _).2
    fun s s' h => Subtype.ext ?_, ?_⟩
  · have h' := sectionSimplex_injective h
    exact congrArg (fun t : NerveSection _ _ => t.pullback
      (Canon.ofMoritaDomain K.unop q.unop)) h'
  · have := le_antisymm
      (range_familyToLevel_le_range_predIncl (hF j) K.unop)
      (range_predIncl_le_range_familyToLevel (hF j) K.unop)
    refine (le_antisymm ?_ ?_).trans this
    · rintro ⟨q⟩ _ ⟨s, rfl⟩
      exact ⟨⟨s.1.pullback (Canon.toMoritaDomain K.unop q),
        (Canon.isMoritaFamily_iff_isFamily s.1).1 s.2.toConst⟩, rfl⟩
    · rintro ⟨q⟩ _ ⟨t, rfl⟩
      exact ⟨⟨t.1.pullback (Canon.ofMoritaDomain K.unop q),
        hst j _ ((Canon.isMoritaFamily_iff_isFamily _).2 t.2)⟩, rfl⟩

/-- The space of composite algebras of a stable family is naturally the family of uple spaces of
maps into the relative nerves given by stably composite sections, compatibly with the chains. -/
theorem exists_moritaSpace_iso_predFamily :
    ∃ e : (Functor.curry.obj (moritaSpace F) : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) ≅
        predFamily (X := diagramFamily F) (fun f => mapNat_diagramBase (F.map f))
          (fun j => predStable_isStableAlg (F.obj j)) (isStableAlg_comp_map F hF hst),
      e.hom ≫ predFamilyIncl (X := diagramFamily F) (fun f => mapNat_diagramBase (F.map f))
          (fun j => predStable_isStableAlg (F.obj j)) (isStableAlg_comp_map F hF hst) =
        moritaSpaceIncl F :=
  exists_natIso_of_range_eq _ _ (fun j K => (mono_and_range_moritaSpaceIncl F hF hst j K).1)
    (fun j K => inferInstanceAs (Mono (predIncl (diagramBase (F.obj j)) _ K.unop)))
    fun j K => (mono_and_range_moritaSpaceIncl F hF hst j K).2

end HigherCat.Bridge
