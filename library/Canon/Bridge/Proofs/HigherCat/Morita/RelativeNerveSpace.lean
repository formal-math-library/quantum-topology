import Canon.Bridge.Proofs.HigherCat.Morita.DiagramBase
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Lemmas.HigherCat.AlgUpleTruthValues
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.LevelInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Quasicategory

/-!
# Composite algebras in a relative nerve

For a diagram of quasicategories on `(Δ^op)^n` the relative nerve lies over `N((Δⁿ)ᵒᵖ)`.  A
section over the maps into `I` times two simplices is a chain of simplices of maps over the base
into the relative nerve, so the spaces of families of stably composite sections are the levels
of an uple space of algebras with a property.  For an `E_n`-monoidal quasicategory this uple
space is the space of composite algebras of the other part of the library.

## Main definitions and results

* `HigherCat.Bridge.IsStableAlg`: the maps over the base given by stably composite sections.
* `HigherCat.Bridge.nonempty_moritaUple_iso_predUple`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open Canon (NerveSection levelProjection IsStablyCompositeLevel MultiSimplex relativeNerve)

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I] {F : I ⥤ SSet.{u}} {X X' : SSet.{0}} {p : X ⟶ nerve I}

/-- The map of a restricted section is the composite with the restriction. -/
theorem uliftMap_sectionEquiv (s : NerveSection p F) (φ : X' ⟶ X) :
    SSet.uliftFunctor.{u, 0}.map φ ≫ (sectionEquiv s).1 = (sectionEquiv (s.pullback φ)).1 :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    show ofSectionApp s (φ.app m x.down) = ofSectionApp (s.pullback φ) x.down from
    Simplex.ext rfl (heq_of_eq (funext fun j =>
      transport_app s (NatTrans.naturality_apply φ (initialSegment j).op x.down).symm
        (NerveSection.right_chain_map p _ (φ.app m x.down))
        (NerveSection.right_chain_map (φ ≫ p) _ x.down)))

/-- An edge in the value at an object stays an equivalence when that object is renamed. -/
theorem isEquivalenceEdge_lastValue (t : Simplex F 1) {c c' : I}
    (h : t.base.obj (Fin.last 1) = c) (h' : t.base.obj (Fin.last 1) = c')
    (ht : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (lastValue t h))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (lastValue t h')) := by
  subst c c'
  exact ht

end Canon.RelativeNerve

namespace InfinityCat

/-- A map out of a Kan complex into the image of an injective map takes values in the image of
the core. -/
theorem range_le_range_core_ι_comp {X Y Z : SSet.{u}} [SSet.KanComplex X] (ι : Y ⟶ Z) [Mono ι]
    (f : X ⟶ Z) (h : SSet.Subcomplex.range f ≤ SSet.Subcomplex.range ι) :
    SSet.Subcomplex.range f ≤ SSet.Subcomplex.range ((core Y).ι ≫ ι) := by
  let g := SSet.Subcomplex.lift f h ≫ inv (SSet.Subcomplex.toRange ι)
  have hg : g ≫ ι = f := by
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (by rw [IsIso.inv_comp_eq]; rfl :
      inv (SSet.Subcomplex.toRange ι) ≫ ι = (SSet.Subcomplex.range ι).ι)).trans
        (SSet.Subcomplex.lift_ι _ _)
  rintro Δ _ ⟨t, rfl⟩
  exact ⟨⟨g.app Δ t, range_le_core_of_kanComplex g Δ ⟨t, rfl⟩⟩,
    ConcreteCategory.congr_hom (NatTrans.congr_app hg Δ) t⟩

end InfinityCat

namespace HigherCat.Bridge

variable {n : ℕ}

/-- Restricting the simplex of a map restricts the map. -/
theorem map_yonedaEquiv {X : SSet.{u}} {a b : SimplexCategory} (θ : a ⟶ b)
    (G : SSet.stdSimplex.obj b ⟶ X) :
    X.map θ.op (SSet.yonedaEquiv G) = SSet.yonedaEquiv (SSet.stdSimplex.map θ ≫ G) :=
  ((NatTrans.naturality_apply G θ.op _).symm.trans (congrArg (G.app (op a))
    (show (SSet.stdSimplex.obj b).map θ.op (SSet.stdSimplex.objEquiv.symm (𝟙 b)) =
        SSet.yonedaEquiv (SSet.stdSimplex.map θ) from
      SSet.stdSimplex.objEquiv.injective
        ((Category.comp_id θ).trans (Category.id_comp θ).symm)))).trans
    (SSet.yonedaEquiv_comp (SSet.stdSimplex.map θ) G).symm

section Shapes

variable (I : Fin n → SimplexCategory) (b q : SimplexCategory)

/-- The chains of maps into `I` with two parameters in the two universes. -/
def paramChainIso : NDelta.over.{u} I ⊗ (SSet.stdSimplex.{u}.obj b ⊗ SSet.stdSimplex.{u}.obj q) ≅
    SSet.uliftFunctor.{u, 0}.obj ((nerve (Over (I : MultiSimplex n))ᵒᵖ ⊗
      SSet.stdSimplex.{0}.obj b) ⊗ SSet.stdSimplex.{0}.obj q) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ⟨((x.1 ⋙ (overDown I).op,
        SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.2.1)),
        SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.2.2))⟩
      invFun := fun y => (y.down.1.1 ⋙ (overUp I).op,
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y.down.1.2),
          SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y.down.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

end Shapes

section Sections

variable {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {I : Fin n → SimplexCategory} {b q : SimplexCategory}

/-- The map given by a section over the maps into `I` with two parameters. -/
noncomputable def sectionMap
    (t : NerveSection (fst _ (SSet.stdSimplex.{0}.obj q) ≫ levelProjection I b) F) :
    NDelta.over.{u} I ⊗ (SSet.stdSimplex.{u}.obj b ⊗ SSet.stdSimplex.{u}.obj q) ⟶
      relativeNerve F :=
  (paramChainIso I b q).hom ≫ (Canon.RelativeNerve.sectionEquiv t).1

theorem sectionMap_diagramBase
    (t : NerveSection (fst _ (SSet.stdSimplex.{0}.obj q) ≫ levelProjection I b) F) :
    sectionMap t ≫ diagramBase F = fst _ _ ≫ NDelta.overProj.{u} I :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

theorem sectionMap_injective :
    Function.Injective (sectionMap (F := F) (I := I) (b := b) (q := q)) :=
  fun _ _ h => Canon.RelativeNerve.sectionEquiv.injective (Subtype.ext ((cancel_epi _).1 h))

/-- A map over the base with two parameters comes from a section. -/
theorem exists_sectionMap_eq
    (σ : NDelta.over.{u} I ⊗ (SSet.stdSimplex.{u}.obj b ⊗ SSet.stdSimplex.{u}.obj q) ⟶
      relativeNerve F) (hσ : σ ≫ diagramBase F = fst _ _ ≫ NDelta.overProj.{u} I) :
    ∃ t : NerveSection (fst _ (SSet.stdSimplex.{0}.obj q) ≫ levelProjection I b) F,
      sectionMap t = σ := by
  refine ⟨Canon.RelativeNerve.sectionEquiv.symm ⟨(paramChainIso I b q).inv ≫ σ, fun m x => ?_⟩, ?_⟩
  · exact congrArg (fun y : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len => y ⋙ (downFunctor n).op)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ m) ((paramChainIso I b q).inv.app m x))
  · rw [sectionMap, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

/-- Moving the parameters and the shape of a section moves its map. -/
theorem sectionMap_pullback {I' : Fin n → SimplexCategory} {b' : SimplexCategory}
    (t : NerveSection (fst _ (SSet.stdSimplex.{0}.obj q) ≫ levelProjection I b) F)
    (h : I' ⟶ I) (η : b' ⟶ b) :
    ((NDelta.overFunctor.{u} n).map h ⊗ₘ
        (SSet.stdSimplex.{u}.map η ▷ SSet.stdSimplex.{u}.obj q)) ≫ sectionMap t =
      sectionMap (I := I') (b := b')
        (NerveSection.restrictBase t (Canon.levelBaseMap h η)) := by
  show _ ≫ (paramChainIso I b q).hom ≫ _ = (paramChainIso I' b' q).hom ≫ _
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans
    ((Category.assoc _ _ _).trans (congrArg ((paramChainIso I' b' q).hom ≫ ·)
      (Canon.RelativeNerve.uliftMap_sectionEquiv t _)))
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Moving the last parameter of a section moves its map. -/
theorem sectionMap_along {q' : SimplexCategory}
    (t : NerveSection (fst _ (SSet.stdSimplex.{0}.obj q) ≫ levelProjection I b) F) (θ : q' ⟶ q) :
    NDelta.over.{u} I ◁ (SSet.stdSimplex.{u}.obj b ◁ SSet.stdSimplex.{u}.map θ) ≫ sectionMap t =
      sectionMap (I := I) (b := b) (t.along (SSet.stdSimplex.{0}.map θ)) := by
  show _ ≫ (paramChainIso I b q).hom ≫ _ = (paramChainIso I b q').hom ≫ _
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans
    ((Category.assoc _ _ _).trans (congrArg ((paramChainIso I b q').hom ≫ ·)
      (Canon.RelativeNerve.uliftMap_sectionEquiv t _)))
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The simplex of maps given by a section. -/
noncomputable def sectionSimplex
    (t : NerveSection (fst _ (SSet.stdSimplex.{0}.obj q) ≫ levelProjection I b) F) :
    ((ihom (SSet.stdSimplex.{u}.obj b)).obj
      ((ihom (NDelta.over.{u} I)).obj (relativeNerve F))).obj (op q) :=
  SSet.yonedaEquiv (MonoidalClosed.curry (MonoidalClosed.curry (sectionMap t)))

theorem sectionSimplex_injective :
    Function.Injective (sectionSimplex (F := F) (I := I) (b := b) (q := q)) := fun _ _ h =>
  sectionMap_injective (MonoidalClosed.curry_injective
    (MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective h)))

/-- Restricting the simplex of a section along a map of its parameter. -/
theorem map_sectionSimplex {q' : SimplexCategory}
    (t : NerveSection (fst _ (SSet.stdSimplex.{0}.obj q) ≫ levelProjection I b) F) (θ : q' ⟶ q) :
    ((ihom (SSet.stdSimplex.{u}.obj b)).obj
        ((ihom (NDelta.over.{u} I)).obj (relativeNerve F))).map θ.op (sectionSimplex t) =
      sectionSimplex (I := I) (b := b) (t.along (SSet.stdSimplex.{0}.map θ)) := by
  rw [sectionSimplex, map_yonedaEquiv]
  refine congrArg SSet.yonedaEquiv ((MonoidalClosed.curry_natural_left _ _).symm.trans
    (congrArg MonoidalClosed.curry ((MonoidalClosed.curry_natural_left _ _).symm.trans
      (congrArg MonoidalClosed.curry (sectionMap_along t θ)))))

/-- Restricting the simplex of a section along maps of the shape and the first parameter. -/
theorem restrict_sectionSimplex {I' : Fin n → SimplexCategory} {b' : SimplexCategory}
    (t : NerveSection (fst _ (SSet.stdSimplex.{0}.obj q) ≫ levelProjection I b) F)
    (h : I' ⟶ I) (η : b' ⟶ b) :
    ((ihom (SSet.stdSimplex.{u}.obj b)).map
        ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map h)).app (relativeNerve F)) ≫
      (MonoidalClosed.pre (SSet.stdSimplex.{u}.map η)).app _).app _ (sectionSimplex t) =
      sectionSimplex (I := I') (b := b')
        (NerveSection.restrictBase t (Canon.levelBaseMap h η)) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (MonoidalClosed.curry_natural_right _ _).symm).trans
    ((MonoidalClosed.curry_pre_app _ _).trans (congrArg MonoidalClosed.curry ?_)))
  refine (congrArg (_ ▷ _ ≫ ·) (MonoidalClosed.curry_pre_app _ _)).trans ?_
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans
    (congrArg MonoidalClosed.curry ((Category.assoc _ _ _).symm.trans
      (Eq.trans ?_ (sectionMap_pullback t h η))))
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end Sections

/-! ### Stably composite sections -/

variable (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u})

/-- The maps into the relative nerve given by stably composite sections over the maps into
`I`. -/
def IsStableAlg (I : Fin n → SimplexCategory) (M : NDelta.over.{u} I ⟶ relativeNerve F) : Prop :=
  ∃ s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op) F,
    s.IsStablyComposite ∧ (overChainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1 = M

/-- Stably composite sections restrict to stably composite ones. -/
theorem predStable_isStableAlg : PredStable (diagramBase F) (IsStableAlg F) := by
  rintro I J f M - ⟨s, hs, rfl⟩
  refine ⟨_, hs.pullback f, ((congrArg ((overChainIso I).hom ≫ ·)
    (Canon.RelativeNerve.uliftMap_sectionEquiv s (nerveMap (Over.map f).op)).symm).trans
      ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))))⟩
  exact congrArg (· ≫ _) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

variable {F} {I : Fin n → SimplexCategory} {b q : SimplexCategory}

/-- At a vertex of the parameters the map of a section is that of the section there. -/
theorem lift_const_sectionMap
    (t : NerveSection (fst _ (SSet.stdSimplex.{0}.obj q) ≫ levelProjection I b) F)
    (z : (SSet.stdSimplex.{u}.obj b ⊗ SSet.stdSimplex.{u}.obj q : SSet.{u}) _⦋0⦌) :
    lift (𝟙 (NDelta.over.{u} I)) (SSet.const z) ≫ sectionMap t =
      (overChainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv
        (NerveSection.atParam (p := nerveMap (Over.forget (I : MultiSimplex n)).op)
          (t.atParam (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2)))
          (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.1)))).1 := by
  refine (((congrArg ((overChainIso I).hom ≫ ·)
    ((congrArg (_ ≫ ·) (Canon.RelativeNerve.uliftMap_sectionEquiv t _)).trans
      (Canon.RelativeNerve.uliftMap_sectionEquiv _ _))).symm).trans ?_).symm
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _)))
  exact congrArg (· ≫ _) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The simplices of families of stably composite levels. -/
noncomputable def familyToLevel (I : Fin n → SimplexCategory) (b : SimplexCategory) :
    NerveSection.familySpace (levelProjection I b) F IsStablyCompositeLevel ⟶
      (ihom (SSet.stdSimplex.{u}.obj b)).obj
        ((ihom (NDelta.over.{u} I)).obj (relativeNerve F)) where
  app _ := ↾fun t => sectionSimplex t.1
  naturality _ _ a := ConcreteCategory.hom_ext _ _ fun t => (map_sectionSimplex t.1 a.unop).symm

instance mono_familyToLevel (I : Fin n → SimplexCategory) (b : SimplexCategory) :
    Mono (familyToLevel (F := F) I b) :=
  @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun _ => (mono_iff_injective _).2 fun _ _ h =>
    Subtype.ext (sectionSimplex_injective h)

/-- The families of stably composite levels give chains of algebras with the property. -/
theorem range_familyToLevel_le (I : Fin n → SimplexCategory) (b : SimplexCategory) :
    SSet.Subcomplex.range (familyToLevel (F := F) I b) ≤ SSet.Subcomplex.range
      ((ihom (SSet.stdSimplex.{u}.obj b)).map
        (predAlg (diagramBase F) (IsStableAlg F) I).ι) := by
  rintro ⟨q⟩ _ ⟨t, rfl⟩
  have hle : SSet.Subcomplex.range (MonoidalClosed.curry (sectionMap t.1)) ≤
      predAlg (diagramBase F) (IsStableAlg F) I := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun z => ?_)
    · exact (MonoidalClosed.curry_natural_right _ _).symm.trans
        ((congrArg MonoidalClosed.curry (sectionMap_diagramBase t.1)).trans
          (const_homVertexEquiv _).symm)
    · show IsStableAlg F I _
      rw [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry]
      exact ⟨_, t.2.1 _ _, (lift_const_sectionMap t.1 z).symm⟩
  refine ⟨SSet.yonedaEquiv (MonoidalClosed.curry (SSet.Subcomplex.lift _ hle)), ?_⟩
  exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    ((MonoidalClosed.curry_natural_right _ _).symm.trans
      (congrArg MonoidalClosed.curry (SSet.Subcomplex.lift_ι _ _))))

/-- The families lie in the core, as their spaces are Kan complexes. -/
theorem range_familyToLevel_le_range_predIncl (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (K : Fin (n + 1) → SimplexCategory) :
    SSet.Subcomplex.range (familyToLevel (F := F) ((initFunctor n).obj K) (K (Fin.last n))) ≤
      SSet.Subcomplex.range (predIncl (diagramBase F) (IsStableAlg F) K) := by
  have := Canon.kanComplex_levelFamilySpace hF ((initFunctor n).obj K : MultiSimplex n)
    (K (Fin.last n))
  exact @range_le_range_core_ι_comp _ _ _ this _ (Functor.map_mono _ _) _
    (range_familyToLevel_le _ _)

/-- A section which factors through a Kan complex of parameters carries the edges at a vertex of
the base to equivalences. -/
theorem isEquivalenceEdge_app_of_factor (hF : ∀ i, SSet.Quasicategory (F.obj i)) {P : SSet.{u}}
    [SSet.KanComplex P]
    (S : NDelta.over.{u} I ⊗ (SSet.stdSimplex.{u}.obj b ⊗ P) ⟶ relativeNerve F)
    (hS : S ≫ diagramBase F = fst _ _ ≫ NDelta.overProj.{u} I)
    (g : SSet.stdSimplex.{u}.obj q ⟶ P)
    (t : NerveSection (fst _ (SSet.stdSimplex.{0}.obj q) ≫ levelProjection I b) F)
    (ht : sectionMap t = NDelta.over.{u} I ◁ (SSet.stdSimplex.{u}.obj b ◁ g) ≫ S)
    (e : ((nerve (Over (I : MultiSimplex n))ᵒᵖ ⊗ SSet.stdSimplex.{0}.obj b) ⊗
      SSet.stdSimplex.{0}.obj q : SSet.{0}) _⦋1⦌)
    (a : (nerve (Over (I : MultiSimplex n))ᵒᵖ) _⦋0⦌) (i : (SSet.stdSimplex.{0}.obj b) _⦋0⦌)
    (ha : e.1 = (nerve (Over (I : MultiSimplex n))ᵒᵖ ⊗ SSet.stdSimplex.{0}.obj b).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (a, i)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) e)) := by
  let w : (NDelta.over.{u} I) _⦋0⦌ := (overChainIso I).inv.app _ ⟨a⟩
  let β : (SSet.stdSimplex.{u}.obj b) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv i)
  let ψ := lift (SSet.const w) (lift (SSet.const β) (𝟙 P)) ≫ S
  have hψ : ψ ≫ diagramBase F = SSet.const ((NDelta.overProj.{u} I).app _ w) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hS).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (CartesianMonoidalCategory.lift_fst _ _)).trans (SSet.const_comp _ _))))
  let φ := Canon.RelativeNerve.valueMap ψ _ (base_eq_const ψ _ hψ)
  have := hF ((downFunctor.{u} n).op.obj (nerveEquiv ((NDelta.overProj.{u} I).app _ w)))
  let x := g.app _ (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv e.2))
  have hx := range_le_core_of_kanComplex φ _ ⟨x, rfl⟩ (𝟙 ⦋1⦌)
  rw [op_id, Functor.map_id_apply, isInvertibleEdge_iff_isEquivalenceEdge] at hx
  have he : (Canon.RelativeNerve.sectionEquiv t).1.app _ ⟨e⟩ = ψ.app _ x := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Iso.eq_inv_comp (paramChainIso I b q)).2 ht) (op ⦋1⦌)) ⟨e⟩).trans ?_
    let Y : SSet.{0} := nerve (Over (I : MultiSimplex n))ᵒᵖ ⊗ SSet.stdSimplex.{0}.obj b
    exact congrArg (S.app _) (Prod.ext
      (congrArg (fun y : Y _⦋1⦌ => y.1 ⋙ (overUp.{u} I).op) ha)
      (Prod.ext (congrArg (fun y : Y _⦋1⦌ =>
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y.2) :
          (SSet.stdSimplex.{u}.obj b) _⦋1⦌)) ha) rfl))
  have hv : t.app (m := op ⦋1⦌) e = Canon.RelativeNerve.lastValue (F := F)
      ((Canon.RelativeNerve.sectionEquiv t).1.app _ ⟨e⟩)
      (Functor.congr_obj ((Canon.RelativeNerve.sectionEquiv t).2 _ ⟨e⟩) _) :=
    (congrArg (fun s : NerveSection _ F => s.app (m := op ⦋1⦌) e)
      (Canon.RelativeNerve.sectionEquiv.symm_apply_apply t)).symm
  rw [hv, Canon.RelativeNerve.lastValue_congr he _
    ((congrArg (fun y : Canon.RelativeNerve.Simplex F 1 => y.base.obj (Fin.last 1)) he).symm.trans
      (Functor.congr_obj ((Canon.RelativeNerve.sectionEquiv t).2 _ ⟨e⟩) _))]
  exact Canon.RelativeNerve.isEquivalenceEdge_lastValue _ _ _ hx

/-- The chains of algebras with the property come from families of stably composite levels. -/
theorem range_predIncl_le_range_familyToLevel (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (K : Fin (n + 1) → SimplexCategory) :
    SSet.Subcomplex.range (predIncl (diagramBase F) (IsStableAlg F) K) ≤
      SSet.Subcomplex.range (familyToLevel (F := F) ((initFunctor n).obj K) (K (Fin.last n))) := by
  have := innerFibration_diagramBase hF
  have : SSet.KanComplex ((core ((ihom (SSet.stdSimplex.{u}.obj (K (Fin.last n)))).obj
      (predAlg (diagramBase F) (IsStableAlg F) ((initFunctor n).obj K) : SSet.{u}))) : SSet.{u}) :=
    kanComplex_predUple_obj (predStable_isStableAlg F) (op K)
  let I := (initFunctor n).obj K
  let b := K (Fin.last n)
  let A := predAlg (diagramBase F) (IsStableAlg F) I
  let P : SSet.{u} := (core ((ihom (SSet.stdSimplex.{u}.obj b)).obj (A : SSet.{u})) : SSet.{u})
  let S := MonoidalClosed.uncurry
    (MonoidalClosed.uncurry (predIncl (diagramBase F) (IsStableAlg F) K))
  have hS : MonoidalClosed.uncurry (predIncl (diagramBase F) (IsStableAlg F) K) =
      MonoidalClosed.uncurry (core _).ι ≫ A.ι := MonoidalClosed.uncurry_natural_right _ _
  have hA : A.ι ≫ (ihom (NDelta.over.{u} I)).map (diagramBase F) =
      SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} I)) :=
    (congrArg (SSet.Subcomplex.homOfLE (inf_le_left : A ≤ _) ≫ ·) (fibre_ι_comp _ _)).trans
      (SSet.comp_const _ _)
  have hbase : S ≫ diagramBase F = fst _ _ ≫ NDelta.overProj.{u} I := by
    refine (MonoidalClosed.uncurry_natural_right _ _).symm.trans
      ((congrArg MonoidalClosed.uncurry ?_).trans (MonoidalClosed.uncurry_curry _))
    refine (congrArg (· ≫ _) hS).trans ((Category.assoc _ _ _).trans ?_)
    exact ((congrArg (_ ≫ ·) hA).trans (SSet.comp_const _ _)).trans (const_homVertexEquiv _)
  rintro ⟨q⟩ _ ⟨z, rfl⟩
  let g : SSet.stdSimplex.{u}.obj q ⟶ P := SSet.yonedaEquiv.symm z
  let σ := NDelta.over.{u} I ◁ (SSet.stdSimplex.{u}.obj b ◁ g) ≫ S
  obtain ⟨t, ht⟩ := exists_sectionMap_eq σ ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hbase).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (CartesianMonoidalCategory.whiskerLeft_fst _ _)))))
  have hσ : MonoidalClosed.curry σ =
      (SSet.stdSimplex.{u}.obj b ◁ g ≫ MonoidalClosed.uncurry (core _).ι) ≫ A.ι :=
    ((MonoidalClosed.curry_natural_left _ _).trans ((congrArg (_ ≫ ·)
      ((MonoidalClosed.curry_uncurry _).trans hS)))).trans (Category.assoc _ _ _).symm
  have hfam : NerveSection.IsFamily (p := levelProjection I b) IsStablyCompositeLevel t := by
    refine ⟨fun r i => ?_, fun e ⟨⟨a, i⟩, ha⟩ => ?_⟩
    · let z₀ : (SSet.stdSimplex.{u}.obj b ⊗ SSet.stdSimplex.{u}.obj q : SSet.{u}) _⦋0⦌ :=
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv i),
          SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv r))
      have hmem : (MonoidalClosed.curry σ).app _ z₀ ∈ A.obj (op ⦋0⦌) := by
        rw [hσ]
        exact Subtype.prop ((SSet.stdSimplex.{u}.obj b ◁ g ≫
          MonoidalClosed.uncurry (core _).ι).app _ z₀)
      have hP := (vertex_mem_fullSubcomplex_iff _).1 hmem.2
      change IsStableAlg F I _ at hP
      rw [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry, ← ht,
        lift_const_sectionMap t z₀] at hP
      obtain ⟨s, hs, he⟩ := hP
      obtain rfl := Canon.RelativeNerve.sectionEquiv.injective
        (Subtype.ext ((cancel_epi _).1 he))
      exact hs
    · exact isEquivalenceEdge_app_of_factor hF S hbase g t ht e a i ha
  refine ⟨⟨t, hfam⟩, ?_⟩
  show SSet.yonedaEquiv (MonoidalClosed.curry (MonoidalClosed.curry (sectionMap t))) = _
  rw [ht]
  refine ((congrArg (fun y => SSet.yonedaEquiv (MonoidalClosed.curry y))
    (MonoidalClosed.curry_natural_left _ _)).trans ?_)
  refine ((congrArg SSet.yonedaEquiv ((MonoidalClosed.curry_natural_left _ _).trans
    (congrArg (g ≫ ·) ((congrArg MonoidalClosed.curry (MonoidalClosed.curry_uncurry _)).trans
      (MonoidalClosed.curry_uncurry _))))).trans (SSet.yonedaEquiv_comp _ _)).trans ?_
  exact congrArg ((predIncl _ _ K).app _) (SSet.yonedaEquiv.apply_symm_apply z)

/-- Restricting families restricts their simplices. -/
theorem levelRestrict_familyToLevel {I' : Fin n → SimplexCategory} {b' : SimplexCategory}
    (h : I' ⟶ I) (η : b' ⟶ b) :
    Canon.levelRestrict F h η ≫ familyToLevel (F := F) I' b' =
      familyToLevel (F := F) I b ≫ (ihom (SSet.stdSimplex.{u}.obj b)).map
        ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map h)).app (relativeNerve F)) ≫
      (MonoidalClosed.pre (SSet.stdSimplex.{u}.map η)).app _ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun t => (restrict_sectionSimplex t.1 h η).symm

/-- The embedding of the space of composite algebras of an `E_n`-monoidal quasicategory into the
uple space of maps into its relative nerve. -/
noncomputable def moritaUpleIncl (C : Canon.EnMonoidalQuasicategory.{u} n) :
    (C.moritaUple : NUpleSimplicialSpace.{u} (n + 1)) ⟶
      (algAmbient n).obj (relativeNerve C.diagram) where
  app K := (Canon.moritaLevelIso C K.unop).hom ≫
    familyToLevel (F := C.diagram) ((initFunctor n).obj K.unop) (K.unop (Fin.last n))
  naturality K K' f := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (Canon.moritaUple_map_moritaLevelIso C f.unop)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    refine (levelRestrict_familyToLevel (F := C.diagram) (I := (initFunctor n).obj K.unop)
      (b := K.unop (Fin.last n)) ((Canon.MultiSimplex.firstIndices n).map f.unop)
      (f.unop (Fin.last n))).trans ?_
    have e : (Canon.MultiSimplex.firstIndices n).map f.unop = (initFunctor n).map f.unop := rfl
    exact congrArg (fun h => familyToLevel (F := C.diagram) ((initFunctor n).obj K.unop)
        (K.unop (Fin.last n)) ≫ (ihom (SSet.stdSimplex.{u}.obj (K.unop (Fin.last n)))).map
          ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map h)).app (relativeNerve C.diagram)) ≫
        (MonoidalClosed.pre (SSet.stdSimplex.{u}.map (f.unop (Fin.last n)))).app _) e

/-- Composing with an isomorphism first does not change the image. -/
theorem range_iso_hom_comp {X Y Z : SSet.{u}} (e : X ≅ Y) (f : Y ⟶ Z) :
    SSet.Subcomplex.range (e.hom ≫ f) = SSet.Subcomplex.range f := by
  rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.image_eq_range]
  refine le_antisymm ?_ ?_
  · rintro Δ _ ⟨⟨y, hy⟩, rfl⟩
    exact ⟨y, rfl⟩
  · rintro Δ _ ⟨y, rfl⟩
    exact ⟨⟨y, ⟨e.inv.app Δ y, ConcreteCategory.congr_hom
      (NatTrans.congr_app e.inv_hom_id Δ) y⟩⟩, rfl⟩

/-- The levels of the embedding have the images of the chains of algebras with the property. -/
theorem range_moritaUpleIncl (C : Canon.EnMonoidalQuasicategory.{u} n)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range ((moritaUpleIncl C).app K) =
      SSet.Subcomplex.range (predIncl (diagramBase C.diagram) (IsStableAlg C.diagram) K.unop) :=
  (range_iso_hom_comp (Canon.moritaLevelIso C K.unop) _).trans (le_antisymm
    (range_familyToLevel_le_range_predIncl C.isQuasicategory K.unop)
    (range_predIncl_le_range_familyToLevel C.isQuasicategory K.unop))

/-- The levels of the embedding are injective. -/
theorem mono_moritaUpleIncl (C : Canon.EnMonoidalQuasicategory.{u} n)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : Mono ((moritaUpleIncl C).app K) :=
  @mono_comp _ _ _ _ _ (Canon.moritaLevelIso C K.unop).hom inferInstance
    (familyToLevel (F := C.diagram) ((initFunctor n).obj K.unop) (K.unop (Fin.last n)))
    (mono_familyToLevel _ _)

/-- The uple space of composite algebras of an `E_n`-monoidal quasicategory is that of the maps
into the relative nerve given by stably composite sections. -/
theorem nonempty_moritaUple_iso_predUple (C : Canon.EnMonoidalQuasicategory.{u} n) :
    Nonempty ((C.moritaUple : NUpleSimplicialSpace.{u} (n + 1)) ≅
      predUple (predStable_isStableAlg C.diagram)) :=
  @nonempty_iso_of_range_eq _ _ _ _ (moritaUpleIncl C)
    (predUpleIncl (predStable_isStableAlg C.diagram)) (mono_moritaUpleIncl C)
    (fun K => inferInstanceAs (Mono (predIncl (diagramBase C.diagram) _ K.unop)))
    fun K => range_moritaUpleIncl C K

end HigherCat.Bridge
