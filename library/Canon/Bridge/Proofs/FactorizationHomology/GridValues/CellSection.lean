/-
Cells of the Morita category as sections on the cells of boxes, and their values.
-/
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.GammaLink
import Canon.Bridge.Proofs.InfinityCat.Rectification.AlongEquivalence
import Canon.Bridge.Proofs.InfinityCat.Rectification.AlongTransport
import Canon.Bridge.Proofs.InfinityCat.Rectification.GammaPowers
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionMap
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.OneSmash

/-!
# Sections given by cells and the values of their lifts

A section of the grids of the rectified quasicategory over the maps into `I`, read on boxes over
`I` and with the one copy of their cells forgotten, is a section of the rectified diagram.  When it
comes from slice sections along the smash product with the cut functor, every lift of this section
has its values joined to those of the slice sections by an invertible transformation, over the
renumbering of the cells.

## Main results

* `InfinityCat.Rectification.exists_cellSection`
* `InfinityCat.Rectification.exists_transformation_of_cellSection`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite
open Canon (SegalGamma NerveSection MultiSimplex)
open HigherCat.Bridge (downFunctor diagramBase overChainIso toCanonGamma)

namespace InfinityCat.Rectification

noncomputable section

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q) (n : ℕ)

/-- The cells of the shapes, in the numbering of the tuples of edges. -/
def cellIndex : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u} :=
  (downFunctor.{u} n).op ⋙ SegalGamma.ofSimplices n ⋙ FinPtd.ofSegal.{u}

/-- One copy of the cells is the cells. -/
def cellIndexIso : (gammaIndex.{u} n).obj (1 : ℕ) ≅ cellIndex.{u} n :=
  NatIso.ofComponents (F := (gammaIndex.{u} n).obj (1 : ℕ)) (G := cellIndex.{u} n)
    (fun a => ((gridIndexIso.{u} n).app ((1 : ℕ), op a.unop.shape)).symm ≪≫
      FinPtd.ofSegal.{u}.mapIso
        { hom := SegalGamma.oneSmash ((SegalGamma.ofSimplices n).obj (op a.unop.shape))
          inv := SegalGamma.oneSmashInv _
          hom_inv_id := SegalGamma.oneSmash_inv _
          inv_hom_id := SegalGamma.oneSmashInv_oneSmash _ })
    fun {a b} g => by
      let g' : op a.unop.shape ⟶ op b.unop.shape := (downFunctor.{u} n).op.map g
      have h₁ := (gridIndexIso.{u} n).inv.naturality
        (Prod.mkHom (@CategoryStruct.id HigherCat.SegalGamma _ (1 : ℕ)) g')
      have h₂ := (congrArg FinPtd.ofSegal.{u}.map (SegalGamma.oneSmash_naturality
        ((SegalGamma.ofSimplices n).map g')))
      rw [FinPtd.ofSegal.{u}.map_comp, FinPtd.ofSegal.{u}.map_comp] at h₂
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans
        (Category.assoc _ _ _))).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)
      refine Eq.trans h₁ (congrArg (_ ≫ ·) ?_)
      exact congrArg (fun t => FinPtd.ofSegal.{u}.map (SegalGamma.smash.map
        (Prod.mkHom t ((SegalGamma.ofSimplices n).map g')))) (toCanonGamma.map_id _)

/-- The comparison of the relative nerve of the grids with that of the rectified diagram. -/
def cellMap : Canon.relativeNerve (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)) ⟶
    Canon.relativeNerve (straighten q) :=
  Canon.RelativeNerve.mapNat ((symmetricMonoidal hq).oneLabel n) ≫
    (HigherCat.Bridge.reindexIso (cellIndex.{u} n ⋙ straighten q)).hom ≫
      nerveAlong (cellIndex.{u} n) (straighten q)

theorem cellMap_base :
    cellMap hq n ≫ relativeNerveBase (straighten q) =
      diagramBase (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)) ≫
        nerveMap (cellIndex.{u} n) :=
  rfl

/-- Two maps of diagrams on the shapes which compose to a transformation of functors, as maps of
relative nerves. -/
theorem mapNat_reindex_nerveAlong {J : Type u} [Category.{0} J]
    {G G' : (DeltaN.{u} n)ᵒᵖ ⥤ J} (P : J ⥤ SSet.{u}) {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    (γ : (DeltaN.lift.{u} n).op ⋙ G ⋙ P ⟶ F) (β : F ⟶ (DeltaN.lift.{u} n).op ⋙ G' ⋙ P)
    (θ : G ⟶ G') (h : ∀ a, γ.app a ≫ β.app a = P.map (θ.app ((DeltaN.lift.{u} n).op.obj a))) :
    (HigherCat.Bridge.reindexIso (G ⋙ P)).inv ≫ Canon.RelativeNerve.mapNat γ ≫
        Canon.RelativeNerve.mapNat β ≫ (HigherCat.Bridge.reindexIso (G' ⋙ P)).hom ≫
          nerveAlong G' P =
      Canon.RelativeNerve.mapNat (Functor.whiskerRight θ P) ≫ nerveAlong G' P := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (h ((downFunctor.{u} n).op.obj (z.base.obj j))) _) (z.fibre j)

/-- The comparison of the relative nerves is that of the transported slice sections. -/
theorem gammaToRelative_cellMap :
    (gammaToRelative q n).app (1 : ℕ) ≫
        Canon.RelativeNerve.mapNat ((gammaDiagramsIso hq n).inv.app (1 : ℕ)) ≫ cellMap hq n =
      alongMap q (cellIndexIso.{u} n).hom ≫ alongElements q (cellIndex.{u} n) ≫
        elementsToRelativeNerve q := by
  refine ((Category.assoc _ _ _).trans
    (congrArg (alongToRelativeNerve q ((gammaIndex.{u} n).obj (1 : ℕ)) ≫ ·)
      (mapNat_reindex_nerveAlong n (G := (gammaIndex.{u} n).obj (1 : ℕ)) (G' := cellIndex.{u} n)
        (F := ((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)) (straighten q)
        ((gammaDiagramsIso hq n).inv.app (1 : ℕ))
        ((symmetricMonoidal hq).oneLabel n) (cellIndexIso.{u} n).hom
        fun a => ((straighten q).map_comp _ _).symm))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine ((congrArg (· ≫ nerveAlong (cellIndex.{u} n) (straighten q))
    (alongMap_alongToRelativeNerve (p := q) (cellIndexIso.{u} n).hom)).symm.trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (alongMap q _ ≫ ·) (alongToRelativeNerve_nerveAlong (p := q) (cellIndex.{u} n))

/-- The value at the last vertex after the comparison. -/
theorem valueAtLast_cellMap {m : SimplexCategoryᵒᵖ}
    (z : (Canon.relativeNerve
      (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1))).obj m)
    {a : (MultiSimplex n)ᵒᵖ} (ha : z.base.obj (Fin.last m.unop.len) = a)
    (h : ((cellMap hq n).app m z).base.obj (Fin.last m.unop.len) =
      FinPtd.ofSegal.{u}.obj ((SegalGamma.ofSimplices n).obj a)) :
    Canon.RelativeNerve.valueAtLast ((cellMap hq n).app m z) h =
      (((symmetricMonoidal hq).oneLabel n).app a).app m
        (Canon.RelativeNerve.lastValue z ha) := by
  subst ha
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((straighten q).map_id _) m)
    _ :).trans ?_
  refine congrArg ((((symmetricMonoidal hq).oneLabel n).app _).app m) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)).map_id _) m) _ :).symm

variable {n} {I : Fin n → SimplexCategory}
  (s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op)
    (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)))
  {C : Type} [SmallCategory C] (T : C ⥤ (Over (I : MultiSimplex n))ᵒᵖ)

/-- The cells of boxes over `I`. -/
abbrev boxCells : C ⥤ SegalGamma :=
  T ⋙ (Over.forget (I : MultiSimplex n)).op ⋙ SegalGamma.ofSimplices n

/-- A section over the maps into `I` gives one on the cells of boxes over `I`. -/
theorem exists_cellSection :
    ∃ t : NerveSection (nerveMap (boxCells T)) (FinPtd.ofSegal.{u} ⋙ straighten q),
      sectionMap t = SSet.uliftFunctor.{u, 0}.map (nerveMap T) ≫
          (Canon.RelativeNerve.sectionEquiv s).1 ≫ cellMap hq n ∧
        ∀ {m : SimplexCategoryᵒᵖ} (σ : (nerve C).obj m), t.app σ =
          ((symmetricMonoidal hq).diagram.map (SegalGamma.oneSmash _)).app m
            (s.app (m := m) (σ ⋙ T)) := by
  obtain ⟨t, ht⟩ := exists_sectionMap_eq (p := nerveMap (boxCells T)) (G := straighten q)
    (SSet.uliftFunctor.{u, 0}.map (nerveMap T) ≫
      (Canon.RelativeNerve.sectionEquiv s).1 ≫ cellMap hq n) rfl
  refine ⟨t, ht, fun {m} σ => (app_eq_valueAtLast t ht σ rfl).trans ?_⟩
  refine (valueAtLast_cellMap hq n ((Canon.RelativeNerve.sectionEquiv s).1.app m ⟨σ ⋙ T⟩)
    rfl rfl).trans ?_
  exact congrArg _ (app_eq_lastValue s (x := σ ⋙ T)).symm

/-- Slice sections equivalent to a section over the maps into `I` are so after the comparison
with the rectified diagram. -/
theorem areNaturallyEquivalentOver_cellMap (L : NDelta.over.{u} I ⟶ (gammaSections q n).obj (1 : ℕ))
    (hs : AreNaturallyEquivalentOver
      (diagramBase (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)))
      (L ≫ (gammaToRelative q n).app (1 : ℕ) ≫
        Canon.RelativeNerve.mapNat ((gammaDiagramsIso hq n).inv.app (1 : ℕ)))
      ((overChainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1))
    {B : SSet.{u}} (k : B ⟶ NDelta.over.{u} I) :
    AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (k ≫ L ≫ alongMap q (cellIndexIso.{u} n).hom ≫ alongElements q (cellIndex.{u} n) ≫
        elementsToRelativeNerve q)
      (k ≫ (overChainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1 ≫ cellMap hq n) := by
  have := quasicategory_relativeNerve_finPtd (straighten q) fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have := Canon.RelativeNerve.quasicategory_relativeNerve
    (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1))
    fun _ => (symmetricMonoidal hq).isQuasicategory _
  obtain ⟨K, k₀, k₁, hK, hK'⟩ :=
    (hs.precomp_of_quasicategory k).exists_invertibleTransformation
  have hc := gammaToRelative_cellMap hq n
  have e₀ : ι₀ ≫ K ≫ cellMap hq n = k ≫ L ≫ alongMap q (cellIndexIso.{u} n).hom ≫
      alongElements q (cellIndex.{u} n) ≫ elementsToRelativeNerve q := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cellMap hq n) k₀).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (k ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (L ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans hc
  have := innerFibration_of_quasicategory_nerve (relativeNerveBase (straighten q))
  refine areNaturallyEquivalentOver_of_transformation (K ≫ cellMap hq n) e₀ ?_ ?_
    ((isInvertibleTransformation_iff_edges _).2 fun v => isEquivalenceEdge_mk'_app
      ((isInvertibleTransformation_iff_edges K).1 hK' v) (cellMap hq n))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cellMap hq n) k₁).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (k ≫ ·) (Category.assoc _ _ _))
  · rw [← k₀] at hK
    have e : K ≫ diagramBase (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)) ≫
          nerveMap (cellIndex.{u} n) =
        CartesianMonoidalCategory.fst B Δ[1] ≫ (ι₀ ≫ K) ≫
          diagramBase (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)) ≫
            nerveMap (cellIndex.{u} n) := by
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ nerveMap (cellIndex.{u} n)) hK).trans ?_)
      exact (Category.assoc _ _ _).trans
        (congrArg (CartesianMonoidalCategory.fst B Δ[1] ≫ ·) (Category.assoc _ _ _))
    refine (Category.assoc _ _ _).trans ((congrArg (K ≫ ·) (cellMap_base hq n)).trans
      (e.trans (congrArg (CartesianMonoidalCategory.fst B Δ[1] ≫ ·) ?_)))
    refine (congrArg ((ι₀ ≫ K) ≫ ·) (cellMap_base hq n).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ relativeNerveBase (straighten q))
      ((Category.assoc _ _ _).trans e₀))

/-- When a section over the maps into `I` comes from slice sections along one copy of the cells,
a lift whose section is equivalent to it on the cells of boxes has its values joined to those of
the slice sections, over the renumbering of the cells. -/
theorem exists_transformation_of_cellSection [Quasicategory V]
    (L : NDelta.over.{u} I ⟶ (gammaSections q n).obj (1 : ℕ))
    (hs : AreNaturallyEquivalentOver
      (diagramBase (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)))
      (L ≫ (gammaToRelative q n).app (1 : ℕ) ≫
        Canon.RelativeNerve.mapNat ((gammaDiagramsIso hq n).inv.app (1 : ℕ)))
      ((overChainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1))
    (g : SSet.uliftFunctor.{u, 0}.obj (nerve C) ⟶ elements q)
    (hg : g ≫ elementsBase q =
      SSet.uliftFunctor.map (nerveMap (boxCells T)) ≫ segalNerve)
    (h : (sectionOfLift (nerveMap (boxCells T)) g hg).IsEquivalentTo fun {m} σ =>
      ((symmetricMonoidal hq).diagram.map (SegalGamma.oneSmash _)).app m
        (s.app (m := m) (σ ⋙ T))) :
    let M := SSet.uliftFunctor.{u, 0}.map (nerveMap T) ≫ (overChainIso I).inv ≫ L
    ∃ H : SSet.uliftFunctor.{u, 0}.obj (nerve C) ⊗ Δ[1] ⟶ V,
      ι₀ ≫ H = g ≫ elementsToTotal q ∧
      ι₁ ≫ H = M ≫ alongToTotal q ((gammaIndex n).obj (1 : ℕ)) ∧
      IsInvertibleTransformation H ∧
      ∀ v, q.app _ (track H v) = ComposableArrows.mk₁ ((cellIndexIso.{u} n).inv.app
        (((M ≫ alongBase q ((gammaIndex n).obj (1 : ℕ))).app _ v :
          ComposableArrows (DeltaN.{u} n)ᵒᵖ 0).obj 0)) := by
  intro M
  have hG : ∀ i, SSet.Quasicategory ((straighten q).obj i) := fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have := quasicategory_relativeNerve_finPtd (straighten q) hG
  have := Canon.RelativeNerve.quasicategory_relativeNerve
    (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1))
    fun _ => (symmetricMonoidal hq).isQuasicategory _
  obtain ⟨t, ht, ht'⟩ := exists_cellSection hq s T
  have h₁ : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (sectionMap t) := by
    rw [← sectionMap_sectionOfLift _ g hg]
    refine (isEquivalentTo_iff_areNaturallyEquivalentOver _ _).1 ?_
    obtain ⟨K, k₀, k₁, hK⟩ := h
    exact ⟨K, k₀, fun x => (k₁ x).trans (ht' x).symm, hK⟩
  have h₂ : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      ((M ≫ alongMap q (cellIndexIso.{u} n).hom ≫ alongElements q (cellIndex.{u} n)) ≫
        elementsToRelativeNerve q) (sectionMap t) := by
    let U := SSet.uliftFunctor.{u, 0}.map (nerveMap T)
    let j := (overChainIso I).inv
    have h' := areNaturallyEquivalentOver_cellMap hq s L hs (U ≫ j)
    have e₀ : (M ≫ alongMap q (cellIndexIso.{u} n).hom ≫ alongElements q (cellIndex.{u} n)) ≫
        elementsToRelativeNerve q = (U ≫ j) ≫ L ≫ alongMap q (cellIndexIso.{u} n).hom ≫
          alongElements q (cellIndex.{u} n) ≫ elementsToRelativeNerve q := by
      refine (Category.assoc _ _ _).trans ((congrArg (M ≫ ·) (Category.assoc _ _ _)).trans ?_)
      exact ((congrArg (· ≫ _) (Category.assoc U j L).symm).trans (Category.assoc _ _ _))
    have e₁ : sectionMap t = (U ≫ j) ≫ (overChainIso I).hom ≫
        (Canon.RelativeNerve.sectionEquiv s).1 ≫ cellMap hq n := by
      refine ht.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (U ≫ ·) ((overChainIso I).inv_hom_id_assoc _).symm
    rw [e₀, e₁]
    exact h'
  obtain ⟨H, H₀, H₁, hH, hHv⟩ :=
    exists_transformation_alongMap (q := q) (cellIndexIso.{u} n) M
  have eH : ι₀ ≫ H = (M ≫ alongMap q (cellIndexIso.{u} n).hom ≫
      alongElements q (cellIndex.{u} n)) ≫ elementsToTotal q := by
    refine H₀.trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (M ≫ ·) (Category.assoc _ _ _))).symm
  obtain ⟨K, K₀, K₁, hK, hKv⟩ := (areNaturallyEquivalentOver_of_lifts hq
    (h₁.trans_of_nerve h₂.symm_of_nerve)).exists_transformation H eH hH
  exact ⟨K, K₀, K₁.trans H₁, hK, fun v => (hKv v).trans (hHv v)⟩

end

end InfinityCat.Rectification
