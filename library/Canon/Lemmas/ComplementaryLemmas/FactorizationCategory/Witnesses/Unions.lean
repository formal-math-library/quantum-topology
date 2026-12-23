import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Witnesses.Functors
import Canon.Lemmas.ComplementaryLemmas.RelativeAdjoint.Part

/-!
# Adjoint functors between factorization categories of power sets

A natural map of families of subsets with right adjoints gives a functor of factorization categories
of power sets that has a right adjoint over the morphisms that join disjoint sets.

## Main results

* `ComplementaryLemmas.LaxFactorizationCategory.isRelativeLeftAdjoint_ofLaxMap`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas.LaxFactorizationCategory

open OrderedDiagram

variable {P : Type} {V : PresentableBase.{0, 0}}
variable {C C' : LaxFactorizationCategory P V}

/-- A map over morphisms that join disjoint sets lies in their part. -/
theorem range_le_unions {K : SSet.{0}} (f : K ⟶ C.total) {g : K ⟶ nerve (PointFamily P)}
    (h : f ≫ C.proj = g) (hg : ∀ w : K _⦋1⦌, PointFamily.IsUnionEdge (g.app _ w)) :
    Subcomplex.range f ≤ C.unions := by
  subst h
  exact range_le_edgeSubcomplex _ _ hg

/-- The morphisms of the part join disjoint sets. -/
theorem isUnionEdge_unions (w : (C.unions : SSet.{0}) _⦋1⦌) :
    PointFamily.IsUnionEdge ((C.unions.ι ≫ C.proj).app _ w) :=
  edge_mem_of_mem_edgeSubcomplex (X := C.total) w.2

/-- A functor over the families, on the parts over the morphisms that join disjoint sets. -/
def restrictUnions (F : C.total ⟶ C'.total) (hF : F ≫ C'.proj = C.proj) :
    (C.unions : SSet.{0}) ⟶ C'.unions :=
  Subcomplex.lift (C.unions.ι ≫ F) (range_le_unions _ (congrArg (C.unions.ι ≫ ·) hF)
    isUnionEdge_unions)

/-- The restriction lies over the families. -/
theorem restrictUnions_proj (F : C.total ⟶ C'.total) (hF : F ≫ C'.proj = C.proj) :
    restrictUnions F hF ≫ C'.unions.ι ≫ C'.proj = C.unions.ι ≫ C.proj := by
  rw [restrictUnions, Subcomplex.lift_ι_assoc, Category.assoc, hF]

/-- The restriction has the same values. -/
theorem unionsApp_restrictUnions (F : C.total ⟶ C'.total) (hF : F ≫ C'.proj = C.proj)
    (S : Finset P) : (unionsApp (restrictUnions F hF) (restrictUnions_proj F hF) S).hom =
      fibreMap F hF (PointFamily.single S).pt :=
  rfl

/-- The factorization functor of a lax unital functor is its restriction. -/
theorem toFactorizationFunctor_toMap (Φ : LaxUnitalFunctor C C') :
    Φ.toFactorizationFunctor.toMap = restrictUnions Φ.toMap Φ.toMap_proj :=
  rfl

variable {H H' : PointFamily P ⥤ TypeProd}
  (hC : C.toPresentable = setsMap H ≫ PowerSets.map)
  (hC' : C'.toPresentable = setsMap H' ≫ PowerSets.map)
  (v : LaxMap (H ⋙ subsetsOrder) (H' ⋙ subsetsOrder))
  {r : LaxMap (H' ⋙ subsetsOrder) (H ⋙ subsetsOrder)}

/-- The part over the morphisms that join disjoint sets, among the families of subsets. -/
def unionsToOrdered : (C.unions : SSet.{0}) ⟶ nerve (OrderedElements (H ⋙ subsetsOrder)) :=
  C.unions.ι ≫ (C.totalIso hC).hom

/-- The part lies over the families of finite sets. -/
theorem unionsToOrdered_π : unionsToOrdered hC ≫ nerveMap (OrderedElements.π _) =
    C.unions.ι ≫ C.proj := by
  rw [unionsToOrdered, Category.assoc, C.totalIso_π hC]

/-- The part is among the families of subsets. -/
instance : Mono (unionsToOrdered hC) :=
  inferInstanceAs (Mono (C.unions.ι ≫ (C.totalIso hC).hom))

/-- The morphisms of the part join disjoint sets. -/
theorem range_unionsToOrdered_le :
    Subcomplex.range (unionsToOrdered hC ≫ nerveMap (OrderedElements.π _)) ≤
      edgeSubcomplex (nerve (PointFamily P)) {e | PointFamily.IsUnionEdge e} := by
  rw [unionsToOrdered_π]
  exact range_le_edgeSubcomplex _ _ isUnionEdge_unions

/-- Maps over morphisms that join disjoint sets lift to the part. -/
theorem exists_unionsToOrdered {K : SSet.{0}} (f : K ⟶ nerve (OrderedElements (H ⋙ subsetsOrder)))
    (hf : Subcomplex.range (f ≫ nerveMap (OrderedElements.π _)) ≤
      edgeSubcomplex (nerve (PointFamily P)) {e | PointFamily.IsUnionEdge e}) :
    ∃ l, l ≫ unionsToOrdered hC = f := by
  have h : (f ≫ (C.totalIso hC).inv) ≫ C.proj = f ≫ nerveMap (OrderedElements.π _) := by
    rw [Category.assoc, ← C.totalIso_π hC, Iso.inv_hom_id_assoc]
  have h' : Subcomplex.range (f ≫ (C.totalIso hC).inv) ≤ C.unions :=
    range_le_unions _ h fun w => edge_mem_of_mem_edgeSubcomplex (hf _ ⟨w, rfl⟩)
  refine ⟨Subcomplex.lift _ h', ?_⟩
  rw [unionsToOrdered, Subcomplex.lift_ι_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The functor of a lax map on the part. -/
theorem restrictUnions_ofLaxMap : restrictUnions (ofLaxMap hC hC' v) (ofLaxMap_proj hC hC' v) ≫
    unionsToOrdered hC' = unionsToOrdered hC ≫ nerveMap v.functor := by
  rw [unionsToOrdered, restrictUnions, Subcomplex.lift_ι_assoc, unionsToOrdered, ofLaxMap]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {v} (h : ∀ S, GaloisConnection (v.app S) (r.app S))
  (hv : ∀ {S T : PointFamily P} (f : S ⟶ T) (s : (H ⋙ subsetsOrder).obj S),
    (H' ⋙ subsetsOrder).map f (v.app S s) = v.app T ((H ⋙ subsetsOrder).map f s))

include h hv in
/-- A family of right adjoints of a natural map gives a right adjoint relative to the families. -/
theorem isRelativeLeftAdjoint_ofLaxMap : IsRelativeLeftAdjoint
    (C := ⟨C.unions, inferInstance⟩) (D := ⟨C'.unions, inferInstance⟩)
    (C.unions.ι ≫ C.proj) (C'.unions.ι ≫ C'.proj)
    (ObjectProperty.homMk (restrictUnions (ofLaxMap hC' hC r) (ofLaxMap_proj hC' hC r)))
    (ObjectProperty.homMk (restrictUnions (ofLaxMap hC hC' v) (ofLaxMap_proj hC hC' v))) := by
  obtain ⟨a, ha⟩ := LaxMap.exists_adjunction_isOver hv h
  let i : (⟨C.unions, inferInstance⟩ : SSet.QCat.{0}) ⟶
      nerveQCat (OrderedElements (H ⋙ subsetsOrder)) := ObjectProperty.homMk (unionsToOrdered hC)
  let j : (⟨C'.unions, inferInstance⟩ : SSet.QCat.{0}) ⟶
      nerveQCat (OrderedElements (H' ⋙ subsetsOrder)) := ObjectProperty.homMk (unionsToOrdered hC')
  have : Mono i.hom := inferInstanceAs (Mono (unionsToOrdered hC))
  have : Mono j.hom := inferInstanceAs (Mono (unionsToOrdered hC'))
  have := isRelativeLeftAdjoint_part ha (i := i) (j := j)
    (edgeSubcomplex (nerve (PointFamily P)) {e | PointFamily.IsUnionEdge e})
    (range_unionsToOrdered_le hC) (range_unionsToOrdered_le hC')
    (exists_unionsToOrdered hC) (exists_unionsToOrdered hC')
    (F' := ObjectProperty.homMk (restrictUnions (ofLaxMap hC hC' v) (ofLaxMap_proj hC hC' v)))
    (G' := ObjectProperty.homMk (restrictUnions (ofLaxMap hC' hC r) (ofLaxMap_proj hC' hC r)))
    (restrictUnions_ofLaxMap hC hC' v) (restrictUnions_ofLaxMap hC' hC r)
  rw [← unionsToOrdered_π hC, ← unionsToOrdered_π hC']
  exact this

end ComplementaryLemmas.LaxFactorizationCategory

end
