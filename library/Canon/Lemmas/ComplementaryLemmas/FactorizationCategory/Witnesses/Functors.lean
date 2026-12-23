import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.LaxUnital
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Witnesses.Monoids
import Canon.Lemmas.ComplementaryLemmas.OrderedDiagram.LaxMap
import Canon.Lemmas.SatakeTheory.NerveCartesian

/-!
# Functors between factorization categories of power sets

Let the infinity-categories of a lax factorization category be those of the subsets of a functor `H`
from the finite families of finite sets to the families of sets.  Its objects are the families of
subsets of the values of `H`.  So lax maps of the families of subsets give functors, and the
conditions on a functor of factorization categories are read off on subsets.

## Main definitions and results

* `ComplementaryLemmas.LaxFactorizationCategory.totalIso`: the objects are the families of subsets.
* `ComplementaryLemmas.LaxFactorizationCategory.ofLaxMap`: the functor of a lax map.
* `ComplementaryLemmas.LaxFactorizationCategory.base_ofLaxMap`,
  `ComplementaryLemmas.LaxFactorizationCategory.isCoCartesianEdge_ofLaxMap` and
  `ComplementaryLemmas.LaxFactorizationCategory.preservesSmallColimits_ofLaxMap`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas.LaxFactorizationCategory

open OrderedDiagram

variable {P : Type} {V : PresentableBase.{0, 0}}

/-- An isomorphism over a base is an isomorphism of the fibres. -/
theorem isIso_fibreMap {X Y S : SSet.{0}} {p : X ⟶ S} {q : Y ⟶ S} (e : X ≅ Y)
    (h : e.hom ≫ q = p) (s : S _⦋0⦌) : IsIso (fibreMap e.hom h s) :=
  ⟨fibreMap e.inv ((Iso.inv_comp_eq e).2 h.symm) s, (cancel_mono (fibre p s).ι).1 (by
      change (fibre p s).ι ≫ e.hom ≫ e.inv = _
      rw [e.hom_inv_id, Category.comp_id, Category.id_comp]), (cancel_mono (fibre q s).ι).1 (by
      change (fibre q s).ι ≫ e.inv ≫ e.hom = _
      rw [e.inv_hom_id, Category.comp_id, Category.id_comp])⟩

/-- Isomorphisms over a base do not affect the colimits that a functor preserves on fibres. -/
theorem preservesSmallColimits_fibreMap_conj {X X' Y Y' S : SSet.{0}} {p : X ⟶ S} {p' : X' ⟶ S}
    {q : Y ⟶ S} {q' : Y' ⟶ S} (e : X ≅ Y) (h : e.hom ≫ q = p) (e' : X' ≅ Y') (h' : e'.hom ≫ q' = p')
    (f : Y ⟶ Y') (hf : f ≫ q' = q) (w : (e.hom ≫ f ≫ e'.inv) ≫ p' = p) (s : S _⦋0⦌)
    (hs : PreservesSmallColimits.{0} (fibreMap f hf s)) :
    PreservesSmallColimits.{0} (fibreMap (e.hom ≫ f ≫ e'.inv) w s) := by
  have hi : e'.inv ≫ p' = q' := (Iso.inv_comp_eq _).2 h'.symm
  have h₁ := isIso_fibreMap e h s
  have h₂ := isIso_fibreMap e'.symm hi s
  have : fibreMap (e.hom ≫ f ≫ e'.inv) w s =
      fibreMap e.hom h s ≫ fibreMap f hf s ≫ fibreMap e'.inv hi s := rfl
  rw [this]
  exact fun K hK p c hc => (mapsToColimit_of_isIso _ hc).comp fun c' hc' =>
    (hs K hK _ c' hc').comp fun _ hc'' => mapsToColimit_of_isIso (fibreMap e'.symm.hom hi s) hc''

section Total

variable (C : LaxFactorizationCategory P V) {H : PointFamily P ⥤ TypeProd}
  (hC : C.toPresentable = setsMap H ≫ PowerSets.map)

include hC in
/-- The diagram of a factorization category of power sets is strict. -/
theorem diagram_eq_strictDiagram : C.diagram = strictDiagram (H ⋙ subsetsCat) := by
  have h : C.diagram = (setsMap H ≫ PowerSets.map) ≫ PrLTensor.inclusion ≫
      CatInftyTimes.product := congrArg (· ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) hC
  rw [h]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (congrArg (CatInftyTimes.product.app d)
    (CoherentNerve.ofOrderFunctor_comp_enriched _ _)).trans ?_
  refine (CoherentNerve.ofOrderFunctor_comp_enriched _ _).trans ?_
  rfl

/-- The objects of a factorization category of power sets are the families of subsets. -/
def totalIso : C.total ≅ nerve (OrderedElements (H ⋙ subsetsOrder)) :=
  elementsIso H (C.diagram_eq_strictDiagram hC)

/-- They lie over the families of finite sets. -/
theorem totalIso_π : (C.totalIso hC).hom ≫ nerveMap (OrderedElements.π _) = C.proj :=
  elementsIso_π H _

/-- CoCartesian edges are those of the families of subsets. -/
theorem isCoCartesianEdge_totalIso_iff (e : C.total _⦋1⦌) :
    IsCoCartesianEdge (nerveMap (OrderedElements.π _)) ((C.totalIso hC).hom.app _ e) ↔
      IsCoCartesianEdge C.proj e :=
  SatakeTheory.isCoCartesianEdge_iff_of_iso (C.totalIso hC) (.refl _)
    ((C.totalIso_π hC).trans (Category.comp_id _).symm) e

/-- The value of an object is its family of subsets. -/
theorem pointValue_totalIso (y : C.total _⦋0⦌) : pointValue (D := C.diagram) y =
    ⟨subsetsCat.obj (H.obj (nerveEquiv ((C.totalIso hC).hom.app _ y)).base),
      subsetsPoint _ (nerveEquiv ((C.totalIso hC).hom.app _ y)).val⟩ :=
  pointValue_eq H (C.diagram_eq_strictDiagram hC) y

/-- The value of an object over a family of empty sets is the object of the base. -/
theorem pointValue_base (x : (catElements (PrLTensor.algebraDiagram V)) _⦋0⦌) :
    pointValue (D := C.diagram) (C.base.app _ x) = pointValue x := by
  have h : ∀ {D : SSet.uliftFunctor.{1, 0}.obj NFin.{0} ⟶ CatInfty.{0}}
      (h : SSet.uliftFunctor.{1, 0}.map (PointFamily.ofNFin P) ≫ C.diagram = D)
      (x : (catElements D) _⦋0⦌), pointValue (D := C.diagram)
        ((eqToHom (congrArg catElements h.symm) ≫
          elementsPull CatObj.forget (PointFamily.ofNFin P) C.diagram).app _ x) =
            pointValue x := by
    rintro _ rfl x
    rfl
  exact h C.diagram_empty x

/-- The objects of the base lie over families of empty sets. -/
theorem base_totalIso (x : (catElements (PrLTensor.algebraDiagram V)) _⦋0⦌) :
    (nerveEquiv ((C.totalIso hC).hom.app _ (C.base.app _ x))).base =
      (PointFamily.empty P).obj (nerveEquiv ((catElements.proj _).app _ x)) :=
  congrArg (fun f : catElements (PrLTensor.algebraDiagram V) ⟶ nerve (PointFamily P) =>
    nerveEquiv (f.app _ x)) ((congrArg (C.base ≫ ·) (C.totalIso_π hC)).trans C.base_proj)

end Total

section Functor

variable {C C' : LaxFactorizationCategory P V} {H H' : PointFamily P ⥤ TypeProd}
  (hC : C.toPresentable = setsMap H ≫ PowerSets.map)
  (hC' : C'.toPresentable = setsMap H' ≫ PowerSets.map)
  (v : LaxMap (H ⋙ subsetsOrder) (H' ⋙ subsetsOrder))

/-- The functor of a lax map of the families of subsets. -/
def ofLaxMap : C.total ⟶ C'.total :=
  (C.totalIso hC).hom ≫ nerveMap v.functor ≫ (C'.totalIso hC').inv

/-- The functor lies over the families of finite sets. -/
theorem ofLaxMap_proj : ofLaxMap hC hC' v ≫ C'.proj = C.proj := by
  rw [ofLaxMap, ← C'.totalIso_π hC', Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact C.totalIso_π hC

/-- The functor is the identity on the base when the maps are identities over the families of empty
sets. -/
theorem base_ofLaxMap (hv : ∀ (n : FinPtd.{0})
      (s : (H ⋙ subsetsOrder).obj ((PointFamily.empty P).obj n)),
    (⟨H.obj ((PointFamily.empty P).obj n), s⟩ : Σ X : TypeProd, ∀ c, Set (X.mem c)) =
      ⟨H'.obj ((PointFamily.empty P).obj n), v.app _ s⟩) :
    C.base ≫ ofLaxMap hC hC' v = C'.base := by
  rw [ofLaxMap, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq]
  refine OrderedElements.nerve_hom_ext _ ?_ fun x => ?_
  · rw [Category.assoc, Category.assoc]
    refine (congrArg (C.base ≫ ·) (C.totalIso_π hC)).trans ?_
    rw [Category.assoc, C'.totalIso_π hC', C.base_proj, C'.base_proj]
  · have key : ∀ {n : FinPtd.{0}} (y : OrderedElements (H ⋙ subsetsOrder))
        (y' : OrderedElements (H' ⋙ subsetsOrder)), y.base = (PointFamily.empty P).obj n →
        y'.base = (PointFamily.empty P).obj n →
        (⟨subsetsCat.obj (H.obj y.base), subsetsPoint _ y.val⟩ : Σ X : CatObj, X.carrier _⦋0⦌) =
          ⟨subsetsCat.obj (H'.obj y'.base), subsetsPoint _ y'.val⟩ → v.functor.obj y = y' := by
      rintro n ⟨_, s⟩ ⟨_, s'⟩ rfl rfl h
      refine congrArg (OrderedElements.mk _) (subsetsPoint_injective _
        (CatObj.eq_of_sigma_eq (Eq.trans ?_ h)))
      exact congrArg (fun a : Σ X : TypeProd, ∀ c, Set (X.mem c) =>
        (⟨subsetsCat.obj a.1, subsetsPoint _ a.2⟩ : Σ X : CatObj, X.carrier _⦋0⦌)) (hv n s).symm
    refine nerveEquiv.injective (key (n := nerveEquiv ((catElements.proj _).app _ x)) _ _ ?_ ?_ ?_)
    · exact C.base_totalIso hC x
    · exact C'.base_totalIso hC' x
    · exact (C.pointValue_totalIso hC _).symm.trans ((C.pointValue_base x).trans
        ((C'.pointValue_base x).symm.trans (C'.pointValue_totalIso hC' _)))

/-- A lax map that is natural along the morphisms that add no points carries products to
products. -/
theorem isCoCartesianEdge_ofLaxMap (hv : ∀ {S T : PointFamily P} (f : S ⟶ T),
      PointFamily.Hom.IsUnion f → ∀ s : (H ⋙ subsetsOrder).obj S,
        (H' ⋙ subsetsOrder).map f (v.app S s) = v.app T ((H ⋙ subsetsOrder).map f s))
    (e : C.total _⦋1⦌) (hu : PointFamily.IsUnionEdge (C.proj.app _ e))
    (he : IsCoCartesianEdge C.proj e) :
    IsCoCartesianEdge C'.proj ((ofLaxMap hC hC' v).app _ e) := by
  rw [← C.isCoCartesianEdge_totalIso_iff hC] at he
  rw [← C'.isCoCartesianEdge_totalIso_iff hC']
  rw [← C.totalIso_π hC] at hu
  have h : (C'.totalIso hC').hom.app _ ((ofLaxMap hC hC' v).app _ e) =
      (nerveMap v.functor).app _ ((C.totalIso hC).hom.app _ e) :=
    Iso.inv_hom_id_app_apply (C'.totalIso hC') _ _
  rw [h]
  replace hu : PointFamily.IsUnionEdge ((nerveMap (OrderedElements.π _)).app _
    ((C.totalIso hC).hom.app _ e)) := hu
  obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective ((C.totalIso hC).hom.app _ e)
  rw [hf] at he hu ⊢
  rw [nerveMap_app_mk₁]
  exact v.isCoCartesianEdge_map f (hv f.1 hu x.val) he

/-- **Maps with right adjoints give functors that preserve small colimits.** -/
theorem preservesSmallColimits_ofLaxMap (S : PointFamily P)
    {r : (H' ⋙ subsetsOrder).obj S → (H ⋙ subsetsOrder).obj S}
    (h : GaloisConnection (v.app S) r) : PreservesSmallColimits.{0}
      (fibreMap (ofLaxMap hC hC' v) (ofLaxMap_proj hC hC' v) S.pt) :=
  preservesSmallColimits_fibreMap_conj (C.totalIso hC) (C.totalIso_π hC) (C'.totalIso hC')
    (C'.totalIso_π hC') (nerveMap v.functor) rfl _ _ (v.preservesSmallColimits_fibreMap S h)

end Functor

end ComplementaryLemmas.LaxFactorizationCategory

end
