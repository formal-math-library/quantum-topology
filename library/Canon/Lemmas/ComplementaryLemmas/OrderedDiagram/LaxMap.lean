import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.Limits.NerveFunctor
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve
import Canon.Lemmas.InfinityCat.RelativeAdjoint.UnitOverBase

/-!
# Lax maps of diagrams of partial orders

A family of monotone maps between the values of two functors to partial orders that is natural up
to an inequality gives a functor of the categories of ordered elements over the base.

## Main definitions and results

* `ComplementaryLemmas.OrderedDiagram.LaxMap` and `ComplementaryLemmas.OrderedDiagram.LaxMap.functor`
* `ComplementaryLemmas.OrderedDiagram.LaxMap.isCoCartesianEdge_map`
* `ComplementaryLemmas.OrderedDiagram.LaxMap.preservesSmallColimits_fibreMap`
-/

universe w u

open CategoryTheory SSet Simplicial InfinityCat

noncomputable section

namespace ComplementaryLemmas.OrderedDiagram

variable {I : Type u} [Category.{0} I]

/-- A family of monotone maps between the values of two functors to partial orders, natural up to an
inequality. -/
structure LaxMap (F G : I ⥤ PartOrd.{u}) where
  /-- The map of the values at `i`. -/
  app (i : I) : F.obj i → G.obj i
  monotone (i : I) : Monotone (app i)
  map_le {i j : I} (f : i ⟶ j) (s : F.obj i) : G.map f (app i s) ≤ app j (F.map f s)

namespace LaxMap

variable {F G : I ⥤ PartOrd.{u}} (v : LaxMap F G)

/-- The functor of the ordered elements. -/
def functor : OrderedElements F ⥤ OrderedElements G :=
  OrderedElements.lift G (OrderedElements.π F) (fun x => v.app x.base x.val)
    fun {_ y} f => (v.map_le f.1 _).trans (v.monotone y.base f.2)

/-- A lax map that is natural at a morphism carries coCartesian edges over it to such edges. -/
theorem isCoCartesianEdge_map {x y : OrderedElements F} (f : x ⟶ y)
    (hf : G.map f.1 (v.app x.base x.val) = v.app y.base (F.map f.1 x.val))
    (h : IsCoCartesianEdge (nerveMap (OrderedElements.π F)) (ComposableArrows.mk₁ f)) :
    IsCoCartesianEdge (nerveMap (OrderedElements.π G))
      (ComposableArrows.mk₁ (v.functor.map f)) :=
  (OrderedElements.isCoCartesianEdge_iff G _).2
    (hf.trans (congrArg (v.app y.base) ((OrderedElements.isCoCartesianEdge_iff F f).1 h)))

/-- The map of the elements over `i`. -/
def fibreFunctor (i : I) : OrderedElements.Fibre F i ⥤ OrderedElements.Fibre G i where
  obj x := ⟨v.app i x.val⟩
  map h := ⟨v.monotone i h.down⟩

/-- The map of the fibres over `i` is the map of the elements over `i`. -/
theorem fibreIso_hom_comp (i : I) :
    (OrderedElements.fibreIso F i).hom ≫
        fibreMap (p := nerveMap (OrderedElements.π F)) (q := nerveMap (OrderedElements.π G))
          (nerveMap v.functor) rfl (nerveEquiv.symm i) =
      nerveMap (v.fibreFunctor i) ≫ (OrderedElements.fibreIso G i).hom := by
  refine (cancel_mono (fibre _ _).ι).1 ?_
  rw [Category.assoc, Category.assoc, OrderedElements.fibreIso_hom_ι]
  refine (congrArg ((OrderedElements.fibreIso F i).hom ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
  rw [← Category.assoc, OrderedElements.fibreIso_hom_ι]
  rfl

/-- **A lax map with right adjoints preserves small colimits over each object.** -/
theorem preservesSmallColimits_fibreMap (i : I) {r : G.obj i → F.obj i}
    (h : GaloisConnection (v.app i) r) :
    PreservesSmallColimits.{w} (fibreMap (p := nerveMap (OrderedElements.π F))
      (q := nerveMap (OrderedElements.π G)) (nerveMap v.functor) rfl (nerveEquiv.symm i)) := by
  let R : OrderedElements.Fibre G i ⥤ OrderedElements.Fibre F i :=
    { obj := fun y => ⟨r y.val⟩
      map := fun k => ⟨h.monotone_u k.down⟩ }
  let a : v.fibreFunctor i ⊣ R := Adjunction.mkOfHomEquiv
    { homEquiv := fun x y =>
        { toFun := fun k => ⟨(h _ _).1 k.down⟩
          invFun := fun k => ⟨(h _ _).2 k.down⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  have := a.leftAdjoint_preservesColimits
  have hv : PreservesSmallColimits.{w} (nerveMap (v.fibreFunctor i)) :=
    preservesSmallColimits_nerveMap _
  rw [(Iso.eq_inv_comp _).2 (v.fibreIso_hom_comp i)]
  exact fun K hK p c hc => (mapsToColimit_of_isIso _ hc).comp fun c' hc' =>
    (hv K hK _ c' hc').comp fun _ => mapsToColimit_of_isIso _

/-- A natural transformation is a lax map. -/
def ofNatTrans (β : F ⟶ G) : LaxMap F G where
  app i := β.app i
  monotone i := (β.app i).hom.monotone
  map_le f s := (ConcreteCategory.congr_hom (β.naturality f) s).ge

/-- The lax map of a natural transformation is natural. -/
theorem map_ofNatTrans (β : F ⟶ G) {i j : I} (f : i ⟶ j) (s : F.obj i) :
    G.map f ((ofNatTrans β).app i s) = (ofNatTrans β).app j (F.map f s) :=
  (ConcreteCategory.congr_hom (β.naturality f) s).symm

variable {v} (hv : ∀ {i j : I} (f : i ⟶ j) (s : F.obj i), G.map f (v.app i s) = v.app j (F.map f s))

/-- The right adjoints of a natural map form a lax map. -/
def ofRightAdjoints {r : ∀ i, G.obj i → F.obj i} (h : ∀ i, GaloisConnection (v.app i) (r i)) :
    LaxMap G F where
  app := r
  monotone i := (h i).monotone_u
  map_le {i j} f t := (h j _ _).1
    ((hv f (r i t)).symm.trans_le ((G.map f).hom.monotone ((h i).l_u_le t)))

variable {r : LaxMap G F} (h : ∀ i, GaloisConnection (v.app i) (r.app i))

/-- The adjunction of the functors of a natural map and of a family of right adjoints. -/
def adjunction : v.functor ⊣ r.functor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x y =>
        { toFun := fun f => ⟨f.1, (h y.base _ _).1 ((hv f.1 x.val).symm.trans_le f.2)⟩
          invFun := fun f => ⟨f.1, (hv f.1 x.val).trans_le ((h y.base _ _).2 f.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

include hv h in
/-- **A family of right adjoints of a natural map is right adjoint relative to the base.** -/
theorem exists_adjunction_isOver : ∃ a : InfinityCat.Adjunction (nerveQCatMap v.functor)
    (nerveQCatMap r.functor),
      a.IsOver (nerveMap (OrderedElements.π F)) (nerveMap (OrderedElements.π G)) := by
  let p : (nerveQCat (OrderedElements F)).obj ⟶ nerve I := nerveMap (OrderedElements.π F)
  have h₁ : InnerFibration p := (OrderedElements.isCoCartesianFibration_nerveMap_π F).1
  have h₂ : InnerFibration ((nerveQCatMap r.functor).hom ≫ p) :=
    (OrderedElements.isCoCartesianFibration_nerveMap_π G).1
  obtain ⟨a, -, ha, -⟩ := exists_adjunction_isOver_of_unit (p := p) (F := nerveQCatMap v.functor)
    (G := nerveQCatMap r.functor) rfl (OrdinaryMonads.nerveQCatAdjunction (adjunction hv h))
      ((nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).trans (nerveHomotopy_id _))
  exact ⟨a, ha⟩

end LaxMap

end ComplementaryLemmas.OrderedDiagram

end
