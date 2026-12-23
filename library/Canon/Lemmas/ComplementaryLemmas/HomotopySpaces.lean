import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.InfinityCat.SpacesEdgeEquivalence
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

/-!
# Functors on the homotopy category of spaces

A functor on Kan complexes that takes equal values on homotopic maps gives a functor on the homotopy
category of the infinity-category of spaces.

## Main definitions and results

* `ComplementaryLemmas.HomotopySpaces`: the homotopy category, with the classes `mapClass` of maps and
  the product `productFunctor`.
* `ComplementaryLemmas.invariantFunctor`: the functor of a homotopy invariant of Kan complexes.
* `ComplementaryLemmas.invariantFunctor_map_mapClass`, `ComplementaryLemmas.invariantFunctor_map_product`: its
  values on maps and on products of maps.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory InfinityCat
open InfinityCat.SpacesProduct (edgeOfHom map_app_vertexOf tensor tensorMap edgeOfHom_tensorMap
  exists_edgeOfHom_eq exists_vertexOf_eq)

noncomputable section

namespace ComplementaryLemmas

/-- The homotopy category of the infinity-category of spaces. -/
abbrev HomotopySpaces : Type (u + 1) :=
  ((SSet.truncation 2).obj SSet.infinityCategoryOfSpaces.{u}).HomotopyCategory

/-- The product of spaces, as a functor on the homotopy category. -/
def productFunctor : HomotopySpaces.{u} × HomotopySpaces.{u} ⥤ HomotopySpaces.{u} :=
  SSet.Truncated.HomotopyCategory.BinaryProduct.inverse _ _ ⋙
    SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map SpacesProduct.map.{u})

/-- The class of a map of Kan complexes in the homotopy category of spaces. -/
abbrev mapClass {X Y : InfinityCat.Kan.{u}} (f : X.obj ⟶ Y.obj) :
    homotopyObj (CoherentNerve.vertexOf X) ⟶ homotopyObj (CoherentNerve.vertexOf Y) :=
  homotopyHom (edgeOfHom (ObjectProperty.homMk f))

/-- Equal edges between equal vertices have the same class. -/
theorem homotopyHom_comp_eqToHom {S : SSet.{u}} {p p' q q' : S _⦋0⦌} (hp : p = p') (hq : q = q')
    (e : SSet.Edge p q) (e' : SSet.Edge p' q') (h : e.edge = e'.edge) :
    homotopyHom e ≫ eqToHom (congrArg homotopyObj hq) =
      eqToHom (congrArg homotopyObj hp) ≫ homotopyHom e' := by
  subst hp hq
  obtain rfl := SSet.Edge.ext h
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The product of the classes of two edges is the class of their product. -/
theorem productFunctor_map_homotopyHom {x x' y y' : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    (a : SSet.Edge x x') (b : SSet.Edge y y')
    (m : SSet.Edge (SpacesProduct.map.{u}.app _ (x, y)) (SpacesProduct.map.{u}.app _ (x', y')))
    (hm : m.edge = SpacesProduct.map.{u}.app _ (a.edge, b.edge)) :
    productFunctor.map (Prod.mkHom (homotopyHom a) (homotopyHom b)) = homotopyHom m := by
  refine (congrArg (SSet.Truncated.mapHomotopyCategory
    ((SSet.truncation 2).map SpacesProduct.map.{u})).map
      (SSet.Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_homMk
        a.toTruncated b.toTruncated)).trans ?_
  refine congrArg SSet.Truncated.HomotopyCategory.homMk (SSet.Truncated.Edge.ext ?_)
  exact hm.symm

section Maps

variable {X X' Y Y' : InfinityCat.Kan.{u}}

/-- The edge of the product of two maps. -/
def productEdge (f : X.obj ⟶ X'.obj) (g : Y.obj ⟶ Y'.obj) : SSet.Edge
    (SpacesProduct.map.{u}.app _ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y))
    (SpacesProduct.map.{u}.app _ (CoherentNerve.vertexOf X', CoherentNerve.vertexOf Y')) :=
  let t : tensor X Y ⟶ tensor X' Y' :=
    tensorMap (ObjectProperty.homMk f) (ObjectProperty.homMk g)
  SSet.Edge.mk (edgeOfHom t).edge ((edgeOfHom t).src_eq.trans (map_app_vertexOf X Y).symm)
    ((edgeOfHom t).tgt_eq.trans (map_app_vertexOf X' Y').symm)

/-- The product of the classes of two maps is the class of their product. -/
theorem productFunctor_map_mapClass (f : X.obj ⟶ X'.obj) (g : Y.obj ⟶ Y'.obj) :
    productFunctor.map (Prod.mkHom (mapClass f) (mapClass g)) = homotopyHom (productEdge f g) :=
  productFunctor_map_homotopyHom _ _ _ (edgeOfHom_tensorMap _ _)

end Maps

/-- Every object of the homotopy category of spaces is that of a Kan complex. -/
theorem exists_homotopyObj_eq (x : HomotopySpaces.{u}) :
    ∃ X : InfinityCat.Kan.{u}, homotopyObj (CoherentNerve.vertexOf X) = x := by
  obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective x
  obtain ⟨X, rfl⟩ := exists_vertexOf_eq x
  exact ⟨X, rfl⟩

/-- Every morphism of the homotopy category of spaces is the class of a map. -/
theorem exists_mapClass_eq {X Y : InfinityCat.Kan.{u}}
    (a : homotopyObj (CoherentNerve.vertexOf X) ⟶ homotopyObj (CoherentNerve.vertexOf Y)) :
    ∃ f : X.obj ⟶ Y.obj, mapClass f = a := by
  have : SSet.Quasicategory SSet.infinityCategoryOfSpaces.{u} :=
    CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨f, rfl⟩ := exists_edgeOfHom_eq e
  exact ⟨f.hom, rfl⟩

/-! ### Homotopy invariants -/

/-- The Kan complex of an object of the homotopy category of spaces. -/
abbrev kanOf (x : HomotopySpaces.{u}) : InfinityCat.Kan.{u} :=
  vertexKan x.as.as

variable {D : Type (u + 1)} [Category.{u} D] {P : InfinityCat.Kan.{u} ⥤ D}
  (hP : ∀ ⦃X Y : InfinityCat.Kan.{u}⦄ (f g : X ⟶ Y), SSet.Homotopy f.hom g.hom →
    P.map f = P.map g)

include hP in
/-- A homotopy invariant is constant on the edges of mapping spaces. -/
theorem isConstantOnEdges_of_homotopy : CoherentNerve.IsConstantOnEdges P := fun _ _ e =>
  hP _ _ (nonempty_homotopy_of_edge e).some

/-- The map from the infinity-category of spaces of a homotopy invariant. -/
def spacesToNerve : SSet.infinityCategoryOfSpaces.{u} ⟶ nerve D where
  app d := ↾fun S => CoherentNerve.toNerveApp (isConstantOnEdges_of_homotopy hP) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality (isConstantOnEdges_of_homotopy hP) g.unop S

/-- The functor on the homotopy category of spaces of a map to a nerve. -/
def spacesToNerveFunctor : HomotopySpaces.{u} ⥤ D :=
  let φ := (SSet.truncation 2).map (spacesToNerve hP)
  SSet.Truncated.HomotopyCategory.lift (fun x => nerveEquiv (φ.app _ x))
    (fun e => nerve.homEquiv (SSet.Edge.ofTruncated (e.map φ)))
    (fun x => by simpa using! nerve.homEquiv_id (φ.app _ x))
      (fun h => nerve.homEquiv_comp (h.map φ))

/-- The functor on the homotopy category of spaces of a homotopy invariant of Kan complexes. -/
def invariantFunctor : HomotopySpaces.{u} ⥤ D where
  obj x := P.obj (kanOf x)
  map f := (spacesToNerveFunctor hP).map f
  map_id := (spacesToNerveFunctor hP).map_id
  map_comp := (spacesToNerveFunctor hP).map_comp

/-- The value on the class of an edge that is the edge of a map. -/
theorem invariantFunctor_map_homotopyHom {x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    (e : SSet.Edge x y) (f : vertexKan x ⟶ vertexKan y) (h : e.edge = (edgeOfHom f).edge) :
    (invariantFunctor hP).map (homotopyHom e) = P.map f := by
  refine (Category.id_comp _).trans (nerve.homEquiv.symm.injective
    ((nerve.homEquiv.symm_apply_apply _).trans (SSet.Edge.ext ?_)))
  refine (congrArg ((spacesToNerve hP).app _) h).trans ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_of_homotopy hP) 1
    (ComposableArrows.mk₁ f)).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {X X' Y Y' : InfinityCat.Kan.{u}}

/-- The value on the class of a map. -/
theorem invariantFunctor_map_mapClass (f : X.obj ⟶ Y.obj) :
    (invariantFunctor hP).map (mapClass f) = P.map (ObjectProperty.homMk f) :=
  let φ : X ⟶ Y := ObjectProperty.homMk f
  invariantFunctor_map_homotopyHom hP (edgeOfHom φ) φ rfl

/-- The value on the product of the classes of two maps. -/
theorem invariantFunctor_map_product (f : X.obj ⟶ X'.obj) (g : Y.obj ⟶ Y'.obj) :
    (invariantFunctor hP).map (productFunctor.map (Prod.mkHom (mapClass f) (mapClass g))) =
      P.map (tensorMap (ObjectProperty.homMk f) (ObjectProperty.homMk g)) :=
  (congrArg (invariantFunctor hP).map (productFunctor_map_mapClass f g)).trans
    (invariantFunctor_map_homotopyHom hP (productEdge f g)
      (tensorMap (ObjectProperty.homMk f) (ObjectProperty.homMk g)) rfl)

end ComplementaryLemmas
