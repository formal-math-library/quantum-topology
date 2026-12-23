import Canon.Lemmas.DerivedGeometry.Postnikov.UnderDiagram

/-!
# Cones of algebras under a given one

A cone of algebras and a map from `A` to its apex give a diagram of algebras under `A` on the shape
with the apex added.  So a section of a left fibration over the algebras under `A` restricts to a
map out of the cone.

## Main definitions

* `DerivedGeometry.coneUnder`: the diagram, with `coneUnderApexIso`.
* `DerivedGeometry.coneUnderSection`: the restricted section.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat
open SSet (leftFibrations hoObj edgeClass)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} {J : Type} [SmallCategory J]
  {D : J ⥤ CommDGAlgCat.{u} k}

/-- A cone with a map to its apex, as a diagram of algebras under `A`. -/
def coneUnder (c : Cone D) (a : A ⟶ c.pt) : WithInitial J ⥤ Under A where
  obj x := Under.mk (a ≫ (coneFunctor c).map (WithInitial.starInitial.to x))
  map f := Under.homMk ((coneFunctor c).map f) ((Category.assoc _ _ _).trans
    (congrArg (a ≫ ·) (((coneFunctor c).map_comp _ _).symm.trans
      (congrArg (coneFunctor c).map (WithInitial.starInitial.hom_ext _ _)))))
  map_id x := Under.UnderMorphism.ext ((coneFunctor c).map_id x)
  map_comp f g := Under.UnderMorphism.ext ((coneFunctor c).map_comp f g)

/-- The apex of the diagram. -/
abbrev coneUnderApex (c : Cone D) (a : A ⟶ c.pt) : Under A :=
  (coneUnder c a).obj WithInitial.star

/-- The objects of the diagram over the shape. -/
abbrev coneUnderObj (c : Cone D) (a : A ⟶ c.pt) (j : J) : Under A :=
  (coneUnder c a).obj (WithInitial.of j)

/-- The legs of the diagram. -/
abbrev coneUnderLeg (c : Cone D) (a : A ⟶ c.pt) (j : J) :
    coneUnderApex c a ⟶ coneUnderObj c a j :=
  (coneUnder c a).map (WithInitial.starInitial.to (WithInitial.of j))

/-- The maps of the diagram over the shape. -/
abbrev coneUnderMap (c : Cone D) (a : A ⟶ c.pt) {i j : J} (f : i ⟶ j) :
    coneUnderObj c a i ⟶ coneUnderObj c a j :=
  (coneUnder c a).map (WithInitial.incl.map f)

/-- The apex is the algebra of the given map. -/
def coneUnderApexIso (c : Cone D) (a : A ⟶ c.pt) : Under.mk a ≅ coneUnderApex c a :=
  Under.isoMk (Iso.refl _) (congrArg (a ≫ ·) (((coneFunctor c).map_id _).symm.trans
    (congrArg (coneFunctor c).map (WithInitial.starInitial.hom_ext _ _))))

variable [Algebra ℚ k] {Q : Over (animatedAlgebras k : SSet.{u + 1})}

/-- The restriction of a section over the algebras under `A` to a cone. -/
def coneUnderSection (σ : Over.mk (underDiagram A) ⟶ Q) (c : Cone D) (a : A ⟶ c.pt) :
    Over.mk (resolvedDiagram (coneFunctor c)) ⟶ Q :=
  Over.homMk (nerveMap
      (AsSmall.down ⋙ coneUnder c a ⋙ AsSmall.up :
        AsSmall.{u + 1} (WithInitial J) ⥤ AsSmall.{u + 1} (Under A)) ≫ σ.left) (by
    rw [Category.assoc]
    exact (congrArg (nerveMap _ ≫ ·) (Over.w σ)).trans
      (resolvedDiagram_eq_underDiagram (coneUnder c a)).symm)

/-- The values of the restricted section on the shape. -/
theorem coneUnderSection_app (σ : Over.mk (underDiagram A) ⟶ Q) (c : Cone D) (a : A ⟶ c.pt)
    (x : WithInitial J) :
    (coneUnderSection σ c a).left.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj x)) =
      underPoint σ ((coneUnder c a).obj x) :=
  congrArg (fun v => σ.left.app _ v) (ComposableArrows.ext₀ rfl)

/-- The values of the restricted section on arrows. -/
theorem coneUnderSection_app_edge (σ : Over.mk (underDiagram A) ⟶ Q) (c : Cone D) (a : A ⟶ c.pt)
    {x y : WithInitial J} (f : x ⟶ y) :
    (coneUnderSection σ c a).left.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f)) =
      ((underEdge ((coneUnder c a).map f)).map σ.left).edge :=
  congrArg (fun v => σ.left.app (op ⦋1⦌) v)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end DerivedGeometry

end
