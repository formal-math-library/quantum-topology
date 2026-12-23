import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R]

/-- The *formal affine line* `Â¹_R = Spf R[[t]]`, as a pointed functor on discrete `R`-algebras:
`A ↦ Nil(A)`, the continuous `R`-algebra maps `R[[t]] → A` (`A` discrete) recorded by the image
of `t`, pointed at `0`, the vanishing locus of `t`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 5.3.1, p. 234.
Catalogue: ht-con-formal-affine-line. -/
def formalAffineLine : CommAlgCat.{u} R ⥤ Pointed.{u} where
  obj A := ⟨nilradical (A : Type u), 0⟩
  map f := ⟨fun x => ⟨f.hom x.1, mem_nilradical.2 ((mem_nilradical.1 x.2).map f.hom)⟩,
    Subtype.ext (map_zero f.hom)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {R}

/-- A *coordinate* on a functor `G` to abelian groups, defined on a category `C` of `R`-algebras
`X : C ⥤ CommAlgCat R`: an isomorphism of pointed formal hyperplanes `G ≅ Â¹`. This is a natural
bijection `G(c) ≃ Nil(X c)` sending `0` to the base point `0`. For `X = 𝟭` it is a coordinate on a
formal group `G` over `R`; equivalently, an element `t ∈ O_G(-e)` whose image generates `ω_G`.
See more: Lurie, Elliptic Cohomology II: Orientations, §5.3.2, p. 235.
Catalogue: ht-def-coordinate-on-a-formal-group-2. -/
@[ext]
structure FormalGroupCoordinate {C : Type*} [Category C] (X : C ⥤ CommAlgCat.{u} R)
    (G : C ⥤ AddCommGrpCat.{u}) where
  /-- The components `G(c) → Â¹(X c) = Nil(X c)`. -/
  toFun (c : C) : G.obj c → (formalAffineLine R).obj (X.obj c)
  /-- Each component is a bijection. -/
  bijective (c : C) : Function.Bijective (toFun c)
  /-- Naturality in `c`. -/
  naturality {c c' : C} (f : c ⟶ c') (x : G.obj c) :
    toFun c' (G.map f x) = ((formalAffineLine R).map (X.map f)).toFun (toFun c x)
  /-- The zero section of `G` goes to the base point of `Â¹`. -/
  map_zero (c : C) : toFun c 0 = ((formalAffineLine R).obj (X.obj c)).point

variable (R)

/-- A *coordinatized formal group* over `R`: a pair `(G, t)` of a functor `G` from discrete
`R`-algebras to abelian groups and a coordinate `t : G ≅ Â¹`. Having a coordinate makes `G` a
1-dimensional formal group.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 5.3.5, p. 235.
Catalogue: ht-def-coordinatized-formal-group. -/
structure FormalGroupWithCoordinate where
  /-- The formal group `G`. -/
  toFunctor : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}
  /-- The coordinate `t` on `G`. -/
  coordinate : FormalGroupCoordinate (𝟭 (CommAlgCat.{u} R)) toFunctor

variable {R}

/-- `Coord(G)`, the functor of coordinates of `G`: an `R`-algebra `A` goes to the type of
coordinates on the base change `G_A`, the restriction of `G` to `A`-algebras `Under A ≌ CAlg_A`.
A map `A → A'` base-changes a coordinate along `Under.map : Under A' ⥤ Under A`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 5.3.11, p. 238.
Catalogue: ht-not-coord-g-functor-of-coordinates. -/
def coordinateFunctor (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) :
    CommAlgCat.{u} R ⥤ Type (u + 1) where
  obj A := FormalGroupCoordinate (Under.forget A) (Under.forget A ⋙ G)
  map {A A'} φ := TypeCat.ofHom fun t =>
    { toFun := fun B => t.toFun ((Under.map φ).obj B)
      bijective := fun B => t.bijective _
      naturality := fun f x => t.naturality ((Under.map φ).map f) x
      map_zero := fun B => t.map_zero _ }
  map_id A := ConcreteCategory.hom_ext _ _ fun t => FormalGroupCoordinate.ext <|
    funext fun B => funext fun x => by
      have h := t.naturality (Under.homMk (𝟙 B.right) : (Under.map (𝟙 A)).obj B ⟶ B) x
      change t.toFun B (G.map (𝟙 B.right) x) =
        ((formalAffineLine R).map (𝟙 B.right)).toFun (t.toFun ((Under.map (𝟙 A)).obj B) x) at h
      have e1 : G.map (𝟙 B.right) x = x :=
        by simp only [CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id, AddMonoidHom.coe_id]; rfl
      have e2 : ∀ y, ((formalAffineLine R).map (𝟙 B.right)).toFun y = y := fun y =>
        by simp only [CategoryTheory.Functor.map_id, Pointed.Hom.id_toFun', id_eq]
      exact (e2 _).symm.trans (h.symm.trans (congrArg (t.toFun B) e1))
  map_comp {A A' A''} φ ψ := ConcreteCategory.hom_ext _ _ fun t => FormalGroupCoordinate.ext <|
    funext fun B => funext fun x => by
      have h := t.naturality (Under.homMk (𝟙 B.right) :
        (Under.map (φ ≫ ψ)).obj B ⟶ (Under.map φ).obj ((Under.map ψ).obj B)) x
      change t.toFun ((Under.map φ).obj ((Under.map ψ).obj B)) (G.map (𝟙 B.right) x) =
        ((formalAffineLine R).map (𝟙 B.right)).toFun (t.toFun ((Under.map (φ ≫ ψ)).obj B) x) at h
      have e1 : G.map (𝟙 B.right) x = x :=
        by simp only [CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id, AddMonoidHom.coe_id]; rfl
      have e2 : ∀ y, ((formalAffineLine R).map (𝟙 B.right)).toFun y = y := fun y =>
        by simp only [CategoryTheory.Functor.map_id, Pointed.Hom.id_toFun', id_eq]
      exact (e2 _).symm.trans (h.symm.trans (congrArg (t.toFun _) e1))

end AlgebraicGeometry
