/-
Maps from action prestacks to presheaves of sets.
-/
import Canon.AlgebraicGeometry.Stack.ActionPrestack
import Canon.Lemmas.Manifold.InclusionSite
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Over

/-!
# Invariant maps to presheaves of sets

An invariant map of presheaves from the points of `X` to a presheaf of sets `P` gives a map from
the action prestack to the discrete categories on `P`.

* `AlgebraicGeometry.discreteQuotientMap`: the map of prestacks.
* `AlgebraicGeometry.pointPresheaf`, `AlgebraicGeometry.nonemptyPresheaf`: two targets.
-/

universe u

open CategoryTheory Limits Bicategory Opposite CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X] {P : (Over S)ᵒᵖ ⥤ Type u}

/-- Morphisms of a discrete category between equal objects are equal. -/
theorem discrete_hom_heq {α : Type*} {a b a' b' : Discrete α} (h : a = a') (h' : b = b')
    (f : a ⟶ b) (g : a' ⟶ b') : HEq f g := by
  subst h h'
  exact heq_of_eq (Subsingleton.elim f g)

/-- A map of presheaves on the points of `X` that is constant on orbits, as a map from the
action prestack to the discrete categories on the presheaf. -/
def discreteQuotientMap (p : yoneda.obj X ⟶ P)
    (hp : ∀ ⦃T : Over S⦄ (g : T ⟶ G) (x : T ⟶ X), p.app (op T) (g • x) = p.app (op T) x) :
    Pseudofunctor.StrongTrans (actionPrestack.{u} G X)
      (P ⋙ typeToCat.{u}).toPseudofunctor' where
  app T := (show ActionPoint.{u} G X T.as.unop ⥤ Discrete (P.obj T.as) from
    { obj := fun x => ⟨p.app T.as x.point.down⟩
      map := fun {x y} g => eqToHom (Discrete.ext (by
        rw [← g.2]
        exact (hp g.1 _).symm))
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }).toCatHom
  naturality f := eqToIso (by
    obtain ⟨f⟩ := f
    ext1
    have h0 : ∀ x : ActionPoint.{u} G X _, _ = _ :=
      fun x => congrArg Discrete.mk (NatTrans.naturality_apply p f x.point.down)
    exact Functor.hext h0 fun x y g => discrete_hom_heq (h0 x) (h0 y) _ _)
  naturality_naturality _ := by
    ext : 2
    funext x
    exact Pseudofunctor.typeToCat_hom_eq _ _
  naturality_id _ := by
    ext : 2
    funext x
    exact Pseudofunctor.typeToCat_hom_eq _ _
  naturality_comp _ _ := by
    ext : 2
    funext x
    exact Pseudofunctor.typeToCat_hom_eq _ _

/-- The value of the map at a point. -/
theorem discreteQuotientMap_obj (p : yoneda.obj X ⟶ P)
    (hp : ∀ ⦃T : Over S⦄ (g : T ⟶ G) (x : T ⟶ X), p.app (op T) (g • x) = p.app (op T) x)
    {T : Over S} (x : T ⟶ X) :
    (((discreteQuotientMap p hp).app (.mk (op T))).toFunctor.obj (.of x)).as = p.app (op T) x :=
  rfl

section Point

variable (G X)

/-- The presheaf of sets with one section over every scheme. -/
abbrev pointPresheaf (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ Type u :=
  (Functor.const _).obj PUnit

/-- The point is a sheaf. -/
theorem isSheaf_pointPresheaf :
    Presieve.IsSheaf (Scheme.etaleTopology.over S) (pointPresheaf S) :=
  fun _ _ _ _ _ => ⟨PUnit.unit, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The map from the points of `X` to the point. -/
def toPointPresheaf : yoneda.obj X ⟶ pointPresheaf S where
  app _ := TypeCat.ofHom fun _ => PUnit.unit

/-- The map from the action groupoids of `G` on `X` to the point. -/
def toPoint : Pseudofunctor.StrongTrans (actionPrestack.{u} G X)
    (pointPresheaf S ⋙ typeToCat.{u}).toPseudofunctor' :=
  discreteQuotientMap (toPointPresheaf X) fun _ _ _ => rfl

/-- The points of a scheme that is étale and surjective over `S` cover every `S`-scheme. -/
theorem imageSieve_toPointPresheaf_mem [Etale X.hom] [Surjective X.hom] (T : Over S) :
    Presheaf.imageSieve (toPointPresheaf X) (PUnit.unit : (pointPresheaf S).obj (op T)) ∈
      (Scheme.etaleTopology.over S) T := by
  rw [GrothendieckTopology.mem_over_iff]
  refine Scheme.mem_grothendieckTopology_iff.2
    ⟨Scheme.Cover.mkOfCovers PUnit (fun _ => pullback T.hom X.hom) (fun _ => pullback.fst _ _)
      (fun t => ⟨⟨⟩, (pullback.fst T.hom X.hom).surjective t⟩), ?_⟩
  rintro _ _ ⟨⟨⟩⟩
  exact (Sieve.overEquiv_iff _ _).2
    ⟨Over.homMk (pullback.snd T.hom X.hom) pullback.condition.symm, rfl⟩

/-- The presheaf with one section over the schemes to which `X` has points and none over the
others. -/
def nonemptyPresheaf : (Over S)ᵒᵖ ⥤ Type u where
  obj T := ULift.{u} (PLift (Nonempty (T.unop ⟶ X)))
  map f := TypeCat.ofHom fun h => ⟨⟨h.down.down.map (f.unop ≫ ·)⟩⟩

/-- A point of `X` gives the section. -/
def toNonempty : yoneda.obj X ⟶ nonemptyPresheaf X where
  app _ := TypeCat.ofHom fun x => ⟨⟨⟨x⟩⟩⟩

end Point

/-- The discrete categories on the values of a presheaf of sets are groupoids. -/
theorem isGroupoid_typeToCat (P : (Over S)ᵒᵖ ⥤ Type u) (T : Over S) :
    IsGroupoid ((P ⋙ typeToCat.{u}).toPseudofunctor'.obj (.mk (op T))) :=
  ⟨fun {a b} f => by
    change Discrete _ at a b
    exact ⟨⟨eqToHom (Discrete.ext (Discrete.eq_of_hom f).symm),
      Pseudofunctor.typeToCat_hom_eq _ _, Pseudofunctor.typeToCat_hom_eq _ _⟩⟩⟩

end AlgebraicGeometry
