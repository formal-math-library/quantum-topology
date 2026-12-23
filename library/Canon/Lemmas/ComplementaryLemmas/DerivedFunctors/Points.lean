import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Basic
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Fibres
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Direct image with compact support on groupoids of points

For a map of groupoids which factors as a full inclusion followed by a faithful functor with finite
fibres, extension by zero followed by the derived direct image is left adjoint to restriction. The
points of sheaves and stacks over an object of a site are such groupoids.
-/

open CategoryTheory Limits Opposite

universe w w' u v

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

section Finite

variable (k : Type w) [Field k] [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)]
  {O W Y : Cat.{w, w}} [IsGroupoid W] [IsGroupoid Y] (p : W ⥤ Y) [p.Faithful]
  (hp : ∀ y, Finite (Fibre p y))

/-- Along a faithful functor of groupoids with finite fibres the derived direct image is left
adjoint to restriction. -/
def lowerStarAdj' : lowerStar k p ⊣ restrict k p :=
  have (y : Y) : Fintype (Fibre p y) := have := hp y; Fintype.ofFinite _
  have := (sectionsAdj k p).right_adjoint_additive
  have := (sectionsAdj k p).rightAdjoint_preservesLimits
  have := (sectionsAdj' k p).leftAdjoint_preservesColimits
  (sectionsAdj' k p).mapDerived.ofNatIsoLeft
    ((sectionsAdj k p).mapDerived.rightAdjointUniq (lowerStarAdj k p))

/-- Extension by zero along `j` followed by the direct image along a map `p` with finite fibres is
left adjoint to restriction along `p ∘ j`. -/
def compactSupportAdj (j : O ⥤ W) [PreservesFiniteLimits (j.lan : (O ⥤ ModuleCat.{w} k) ⥤ _)]
    (g : O ⥤ Y) (e : j ⋙ p ≅ g) : lowerShriek k j ⋙ lowerStar k p ⊣ restrict k g :=
  ((lowerShriekAdj k j).comp (lowerStarAdj' k p hp)).ofNatIsoRight (restrictComp k j p g e).symm

end Finite

/-- The groupoid of points of a presheaf of categories over an object `c` of the site. -/
def points {C : Type u} [Category.{v} C] (c : C) : (Cᵒᵖ ⥤ Cat.{v, v}) ⥤ Cat.{v, v} where
  obj X := Cat.of (Core (X.obj (op c)))
  map f := (f.app (op c)).toFunctor.core.toCatHom

variable {C : Type u} [Category.{v} C] (c : C)

instance (X : Cᵒᵖ ⥤ Cat.{v, v}) : IsGroupoid ((points c).obj X) :=
  inferInstanceAs (IsGroupoid (Core (X.obj (op c))))

/-- The points of a sheaf form a discrete groupoid. -/
lemma isDiscrete_points (F : Cᵒᵖ ⥤ Type v) : IsDiscrete ((points c).obj (F ⋙ typeToCat)) where
  subsingleton _ _ := ⟨fun _ _ =>
    Core.hom_ext ((IsDiscrete.subsingleton (C := Discrete (F.obj (op c))) _ _).elim _ _)⟩
  eq_of_hom {X Y} f := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    exact congrArg Core.mk (IsDiscrete.eq_of_hom (C := Discrete (F.obj (op c))) f.iso.hom)

/-- Maps from a sheaf to a stack are faithful on points. -/
lemma faithful_points_map {F : Cᵒᵖ ⥤ Type v} {X : Cᵒᵖ ⥤ Cat.{v, v}} (g : F ⋙ typeToCat ⟶ X) :
    ((points c).map g).toFunctor.Faithful where
  map_injective _ := ((isDiscrete_points c F).subsingleton _ _).elim _ _

/-- The points of a subsheaf are a full subgroupoid. -/
lemma full_points_ι {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F) :
    ((points c).map (Functor.whiskerRight U.ι typeToCat)).toFunctor.Full where
  map_surjective {x y} f := by
    obtain ⟨⟨x⟩⟩ := x
    obtain ⟨⟨y⟩⟩ := y
    obtain rfl := Subtype.ext (show x.1 = y.1 from Discrete.eq_of_hom f.iso.hom)
    exact ⟨𝟙 _, ((isDiscrete_points c F).subsingleton _ _).elim _ _⟩

/-- The extension by zero from the points of a subsheaf is exact. -/
lemma preservesFiniteLimits_points_ι (k : Type v) [Field k] {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F) :
    PreservesFiniteLimits (((points c).map (Functor.whiskerRight U.ι typeToCat)).toFunctor.lan :
      (_ ⥤ ModuleCat.{v} k) ⥤ _) :=
  have := full_points_ι c U
  have := faithful_points_map c (Functor.whiskerRight U.ι typeToCat)
  preservesFiniteLimits_lan k _ fun f => ⟨_, ⟨asIso f⟩⟩

end ComplementaryLemmas.DerivedFunctors
