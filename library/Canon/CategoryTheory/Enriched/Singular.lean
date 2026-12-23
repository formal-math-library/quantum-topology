import Canon.CategoryTheory.Enriched.Diagram
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The singular simplicial category of a topological category

For a category `C` enriched in topological spaces, `Sing(C)` is the simplicial category with the
objects of `C` and the simplicial sets `Sing(Map_C(c, d))` of morphisms
(`SingularSimplicialCategory.enrichedCategory`); a topological functor `F : C → Top` gives the
simplicial functor `Sing(F) : Sing(C) → sSet` with values `Sing(F c)` (`TopEnrichedDiagram.sing`).
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-- An `n`-simplex of `Sing(X) × Sing(Y)` is a pair of continuous maps `a : |Δⁿ| → X`,
`b : |Δⁿ| → Y`; the comparison with `Sing(X × Y)` sends it to the map `s ↦ (a s, b s)`. -/
theorem TopCat.toSSet_μ_app_down (X Y : TopCat.{v}) (n : SimplexCategoryᵒᵖ)
    (p : (TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y).obj n) :
    ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app n p).down = lift p.1.down p.2.down := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst]
    exact congrArg (fun φ : _ ⟶ TopCat.toSSet.obj X => (φ.app n p).down)
      (Functor.Monoidal.μ_fst TopCat.toSSet X Y)
  · rw [lift_snd]
    exact congrArg (fun φ : _ ⟶ TopCat.toSSet.obj Y => (φ.app n p).down)
      (Functor.Monoidal.μ_snd TopCat.toSSet X Y)

namespace CategoryTheory

/-- The objects of the simplicial category `Sing(C)` of a topological category `C`: those of
`C`. -/
def SingularSimplicialCategory (C : Type u) : Type u := C

/-- The singular simplicial category `Sing(C)` of a topological category `C`, a category
enriched in topological spaces: the simplicial category with the objects of `C` in which the
simplicial set of morphisms from `c` to `d` is `Sing(Map_C(c, d))`, the singular simplicial set
of the space of morphisms, whose `n`-simplices are the continuous maps `|Δⁿ| → Map_C(c, d)`.
The composition is `Sing(Map_C(c, d)) × Sing(Map_C(d, e)) → Sing(Map_C(c, d) × Map_C(d, e)) →
Sing(Map_C(c, e))`: the comparison map of the singular functor, which preserves products,
followed by the singular functor applied to the composition of `C`. The identity of `c` is the
vertex of `Sing(Map_C(c, c))` at the identity of `c`, as a map from the point `Δ⁰`.

See more: lurie-ha p.775
See more: lurie-ha p.775
Convention: a topological category is a type with Mathlib's `EnrichedCategory TopCat`, over all topological spaces with the cartesian product; composition is written in diagrammatic order, `Map(c, d) × Map(d, e) → Map(c, e)`. -/
noncomputable instance SingularSimplicialCategory.enrichedCategory (C : Type u)
    [EnrichedCategory TopCat.{v} C] : EnrichedCategory SSet.{v} (SingularSimplicialCategory C) where
  Hom c d := TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) c d)
  id c := Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat.{v} (C := C) c)
  comp c d e := Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫
    TopCat.toSSet.map (eComp TopCat.{v} (C := C) c d e)
  id_comp c d :=
    EnrichedCategory.id_comp (V := SSet.{v}) (C := TransportEnrichment TopCat.toSSet.{v} C) c d
  comp_id c d :=
    EnrichedCategory.comp_id (V := SSet.{v}) (C := TransportEnrichment TopCat.toSSet.{v} C) c d
  assoc a b c d :=
    EnrichedCategory.assoc (V := SSet.{v}) (C := TransportEnrichment TopCat.toSSet.{v} C) a b c d

namespace TopEnrichedDiagram

variable {C : Type u} [EnrichedCategory TopCat.{v} C] (F : TopEnrichedDiagram.{v} C)

/-- The map `Sing(Map_C(c, d)) × Sing(F c) → Sing(F d)` of simplicial sets: a pair of
`n`-simplices is a simplex of `Map_C(c, d) × F c`, and the action of `F` is applied to it. -/
noncomputable def singAct (c d : C) :
    TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{v}) c d) ⊗ TopCat.toSSet.obj (F.obj c) ⟶
      TopCat.toSSet.obj (F.obj d) :=
  Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map (F.act c d)

/-- On `n`-simplices `σ : |Δⁿ| → Map_C(c, d)` and `x : |Δⁿ| → F c`, the map `singAct` gives the
simplex `s ↦ σ s · x s` of `F d`. -/
theorem singAct_app_down (c d : C) (n : SimplexCategoryᵒᵖ)
    (p : (TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{v}) c d) ⊗
      TopCat.toSSet.obj (F.obj c)).obj n) :
    ((F.singAct c d).app n p).down = lift p.1.down p.2.down ≫ F.act c d :=
  congrArg (· ≫ F.act c d) (TopCat.toSSet_μ_app_down _ _ n p)

/-- The unit law of the action, for a family of points of `F c` parametrised by a space `T`. -/
theorem lift_eId_act (c : C) {T : TopCat.{v}} (s : T ⟶ 𝟙_ TopCat.{v}) (y : T ⟶ F.obj c) :
    lift (s ≫ eId TopCat.{v} c) y ≫ F.act c c = y := by
  rw [← lift_whiskerRight, Category.assoc, F.act_id, lift_leftUnitor_hom]

/-- The composition law of the action, for families of morphisms and of points parametrised by
a space `T`. -/
theorem lift_eComp_act (c d e : C) {T : TopCat.{v}}
    (a : T ⟶ EnrichedCategory.Hom (V := TopCat.{v}) c d)
    (b : T ⟶ EnrichedCategory.Hom (V := TopCat.{v}) d e) (y : T ⟶ F.obj c) :
    lift (lift a b ≫ eComp TopCat.{v} c d e) y ≫ F.act c e =
      lift b (lift a y ≫ F.act c d) ≫ F.act d e := by
  rw [← lift_whiskerRight, Category.assoc, F.act_comp, ← Category.assoc,
    lift_whiskerRight, lift_braiding_hom, ← Category.assoc, lift_lift_associator_hom,
    ← Category.assoc, lift_whiskerLeft]

/-- The simplicial functor `Sing(F) : Sing(C) → sSet` of a topological functor `F : C → Top` on
a topological category `C`, from the singular simplicial category `Sing(C)` to simplicial sets.

It sends an object `c` to `Sing(F c)`, the singular simplicial set of the space `F c`. On
morphisms it sends an `n`-simplex `σ : |Δⁿ| → Map_C(c, d)` of `Sing(Map_C(c, d))` to the
`n`-simplex of the simplicial set of maps from `Sing(F c)` to `Sing(F d)` which takes an
`m`-simplex `x : |Δᵐ| → F c`, over `θ : [m] → [n]`, to the `m`-simplex `s ↦ σ (θ s) · x s` of
`F d`, where `φ · y` is the action of the morphism `φ` on the point `y`: the singular functor
applied to the adjoint `|Δⁿ| × F c → F d` of `F ∘ σ`.

Here `Top` is the category of all topological spaces, with the cartesian product, and `sSet` is
enriched in itself by its simplicial sets of maps.
See more: lurie-ha p.775
See more: lurie-ha p.775
Convention: a topological functor `F : C → Top` is taken in action form, as a `TopEnrichedDiagram`: jointly continuous maps `Map_C(c, d) × F c → F d` for the product topology, unital and compatible with composition. -/
noncomputable def sing : EnrichedFunctor SSet.{v} (SingularSimplicialCategory C) SSet.{v} where
  obj c := TopCat.toSSet.obj (F.obj c)
  map c d := (Functor.functorHomEquiv _ _ _).symm
    ((Functor.homObjEquiv _ _ _).symm ((β_ _ _).hom ≫ F.singAct c d))
  map_id c := by
    ext n u
    refine Functor.functorHom_ext fun m f => ?_
    ext x
    refine ULift.down_injective ((F.singAct_app_down c c m _).trans ?_)
    exact F.lift_eId_act c (SimplexCategory.toTop.map f.unop ≫
      ((Functor.LaxMonoidal.ε TopCat.toSSet).app n u).down) x.down
  map_comp c d e := by
    ext n u
    refine Functor.functorHom_ext fun m f => ?_
    ext x
    refine ULift.down_injective ((F.singAct_app_down c e m _).trans ?_)
    have hu := TopCat.toSSet_μ_app_down (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) c d)
      (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) d e) n u
    have h := F.lift_eComp_act c d e (SimplexCategory.toTop.map f.unop ≫ u.1.down)
      (SimplexCategory.toTop.map f.unop ≫ u.2.down) x.down
    rw [← comp_lift, ← hu] at h
    refine h.trans (Eq.symm ((F.singAct_app_down d e m _).trans ?_))
    exact congrArg (fun y => lift (SimplexCategory.toTop.map f.unop ≫ u.2.down) y ≫ F.act d e)
      (F.singAct_app_down c d m _)

end TopEnrichedDiagram

end CategoryTheory
