import Canon.HigherCat.EquivariantHomotopy
import Canon.HigherCat.SingularGroup
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Homotopy colimits of diagrams of simplicial sets with an action

The homotopy colimit of a diagram of simplicial sets on a small category is the diagonal of its
simplicial replacement, after Bousfield and Kan. An action of a simplicial monoid on the values
gives one on the homotopy colimit, and the product with the universal space of the monoid makes
it free: this is the Borel homotopy colimit, which computes on point-set level the derived
functor of the colimit for simplicial sets with an action.

## Main definitions

* `HigherCat.homotopyColimit J`: the homotopy colimit, as a functor of the diagram.
* `HigherCat.borelHomotopyColimit J G`: the Borel homotopy colimit of diagrams with an action
  of a simplicial monoid `G`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat

variable {J : Type u} [SmallCategory J]

variable (J) in
/-- The homotopy colimit of a diagram `F` of simplicial sets on a small category `J`, as a
functor of `F`. For every `q` the `q`-simplices of the values of `F` form a functor from `J` to
sets, with its category of elements: an object is an object `j` of `J` with a `q`-simplex of
`F j`, and a morphism is a morphism of `J` that carries the one simplex to the other. The
nerves of these categories form a bisimplicial set, the simplicial replacement of `F`, whose
`(p, q)`-simplices are the chains `j₀ ⟶ j₁ ⟶ ⋯ ⟶ j_p` of `J` with a `q`-simplex of `F j₀`.
The homotopy colimit is its diagonal: a `k`-simplex is a chain of `k` morphisms of `J` with a
`k`-simplex of the value of `F` at the first object of the chain. -/
def homotopyColimit : (J ⥤ SSet.{u}) ⥤ SSet.{u} :=
  flipFunctor J SimplexCategoryᵒᵖ (Type u) ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ (J ⥤ Type u) SSet.{u}).obj
      (Functor.elementsFunctor ⋙ nerveFunctor) ⋙
    Functor.uncurry ⋙
    (Functor.whiskeringLeft SimplexCategoryᵒᵖ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)
      (Type u)).obj (Functor.diag SimplexCategoryᵒᵖ)

variable (G : SSet.{u}) [MonObj G] (F : J ⥤ Mod SSet.{u} G)

/-- The translation by a simplex `g` of a simplicial monoid `G` on the simplices of the
dimension of `g` of the values of a diagram of simplicial sets with an action of `G`; it is
natural in the object of `J` since the maps of the diagram commute with the action. -/
def homotopyColimit.translate {k : SimplexCategoryᵒᵖ} (g : G.obj k) :
    (F ⋙ Mod.forget G).flip.obj k ⟶ (F ⋙ Mod.forget G).flip.obj k where
  app j := ↾fun x => smulApp G (F.obj j).X g x
  naturality j j' f := by
    ext x
    exact ((isModHom_iff_smulApp G _ _ (F.map f).hom).1 inferInstance k g x).symm

/-- The translation by the unit simplex is the identity. -/
theorem homotopyColimit.translate_one (k : SimplexCategoryᵒᵖ) :
    homotopyColimit.translate G F (oneApp G k) = 𝟙 _ := by
  ext j x
  exact oneApp_smulApp G (F.obj j).X x

/-- The translation by a product is the composite of the translations. -/
theorem homotopyColimit.translate_mul {k : SimplexCategoryᵒᵖ} (a b : G.obj k) :
    homotopyColimit.translate G F (mulApp G a b) =
      homotopyColimit.translate G F b ≫ homotopyColimit.translate G F a := by
  ext j x
  exact mulApp_smulApp G (F.obj j).X a b x

/-- The translations commute with the simplicial operators. -/
theorem homotopyColimit.translate_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (g : G.obj k) :
    homotopyColimit.translate G F g ≫ (F ⋙ Mod.forget G).flip.map θ =
      (F ⋙ Mod.forget G).flip.map θ ≫ homotopyColimit.translate G F (G.map θ g) := by
  ext j x
  exact map_smulApp G (F.obj j).X θ g x

/-- The action of a simplex `g` of `G` on a simplex of the same dimension of the homotopy
colimit of a diagram of simplicial sets with an action of `G`: the chain of `J` is kept and
`g` acts on the simplices of the values of the diagram. -/
def homotopyColimit.smulSimplex {k : SimplexCategoryᵒᵖ} (g : G.obj k)
    (c : ((homotopyColimit J).obj (F ⋙ Mod.forget G)).obj k) :
    ((homotopyColimit J).obj (F ⋙ Mod.forget G)).obj k :=
  (c : ComposableArrows _ _) ⋙ NatTrans.mapElements (homotopyColimit.translate G F g)

/-- The unit simplex acts trivially on the homotopy colimit. -/
theorem homotopyColimit.smulSimplex_one {k : SimplexCategoryᵒᵖ}
    (c : ((homotopyColimit J).obj (F ⋙ Mod.forget G)).obj k) :
    homotopyColimit.smulSimplex G F (oneApp G k) c = c :=
  congrArg (fun a => (c : ComposableArrows _ _) ⋙ NatTrans.mapElements a)
    (homotopyColimit.translate_one G F k)

/-- A product of simplices acts on the homotopy colimit as the composite of the actions. -/
theorem homotopyColimit.smulSimplex_mul {k : SimplexCategoryᵒᵖ} (a b : G.obj k)
    (c : ((homotopyColimit J).obj (F ⋙ Mod.forget G)).obj k) :
    homotopyColimit.smulSimplex G F (mulApp G a b) c =
      homotopyColimit.smulSimplex G F a (homotopyColimit.smulSimplex G F b c) :=
  congrArg (fun a => (c : ComposableArrows _ _) ⋙ NatTrans.mapElements a)
    (homotopyColimit.translate_mul G F a b)

/-- The simplicial operators of the homotopy colimit are compatible with the action. -/
theorem homotopyColimit.map_smulSimplex {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (g : G.obj k)
    (c : ((homotopyColimit J).obj (F ⋙ Mod.forget G)).obj k) :
    ((homotopyColimit J).obj (F ⋙ Mod.forget G)).map θ (homotopyColimit.smulSimplex G F g c) =
      homotopyColimit.smulSimplex G F (G.map θ g)
        (((homotopyColimit J).obj (F ⋙ Mod.forget G)).map θ c) :=
  congrArg (fun a => (SimplexCategory.toCat.map θ.unop).toFunctor ⋙
    (c : ComposableArrows _ _) ⋙ NatTrans.mapElements a) (homotopyColimit.translate_map G F θ g)

/-- The action of a simplicial monoid `G` on the homotopy colimit of a diagram of simplicial
sets with an action of `G`: a simplex of `G` acts on the simplices of the values of the diagram
and leaves the chains of `J` unchanged. -/
instance homotopyColimit.modObj : ModObj G ((homotopyColimit J).obj (F ⋙ Mod.forget G)) where
  smul :=
    { app := fun k => ↾fun x => homotopyColimit.smulSimplex G F x.1 x.2
      naturality := fun k k' θ => by
        ext x
        exact (homotopyColimit.map_smulSimplex G F θ x.1 x.2).symm }
  one_smul := by
    ext k x
    exact homotopyColimit.smulSimplex_one G F x.2
  mul_smul := by
    ext k x
    exact homotopyColimit.smulSimplex_mul G F x.1.1 x.1.2 x.2

/-- The map of homotopy colimits induced by a map of diagrams of simplicial sets with an action
of `G` commutes with the action. -/
theorem homotopyColimit.map_smulSimplex_of_hom {F F' : J ⥤ Mod SSet.{u} G} (φ : F ⟶ F')
    {k : SimplexCategoryᵒᵖ} (g : G.obj k)
    (c : ((homotopyColimit J).obj (F ⋙ Mod.forget G)).obj k) :
    ((homotopyColimit J).map (Functor.whiskerRight φ (Mod.forget G))).app k
        (homotopyColimit.smulSimplex G F g c) =
      homotopyColimit.smulSimplex G F' g
        (((homotopyColimit J).map (Functor.whiskerRight φ (Mod.forget G))).app k c) := by
  have h : homotopyColimit.translate G F g ≫
      ((flipFunctor J SimplexCategoryᵒᵖ (Type u)).map
        (Functor.whiskerRight φ (Mod.forget G))).app k =
      ((flipFunctor J SimplexCategoryᵒᵖ (Type u)).map
        (Functor.whiskerRight φ (Mod.forget G))).app k ≫ homotopyColimit.translate G F' g := by
    ext j x
    exact (isModHom_iff_smulApp G _ _ (φ.app j).hom).1 inferInstance k g x
  exact congrArg (fun a => (c : ComposableArrows _ _) ⋙ NatTrans.mapElements a) h

variable (J) in
/-- The Borel homotopy colimit of diagrams of simplicial sets with an action of a simplicial
monoid `G`: when `G` is a group, a point-set model of their homotopy colimit in simplicial sets
with an action, for the weak equivalences of underlying simplicial sets. No orbits are taken:
the value is again a simplicial set with an action of `G`, the product of the homotopy colimit of
the underlying diagram of simplicial sets, on which `G` acts through the values, with the
universal space of `G`, with the diagonal action; when `G` is a group this action is free. A
`k`-simplex is a chain of `k` morphisms of `J` with a `k`-simplex of the value of the diagram at
the first object of the chain and a family of `k + 1` simplices of `G` of dimension `k`; a simplex
of `G` acts on the simplex of the value and, by left multiplication, on every member of the
family.

See more: standard textbooks
Convention: a point-set functor; `G` may be any simplicial monoid, and the action is free when it is a group; the homotopy colimit is the diagonal of the simplicial replacement, and the universal space is the right-hand factor. -/
def borelHomotopyColimit : (J ⥤ Mod SSet.{u} G) ⥤ Mod SSet.{u} G where
  obj F :=
    { X := (homotopyColimit J).obj (F ⋙ Mod.forget G) ⊗ homotopyFixedPoints.universalSpace G
      mod := tensorModObj G _ _ }
  map {F F'} φ :=
    letI : ModObj G ((homotopyColimit J).obj (F ⋙ Mod.forget G) ⊗
        homotopyFixedPoints.universalSpace G) := tensorModObj G _ _
    letI : ModObj G ((homotopyColimit J).obj (F' ⋙ Mod.forget G) ⊗
        homotopyFixedPoints.universalSpace G) := tensorModObj G _ _
    Mod.Hom.mk' ((homotopyColimit J).map (Functor.whiskerRight φ (Mod.forget G)) ▷
        homotopyFixedPoints.universalSpace G)
      (((isModHom_iff_smulApp G _ _ _).2 (by
        intro k g p
        refine Prod.ext ?_ ?_
        · exact homotopyColimit.map_smulSimplex_of_hom G φ g
            (p : ((homotopyColimit J).obj (F ⋙ Mod.forget G)).obj k ×
              (homotopyFixedPoints.universalSpace G).obj k).1
        · rfl)).smul_hom)
  map_id F := Mod.hom_ext _ _ (by
    change (homotopyColimit J).map (Functor.whiskerRight (𝟙 F) (Mod.forget G)) ▷ _ = 𝟙 _
    rw [Functor.whiskerRight_id', CategoryTheory.Functor.map_id, id_whiskerRight])
  map_comp φ ψ := Mod.hom_ext _ _ (by
    change (homotopyColimit J).map (Functor.whiskerRight (φ ≫ ψ) (Mod.forget G)) ▷ _ =
      ((homotopyColimit J).map (Functor.whiskerRight φ (Mod.forget G)) ▷ _) ≫
        ((homotopyColimit J).map (Functor.whiskerRight ψ (Mod.forget G)) ▷ _)
    rw [Functor.whiskerRight_comp, CategoryTheory.Functor.map_comp, comp_whiskerRight])

end HigherCat
