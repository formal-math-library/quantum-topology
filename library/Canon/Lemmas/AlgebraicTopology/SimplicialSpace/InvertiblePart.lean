/-
The invertible part of a diagram of simplicial spaces.
-/
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.InvertibleSimplices
import Mathlib.CategoryTheory.Products.Basic

/-!
# The invertible part of a diagram of simplicial spaces

A diagram `X` on the product of a category `A` and the opposite simplex category has a simplicial
space `X(a, •)` for every object `a` of `A`, its columns.  The simplices with invertible edges in
the columns form such a diagram again, the invertible part of `X`.  The construction keeps levelwise
weak equivalences.  If the columns are complete Segal spaces, the invertible part is weakly
equivalent to the diagram of the spaces of objects `X(a, 0)`.

## Main definitions

* `CategoryTheory.SimplicialDiagram`: these diagrams, with `column` and `columnMap`.
* `CategoryTheory.SimplicialDiagram.invertiblePart`, with its inclusion `invertiblePartι`.
* `CategoryTheory.SimplicialDiagram.objects`: the diagram of the spaces of objects, constant in the
  simplicial direction, which `degeneracies` maps to a diagram.

## Main statements

* `CategoryTheory.SimplicialDiagram.weakEquivalences_le_invertiblePart`
* `CategoryTheory.SimplicialDiagram.weakEquivalences_degeneracies`
-/

universe v w u

open Opposite Simplicial DeltaGeneratedQuillen

namespace CategoryTheory

/-- A diagram of simplicial spaces, with Delta-generated levels: the simplicial direction is the
second one. -/
abbrev SimplicialDiagram (A : Type w) [Category.{v} A] :=
  A × SimplexCategoryᵒᵖ ⥤ DeltaGenerated.{u}

namespace SimplicialDiagram

variable {A : Type w} [Category.{v} A]

/-- The levelwise weak homotopy equivalences. -/
abbrev weakEquivalences (A : Type w) [Category.{v} A] :
    MorphismProperty (SimplicialDiagram.{v, w, u} A) :=
  DeltaGenerated.weakHomotopyEquivalences.functorCategory _

/-- The simplicial space of a diagram at an object of the first coordinate. -/
abbrev column (X : SimplicialDiagram.{v, w, u} A) (a : A) : SimplicialObject TopCat.{u} :=
  Prod.sectR a _ ⋙ X ⋙ DeltaGenerated.deltaGeneratedToTop

/-- The map of columns of a morphism of the first coordinate. -/
def columnMap (X : SimplicialDiagram.{v, w, u} A) {a b : A} (f : a ⟶ b) :
    column X a ⟶ column X b where
  app m := (X.map (Prod.mkHom f (𝟙 m))).hom
  naturality m n α := by
    have e : X.map (Prod.mkHom (𝟙 a) α) ≫ X.map (Prod.mkHom f (𝟙 n)) =
        X.map (Prod.mkHom f (𝟙 m)) ≫ X.map (Prod.mkHom (𝟙 b) α) := by
      rw [← X.map_comp, ← X.map_comp]
      exact congrArg X.map (Prod.ext (by simp) (by simp))
    exact congrArg (fun f => f.hom) e

/-- The simplices of a diagram all of whose edges in the columns are invertible. -/
def invertibleLevel (X : SimplicialDiagram.{v, w, u} A) (k : A × SimplexCategoryᵒᵖ) :
    Set (X.obj k) :=
  (column X k.1).invertibleSimplices k.2

theorem map_mem_invertibleLevel (X : SimplicialDiagram.{v, w, u} A) {k k' : A × SimplexCategoryᵒᵖ}
    (θ : k ⟶ k') {s : X.obj k} (hs : s ∈ invertibleLevel X k) :
    (X.map θ).hom.hom s ∈ invertibleLevel X k' := fun α => by
  have h := (hs (θ.2 ≫ α)).map (g := columnMap X θ.1)
  have e : X.map (Prod.mkHom (𝟙 k.1) (θ.2 ≫ α)) ≫ X.map (Prod.mkHom θ.1 (𝟙 (op ⦋1⦌))) =
      X.map θ ≫ X.map (Prod.mkHom (𝟙 k'.1) α) := by
    rw [← X.map_comp, ← X.map_comp]
    exact congrArg X.map (Prod.ext (by simp) (by simp))
  exact congrArg (fun f => f.hom.hom s) e ▸ h

theorem app_mem_invertibleLevel {X Y : SimplicialDiagram.{v, w, u} A} (g : X ⟶ Y)
    {k : A × SimplexCategoryᵒᵖ} {s : X.obj k} (hs : s ∈ invertibleLevel X k) :
    (g.app k).hom.hom s ∈ invertibleLevel Y k := fun α => by
  have h := (hs α).map (g := Functor.whiskerLeft (Prod.sectR k.1 _)
    (Functor.whiskerRight g DeltaGenerated.deltaGeneratedToTop))
  exact congrArg (fun f => f.hom.hom s) (g.naturality (Prod.mkHom (𝟙 k.1) α)) ▸ h

/-- The invertible part of a diagram, with the subspace topologies. -/
def invertiblePartTop : SimplicialDiagram.{v, w, u} A ⥤ (A × SimplexCategoryᵒᵖ ⥤ TopCat.{u}) where
  obj X :=
    { obj k := TopCat.of (invertibleLevel X k)
      map θ := TopCat.ofHom ⟨fun s => ⟨(X.map θ).hom.hom s.1, map_mem_invertibleLevel X θ s.2⟩,
        by fun_prop⟩
      map_id k := by
        refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_
        exact congrArg (fun f => f.hom.hom s.1) (X.map_id k)
      map_comp θ θ' := by
        refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_
        exact congrArg (fun f => f.hom.hom s.1) (X.map_comp θ θ') }
  map g :=
    { app k := TopCat.ofHom ⟨fun s => ⟨(g.app k).hom.hom s.1, app_mem_invertibleLevel g s.2⟩,
        by fun_prop⟩
      naturality k k' θ := by
        refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_
        exact congrArg (fun f => f.hom.hom s.1) (g.naturality θ) }

/-- The invertible part of a diagram of simplicial spaces. -/
abbrev invertiblePart : SimplicialDiagram.{v, w, u} A ⥤ SimplicialDiagram.{v, w, u} A :=
  invertiblePartTop ⋙ (Functor.whiskeringRight _ _ _).obj TopCat.toDeltaGenerated

/-- The inclusion of the invertible part. -/
def invertiblePartι : invertiblePart ⟶ 𝟭 (SimplicialDiagram.{v, w, u} A) where
  app _ :=
    { app _ := ObjectProperty.homMk (DeltaGenerated.coreflectorAdjunction.counit.app _ ≫
        TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The simplices with invertible edges form a union of path components. -/
theorem mem_invertibleLevel_of_joined (X : SimplicialDiagram.{v, w, u} A)
    {k : A × SimplexCategoryᵒᵖ} {s t : X.obj k} (hs : s ∈ invertibleLevel X k) (h : Joined s t) :
    t ∈ invertibleLevel X k := fun α =>
  (hs α).of_joined (h.map (X.map (Prod.mkHom (𝟙 k.1) α)).hom.hom.continuous)

/-- Levelwise weak equivalences restrict to levelwise weak equivalences of the invertible
parts. -/
theorem weakEquivalences_le_invertiblePart :
    weakEquivalences.{v, w, u} A ≤ (weakEquivalences A).inverseImage invertiblePart := by
  intro X Y g hg k
  refine (weakHomotopyEquivalences_toDeltaGenerated_map_iff _).2 ?_
  have e : (g.app k).hom.hom ⁻¹' invertibleLevel Y k = invertibleLevel X k := by
    refine Set.ext fun s => ⟨fun hs α => ?_, fun hs => app_mem_invertibleLevel g hs⟩
    have h := congrArg (fun f => f.hom.hom s) (g.naturality (Prod.mkHom (𝟙 k.1) α))
    refine SimplicialObject.isInvertible_of_joined_of_isPiBijective
      (g := Functor.whiskerLeft (Prod.sectR k.1 _)
        (Functor.whiskerRight g DeltaGenerated.deltaGeneratedToTop))
      (fun n => hg (k.1, n)) (hs α) ?_
    exact h ▸ Joined.refl _
  have key := isPiBijective_restrictPreimage (f := (g.app k).hom.hom) (hg k)
    (T := invertibleLevel Y k) fun s hs t h => mem_invertibleLevel_of_joined Y hs h
  have key' : ∀ S : Set (X.obj k), (g.app k).hom.hom ⁻¹' invertibleLevel Y k = S →
      ∀ h : ∀ s ∈ S, (g.app k).hom.hom s ∈ invertibleLevel Y k,
        IsPiBijective (⟨fun s => ⟨_, h s.1 s.2⟩, by fun_prop⟩ : C(S, invertibleLevel Y k)) := by
    rintro _ rfl h
    exact key
  exact key' _ e fun s hs => app_mem_invertibleLevel g hs

/-- The shape of a diagram mapped to itself by the constant map at `0` of the simplicial
direction. -/
def toZero : A × SimplexCategoryᵒᵖ ⥤ A × SimplexCategoryᵒᵖ :=
  (𝟭 A).prod ((Functor.const _).obj (op ⦋0⦌))

/-- The degeneracies from level `0` of the simplicial direction. -/
def fromZero : toZero ⟶ 𝟭 (A × SimplexCategoryᵒᵖ) where
  app k := Prod.mkHom (𝟙 k.1) (SimplexCategory.const k.2.unop ⦋0⦌ 0).op
  naturality _ _ _ := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The diagram of the spaces of objects of the columns, constant in the simplicial direction. -/
abbrev objects : SimplicialDiagram.{v, w, u} A ⥤ SimplicialDiagram.{v, w, u} A :=
  (Functor.whiskeringLeft _ _ _).obj toZero

/-- The spaces of objects map to a diagram by the degeneracies. -/
def degeneracies : objects ⟶ 𝟭 (SimplicialDiagram.{v, w, u} A) :=
  (Functor.whiskeringLeft _ _ _).map fromZero

/-- **The invertible part of a diagram of complete Segal spaces is that of the spaces of
objects.** -/
theorem weakEquivalences_degeneracies {X : SimplicialDiagram.{v, w, u} A}
    (hX : ∀ a, (column X a).IsCompleteSegalSpace) :
    weakEquivalences A (degeneracies.app (invertiblePart.obj X)) := by
  intro k
  refine (weakHomotopyEquivalences_toDeltaGenerated_map_iff _).2 ?_
  have key := SimplicialObject.isPiBijective_invertibleSimplices (hX k.1)
  refine isPiBijective_of_precomp (key (op ⦋0⦌)) ?_
  refine (congrArg IsPiBijective (ContinuousMap.ext fun x => Subtype.ext ?_)).mpr (key k.2)
  refine (congrArg (fun f => f.hom.hom x) (X.map_comp (Prod.mkHom (𝟙 k.1)
    (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) (fromZero.app k))).symm.trans ?_
  refine congrArg (fun f => (X.map f).hom.hom x) (Prod.ext (Category.comp_id _) ?_)
  exact Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)

end SimplicialDiagram

end CategoryTheory
