import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.EqToHom

/-!
# Restriction in a simplicial category

The functors of a simplicial category along monotone maps, in particular to the vertices, and
the lifting of isomorphisms along all vertices at once.

## Main definitions

* `CobordismGeneral.Algebras.chainPull G θ`: restriction along `θ`.
* `CobordismGeneral.Algebras.vertexPull G p i`: restriction to the vertex `i` of `⦋p⦌`.
* `CobordismGeneral.Algebras.LiftsVertices G p`: isomorphisms lift along the vertices.

## Main results

* `CobordismGeneral.Algebras.pull_comp`: restrictions compose.
* `CobordismGeneral.Algebras.functor_eq_of_comp_eq`: functors into a subcategory are determined by
  their composites with the inclusion.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace CobordismGeneral.Algebras

variable (G : SimplexCategoryᵒᵖ ⥤ Cat.{v, u})

/-- Restriction of chains along a map of finite ordinals. -/
abbrev chainPull {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) : G.obj (op ⦋a⦌) ⥤ G.obj (op ⦋b⦌) :=
  (G.map θ.op).toFunctor

/-- Evaluation at a vertex. -/
abbrev vertexPull (p : ℕ) (i : Fin (p + 1)) : G.obj (op ⦋p⦌) ⥤ G.obj (op ⦋0⦌) :=
  (G.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ i).op).toFunctor

/-- Isomorphisms out of all the vertices of an object come from one isomorphism out of it. -/
def LiftsVertices (p : ℕ) : Prop :=
  ∀ (x : G.obj (op ⦋p⦌)) (b : Fin (p + 1) → G.obj (op ⦋0⦌))
    (β : ∀ i, (vertexPull G p i).obj x ≅ b i),
    ∃ (y : G.obj (op ⦋p⦌)) (e : x ≅ y) (h : ∀ i, (vertexPull G p i).obj y = b i),
      ∀ i, (vertexPull G p i).map e.hom = (β i).hom ≫ eqToHom (h i).symm

/-- Two successive restrictions are one restriction. -/
theorem pull_comp {a b c : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) (ψ : ⦋c⦌ ⟶ ⦋b⦌) :
    (G.map θ.op).toFunctor ⋙ (G.map ψ.op).toFunctor = (G.map (ψ ≫ θ).op).toFunctor :=
  (congrArg Cat.Hom.toFunctor (G.map_comp θ.op ψ.op)).symm

/-- Pulling back twice is pulling back along the composite. -/
theorem chainPull_obj_obj {a b c : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) (ψ : ⦋c⦌ ⟶ ⦋b⦌) (W : G.obj (op ⦋a⦌)) :
    (chainPull G ψ).obj ((chainPull G θ).obj W) = (chainPull G (ψ ≫ θ)).obj W :=
  (congrArg (fun F => F.toFunctor.obj W) (G.map_comp θ.op ψ.op)).symm

variable {G}

/-- A face of an object of `G 2` has two of its vertices. -/
theorem face_vertexPull (j : Fin 3) (i : Fin 2) :
    (G.map (SimplexCategory.δ j).op).toFunctor ⋙ vertexPull G 1 i =
      vertexPull G 2 ((SimplexCategory.δ j).toOrderHom i) :=
  (pull_comp G _ _).trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋2⦌ => (G.map θ.op).toFunctor)
    (SimplexCategory.const_comp _ _ _))

/-- Functors into the source of a faithful functor injective on objects are determined by their
composites with it. -/
theorem functor_eq_of_comp_eq {J C D : Type*} [Category J] [Category C] [Category D] (F : C ⥤ D)
    [F.Faithful] (hF : Function.Injective F.obj) {A A' : J ⥤ C} (h : A ⋙ F = A' ⋙ F) :
    A = A' := by
  have hobj : ∀ j, A.obj j = A'.obj j := fun j => hF (Functor.congr_obj h j)
  refine CategoryTheory.Functor.ext hobj fun i j f => F.map_injective ?_
  have := Functor.congr_hom h f
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simpa using this

end CobordismGeneral.Algebras
