import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Natural transformations and cocones as maps out of `nerve J ⊗ Δ[1]`

A natural transformation `α : F ⟶ F'` between functors `J ⥤ D` gives a map of simplicial sets
`nerveHomotopy α : nerve J ⊗ Δ[1] ⟶ nerve D` that restricts to the nerve of `F` over the vertex
`0` of `Δ[1]` and to the nerve of `F'` over the vertex `1`.  Applied to the legs of a cocone
`c` under `G : J ⥤ D`, this gives `nerveCocone c`, which is the nerve of `G` over `0` and
constant at the cocone point over `1`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J D : Type u} [Category.{v} J] [Category.{v} D]

/-- The functor `Fin 2 × J ⥤ D` determined by a natural transformation `α : F ⟶ F'`: it is `F`
on `{0} × J`, `F'` on `{1} × J`, and sends the arrow `(0, j) ⟶ (1, j)` to the component of `α`
at `j`. -/
def transformationFunctor {F F' : J ⥤ D} (α : F ⟶ F') : Fin 2 × J ⥤ D :=
  Functor.uncurry.obj (ComposableArrows.mk₁ α)

/-- The map `nerve J ⊗ Δ[1] ⟶ nerve D` determined by a natural transformation `α : F ⟶ F'`
of functors `J ⥤ D`.  An `n`-simplex of the source is a chain `σ : Fin (n + 1) ⥤ J` together
with a monotone map `t : Fin (n + 1) → Fin 2`; it is sent to the chain
`i ↦ transformationFunctor α (t i, σ i)`. -/
def nerveHomotopy {F F' : J ⥤ D} (α : F ⟶ F') : nerve J ⊗ Δ[1] ⟶ nerve D where
  app n := ↾fun σt ↦
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor.prod' σt.1) ⋙
      transformationFunctor α
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun σt ↦ ?_
    rfl

/-- Pairing a functor that is constantly `0 : Fin 2` with `σ` and applying the functor of a
natural transformation `α : F ⟶ F'` gives `σ ⋙ F`. -/
lemma prod'_comp_transformationFunctor_zero {F F' : J ⥤ D} (α : F ⟶ F') {A : Type*}
    [Category* A] (t : A ⥤ Fin 2) (ht : ∀ a, t.obj a = 0) (σ : A ⥤ J) :
    t.prod' σ ⋙ transformationFunctor α = σ ⋙ F := by
  obtain rfl : t = (Functor.const A).obj 0 :=
    CategoryTheory.Functor.ext ht (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact Functor.hext (fun _ ↦ rfl) (fun a b f ↦ heq_of_eq (Category.id_comp (F.map (σ.map f))))

/-- Pairing a functor that is constantly `1 : Fin 2` with `σ` and applying the functor of a
natural transformation `α : F ⟶ F'` gives `σ ⋙ F'`. -/
lemma prod'_comp_transformationFunctor_one {F F' : J ⥤ D} (α : F ⟶ F') {A : Type*}
    [Category* A] (t : A ⥤ Fin 2) (ht : ∀ a, t.obj a = 1) (σ : A ⥤ J) :
    t.prod' σ ⋙ transformationFunctor α = σ ⋙ F' := by
  obtain rfl : t = (Functor.const A).obj 1 :=
    CategoryTheory.Functor.ext ht (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact Functor.hext (fun _ ↦ rfl) (fun a b f ↦ heq_of_eq (Category.id_comp (F'.map (σ.map f))))

/-- Over the vertex `0` of `Δ[1]`, the map of a natural transformation `α : F ⟶ F'` is the
nerve of `F`. -/
@[reassoc (attr := simp)]
lemma ι₀_nerveHomotopy {F F' : J ⥤ D} (α : F ⟶ F') : ι₀ ≫ nerveHomotopy α = nerveMap F := by
  ext n σ
  exact prod'_comp_transformationFunctor_zero α _ (fun _ ↦ rfl) σ

/-- Over the vertex `1` of `Δ[1]`, the map of a natural transformation `α : F ⟶ F'` is the
nerve of `F'`. -/
@[reassoc (attr := simp)]
lemma ι₁_nerveHomotopy {F F' : J ⥤ D} (α : F ⟶ F') : ι₁ ≫ nerveHomotopy α = nerveMap F' := by
  ext n σ
  exact prod'_comp_transformationFunctor_one α _ (fun _ ↦ rfl) σ

/-- The nerve of a constant functor is the constant map at the corresponding vertex. -/
lemma nerveMap_const (X : D) :
    nerveMap ((Functor.const J).obj X) = SSet.const (nerveEquiv.symm X) := by
  ext n σ
  exact Functor.hext (fun _ ↦ rfl) (fun a b f ↦ heq_of_eq rfl)

open Limits

/-- The map `nerve J ⊗ Δ[1] ⟶ nerve D` of a cocone `c` under a functor `G : J ⥤ D`: the map
determined by the legs of `c`, seen as a natural transformation from `G` to the constant
functor at the cocone point. -/
def nerveCocone {G : J ⥤ D} (c : Cocone G) : nerve J ⊗ Δ[1] ⟶ nerve D :=
  nerveHomotopy c.ι

/-- Over the vertex `0` of `Δ[1]`, the map of a cocone under `G` is the nerve of `G`. -/
@[reassoc (attr := simp)]
lemma ι₀_nerveCocone {G : J ⥤ D} (c : Cocone G) : ι₀ ≫ nerveCocone c = nerveMap G :=
  ι₀_nerveHomotopy c.ι

/-- Over the vertex `1` of `Δ[1]`, the map of a cocone is constant at the cocone point. -/
@[reassoc (attr := simp)]
lemma ι₁_nerveCocone {G : J ⥤ D} (c : Cocone G) :
    ι₁ ≫ nerveCocone c = SSet.const (nerveEquiv.symm c.pt) :=
  (ι₁_nerveHomotopy c.ι).trans (nerveMap_const c.pt)

end InfinityCat
