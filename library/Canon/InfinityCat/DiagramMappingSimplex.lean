import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Opposites

/-!
# The mapping simplex of a contravariant diagram of simplicial sets

For a functor `G` from `C` to simplicial sets the simplicial set `diagramMappingSimplex G` lies over
the nerve of `Cᵒᵖ`: an `n`-simplex is a chain `c₀ → ⋯ → cₙ` in `Cᵒᵖ` with an `n`-simplex of
`G cₙ`.  The vertices over `c` are those of `G c`, and the face dropping the last vertex pushes
a simplex forward along the last map of the chain.

## Main definitions

* `InfinityCat.diagramMappingSimplex G`, with `diagramMappingSimplex.base` and
  `diagramMappingSimplex.inclusion G c`.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

variable {C : Type u} [Category.{v} C] (G : C ⥤ SSet.{max u v})

/-- A simplex of the mapping simplex of a contravariant diagram: a chain and a simplex at its last
object. -/
def ContravariantSimplex (d : SimplexCategoryᵒᵖ) : Type (max u v) :=
  Σ c : ComposableArrows Cᵒᵖ d.unop.len, (G.obj (c.obj (Fin.last _)).unop).obj d

variable {G} in
/-- Faces and degeneracies: the chain is reindexed and the simplex restricted and pushed forward
to the new last object. -/
def ContravariantSimplex.map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : ContravariantSimplex G d) : ContravariantSimplex G d' :=
  ⟨(nerve Cᵒᵖ).map θ x.1, (G.map (x.1.map (homOfLE (Fin.le_last _))).unop).app d'
    ((G.obj (x.1.obj (Fin.last _)).unop).map θ x.2)⟩

theorem ContravariantSimplex.map_id {d : SimplexCategoryᵒᵖ} (x : ContravariantSimplex G d) :
    x.map (𝟙 d) = x := by
  obtain ⟨c, σ⟩ := x
  refine Sigma.ext rfl (heq_of_eq ?_)
  show (G.map (c.map (homOfLE _)).unop).app d ((G.obj _).map (𝟙 d) σ) = σ
  rw [show c.map (homOfLE _) = 𝟙 _ from c.map_id _]
  simp

/-- Pushing forward along a composite, around a restriction. -/
theorem map_app_map_app {a b e : C} (p : a ⟶ b) (q : b ⟶ e) (r : a ⟶ e) (hr : p ≫ q = r)
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (z : (G.obj a).obj d) :
    (G.map q).app d' ((G.obj b).map θ ((G.map p).app d z)) =
      (G.map r).app d' ((G.obj a).map θ z) := by
  subst hr
  rw [← NatTrans.naturality_apply, G.map_comp]
  rfl

theorem ContravariantSimplex.map_comp {d d' d'' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (θ' : d' ⟶ d'')
    (x : ContravariantSimplex G d) : x.map (θ ≫ θ') = (x.map θ).map θ' := by
  obtain ⟨c, σ⟩ := x
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine (congrArg ((G.map _).app d'')
    (ConcreteCategory.congr_hom ((G.obj _).map_comp θ θ') σ)).trans (map_app_map_app G _ _ _ ?_ θ'
      ((G.obj (c.obj (Fin.last _)).unop).map θ σ)).symm
  exact (congrArg Quiver.Hom.unop
    ((c.map_comp (homOfLE _) (homOfLE (Fin.le_last _))).symm.trans
      (congrArg c.map (Subsingleton.elim _ _))))

/-- The mapping simplex of a contravariant diagram `G` of simplicial sets on `Cᵒᵖ`: an `n`-simplex is a
chain in `Cᵒᵖ` and an `n`-simplex of the value of `G` at its last object.

See more: standard textbooks
Convention: this is the mapping simplex form of the family with fibres the values of G, contravariant in the base; the last object carries the simplex. -/
def diagramMappingSimplex : SSet.{max u v} where
  obj := ContravariantSimplex G
  map θ := ↾ContravariantSimplex.map θ
  map_id _ := by ext x; exact ContravariantSimplex.map_id G x
  map_comp θ θ' := by ext x; exact ContravariantSimplex.map_comp G θ θ' x

/-- The chain of a simplex.

See more: standard textbooks -/
def diagramMappingSimplex.base : diagramMappingSimplex G ⟶ nerve Cᵒᵖ where
  app _ := ↾fun x => x.1
  naturality _ _ _ := rfl

/-- The simplices of `G c`, as simplices over `c`.

See more: standard textbooks -/
def diagramMappingSimplex.inclusion (c : C) : G.obj c ⟶ diagramMappingSimplex G where
  app d := ↾fun σ => ⟨(Functor.const _).obj (op c), σ⟩
  naturality {d d'} θ := by
    ext σ
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id c) d') _).symm

end InfinityCat
