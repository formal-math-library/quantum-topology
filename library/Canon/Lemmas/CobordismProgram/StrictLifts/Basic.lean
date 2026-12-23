import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.CobordismProgram.StructuredFamily
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Bundle maps to `θ*γ_d` and lifts of the Gauss map

The Gauss map of a submanifold of `ℝ^∞ × ℝ^k` sends a point to its tangent space, a plane of
`ℝ^∞`.  A lift of it through a tangential structure `θ : X → BO(d)` is the same as a bundle map to
`θ*γ_d` that sends each tangent vector to itself.  So the smooth families with lifts of their Gauss
maps form a simplicial subset of the smooth families with bundle maps to `θ*γ_d`.

## Main definitions

* `CobordismProgram.StrictLifts.place`: the vectors of `ℝ^∞ × ℝ^k` as vectors of `ℝ^∞`.
* `CobordismProgram.StrictLifts.families F E d k`: the simplicial set of structured families.
* `CobordismProgram.StrictLifts.IsLift G`: the bundle map with the graph `G` is a lift.
* `CobordismProgram.StrictLifts.lifts θ k`: its simplicial subset of the lifts of Gauss maps.
-/

open Bundle CategoryTheory HigherBord

namespace CobordismProgram.StrictLifts

variable {k : ℕ}

/-- The coordinates of a vector of `ℝ^∞ × ℝ^k` as one sequence, those of `ℝ^k` coming first. -/
def place (v : (ℕ → ℝ) × (Fin k → ℝ)) (n : ℕ) : ℝ :=
  if h : n < k then v.2 ⟨n, h⟩ else v.1 (n - k)

/-- A vector is determined by its sequence of coordinates. -/
theorem place_injective : Function.Injective (place (k := k)) := fun v w h ↦ by
  refine Prod.ext (funext fun n ↦ ?_) (funext fun i ↦ ?_)
  · simpa [place] using congrFun h (n + k)
  · simpa [place] using congrFun h i

section Families

variable (F : Type) {X : Type} (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- The simplicial set of the smooth families of `d`-manifolds in `ℝ^∞ × ℝ^k` with an
`E`-structure: its simplices of dimension `l` are the families over the extended simplex. -/
def families (d k : ℕ) : SSet.{0} where
  obj L := {G : Set (GraphInf F E k L.unop.len) // IsStructuredFamily F E d Set.univ G}
  map f := ↾fun G ↦ ⟨GraphInf.map f.unop.toOrderHom ⁻¹' G.1, G.2.pullback f.unop.toOrderHom⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun G ↦ Subtype.ext <| Set.ext fun z ↦
    Iff.of_eq (congrArg (· ∈ G.1) (GraphInf.map_id z))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun G ↦ Subtype.ext <| Set.ext fun z ↦
    Iff.of_eq (congrArg (· ∈ G.1)
      (GraphInf.map_comp (⇑g.unop.toOrderHom) (⇑f.unop.toOrderHom) z))

end Families

variable {d l : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- A bundle map to `θ*γ_d`, given by its graph, is a **lift of the Gauss map** through `θ` when it
sends each vertical vector to itself in `ℝ^∞`. -/
def IsLift (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)) : Prop :=
  ∀ z ∈ G, ⇑(TangentialFibre.vec z.2.snd) = place z.1.2

/-- The smooth families of `d`-manifolds in `ℝ^∞ × ℝ^k` with a lift of the Gauss map through `θ`. -/
def lifts (θ : C(X, TopCat.infiniteGrassmannian d)) (k : ℕ) :
    (families (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d k).Subcomplex where
  obj _ := {G | IsLift G.1}
  map _ _ hG _ hz := hG _ hz

end CobordismProgram.StrictLifts
