import Canon.AlgebraicTopology.SimplicialSpace.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Topology.Category.TopCat.Adjunctions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for `SimplicialSpace`
-/

namespace SimplicialSpace

universe u

open CategoryTheory Opposite Simplicial

/-- The simplicial space of tuples of points of a space `X`: its space of `n`-simplices is
`X^{n+1}`, the space of maps `{0, …, n} → X`, and a nonstrictly increasing map
`{0, …, m} → {0, …, n}` acts by reindexing tuples. -/
def tuples (X : Type u) [TopologicalSpace X] : SimplicialSpace.{u} where
  obj n := TopCat.of (Fin (n.unop.len + 1) → X)
  map f := TopCat.ofHom ⟨fun x i => x (f.unop.toOrderHom i), by fun_prop⟩

/-- The space of `0`-simplices of the simplicial space of tuples of `X` is `X`. -/
def tuplesZeroHomeomorph (X : Type u) [TopologicalSpace X] :
    ((tuples X).obj (op ⦋0⦌)) ≃ₜ X :=
  Homeomorph.funUnique (Fin 1) X

/-- In the simplicial space of tuples the face map `d_i` deletes the `i`-th entry of a tuple. -/
theorem tuples_δ_apply (X : Type u) [TopologicalSpace X] (n : ℕ) (i : Fin (n + 2))
    (x : Fin (n + 2) → X) (j : Fin (n + 1)) :
    ((tuples X).δ i).hom x j = x (i.succAbove j) :=
  rfl

/-- In the simplicial space of tuples the degeneracy map `s_i` repeats the `i`-th entry of a
tuple. -/
theorem tuples_σ_apply (X : Type u) [TopologicalSpace X] (n : ℕ) (i : Fin (n + 1))
    (x : Fin (n + 1) → X) (j : Fin (n + 2)) :
    ((tuples X).σ i).hom x j = x (i.predAbove j) :=
  rfl

/-- On the pair `(0, 1)` of real numbers, the two face maps of the simplicial space of tuples of
`ℝ` take the values `d_0 = 1` and `d_1 = 0`; they differ. -/
theorem tuples_δ_real :
    ((tuples ℝ).δ (0 : Fin 2)).hom ![0, 1] 0 = 1 ∧ ((tuples ℝ).δ (1 : Fin 2)).hom ![0, 1] 0 = 0 := by
  constructor <;> simp [tuples_δ_apply, Fin.succAbove]

/-- A simplicial set, with the discrete topology on each set of simplices, is a simplicial
space. -/
def ofSSet (S : SSet.{u}) : SimplicialSpace.{u} :=
  S ⋙ TopCat.discrete

/-- In the simplicial space of a simplicial set every set of simplices is open. -/
theorem ofSSet_isOpen (S : SSet.{u}) (n : SimplexCategoryᵒᵖ) (U : Set ((ofSSet S).obj n)) :
    IsOpen U :=
  ⟨⟩

/-- The structure maps of a simplicial space are continuous. -/
theorem continuous_map (X : SimplicialSpace.{u}) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    Continuous (X.map f).hom :=
  (X.map f).hom.continuous

/-- The structure maps of a simplicial space compose contravariantly: the map of `g ∘ f` is the
map of `g` followed by the map of `f`. -/
theorem map_comp_apply (X : SimplicialSpace.{u}) {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (x : X.obj (op c)) : (X.map (f ≫ g).op).hom x = (X.map f.op).hom ((X.map g.op).hom x) := by
  rw [op_comp, X.map_comp]
  rfl

/-- The first simplicial identity in a simplicial space: `d_i d_{j+1} = d_j d_i` for `i ≤ j`. -/
theorem δ_comp_δ_apply (X : SimplicialSpace.{u}) {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j)
    (x : X.obj (op ⦋n + 2⦌)) :
    (X.δ i).hom ((X.δ j.succ).hom x) = (X.δ j).hom ((X.δ i.castSucc).hom x) :=
  congrArg (fun φ => φ.hom x) (SimplicialObject.δ_comp_δ X H)

/-- A degeneracy followed by the face with the same index is the identity: `d_i s_i = id`; so
each degeneracy map of a simplicial space is injective. -/
theorem σ_injective (X : SimplicialSpace.{u}) {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (X.σ i).hom := by
  intro x y h
  have key : ∀ z, (X.δ i.castSucc).hom ((X.σ i).hom z) = z := fun z =>
    congrArg (fun φ => φ.hom z) (SimplicialObject.δ_comp_σ_self X (i := i))
  rw [← key x, ← key y, h]

/-- Forgetting the topologies of a simplicial space leaves a simplicial set with the same
simplices. -/
def toSSet (X : SimplicialSpace.{u}) : SSet.{u} :=
  X ⋙ forget TopCat

/-- Forgetting the topology of the simplicial space of a simplicial set gives the simplicial
set back. -/
theorem toSSet_ofSSet (S : SSet.{u}) : toSSet (ofSSet S) = S :=
  rfl

end SimplicialSpace
