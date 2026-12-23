import Canon.HigherCat.SingularAction
import Canon.Lemmas.HigherCat.SingularGroup
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Tests for the simplicial action induced by a continuous group action

The action of the extended singular complex of a topological group `G` on that of a space `X`
with a continuous action of `G` is computed pointwise; for the action of a group on itself by
left multiplication it is the multiplication of the simplicial group; the non-zero real numbers
acting on the real line by multiplication give an action that moves vertices; continuous
equivariant maps induce maps of module objects.
-/

namespace HigherCat.SingularActionSanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord

universe u

/-- The value of a simplex of the extended singular complex at a point of the extended
simplex. -/
def value {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋n⦌) (s : ExtSimplex n) :
    X :=
  (show C(ExtSimplex n, X) from σ) s

/-- The vertex of the extended singular complex at a point of the space. -/
def vertexAt {X : Type u} [TopologicalSpace X] (x : X) :
    (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋0⦌ :=
  ContinuousMap.const (ExtSimplex 0) x

section

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
variable (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A simplex of the simplicial group acts on a simplex of the space pointwise. -/
theorem smul_value (n : ℕ) (g : (ContinuousMap.yonedaPresheaf extSimplexTop G) _⦋n⦌)
    (x : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋n⦌) (s : ExtSimplex n) :
    value ((extSing.modObj G X).smul.app (op ⦋n⦌) (g, x)) s =
      value g s • value x s :=
  rfl

/-- The vertex at a group element acts on the vertex at a point by the given action. -/
theorem smul_vertexAt (g : G) (x : X) :
    (extSing.modObj G X).smul.app (op ⦋0⦌) (vertexAt g, vertexAt x) =
      vertexAt (g • x) :=
  rfl

/-- For the action of a topological group on itself by left multiplication, the induced action
of its simplicial group on itself is the multiplication. -/
theorem smul_eq_mul :
    (extSing.modObj G G).smul = (extSing.grpObj G).mul :=
  rfl

/-- A continuous equivariant map induces a map of module objects over the simplicial group. -/
theorem isModHom_map {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop G) (extSing.map f) :=
  extSing.isModHom_map f hf

end

/-! ### The non-zero real numbers acting on the real line -/

/-- For the non-zero real numbers acting on the real line by multiplication, the vertex at `-1`
moves the vertex at `1` to the vertex at `-1`, so the action is not trivial. -/
theorem units_smul_vertexAt :
    (extSing.modObj ℝˣ ℝ).smul.app (op ⦋0⦌)
        (vertexAt (-1 : ℝˣ), vertexAt (1 : ℝ)) = vertexAt (-1 : ℝ) ∧
      vertexAt (-1 : ℝ) ≠ vertexAt (1 : ℝ) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [smul_vertexAt]
    congr 1
    simp [Units.smul_def]
  · have h1 : (-1 : ℝ) = 1 := congrArg (fun σ => value σ (ExtSimplex.vertex 0)) h
    norm_num at h1

end HigherCat.SingularActionSanity
