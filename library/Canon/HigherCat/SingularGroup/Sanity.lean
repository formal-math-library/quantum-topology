import Canon.HigherCat.SingularAction
import Canon.HigherCat.SingularGroup
import Canon.Lemmas.HigherCat.SingularGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# Tests for the simplicial group of a topological group

The product, the unit and the inverse of the group object on the extended singular complex of a
topological group `G` are computed pointwise, in the order of the group; the simplicial group of
the orthogonal group of the plane is not commutative, that of a commutative group is; in the
additive group of the real numbers the two coordinate functions of the extended `1`-simplex
multiply to the constant simplex at `1`; continuous homomorphisms induce homomorphisms of
simplicial groups; the simplicial group acts from the left on the extended singular complex of a
space on which `G` acts continuously from the left.
-/

namespace HigherCat.SingularGroupSanity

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

/-- The product of two simplices of the simplicial group of a topological group is their
pointwise product, the first factor on the left. -/
theorem mul_value (n : ℕ) (a b : (ContinuousMap.yonedaPresheaf extSimplexTop G) _⦋n⦌)
    (s : ExtSimplex n) :
    value ((extSing.grpObj G).mul.app (op ⦋n⦌) (a, b)) s = value a s * value b s :=
  rfl

/-- The unit of the simplicial group of a topological group is constant at the unit. -/
theorem one_value (n : ℕ) (x : (𝟙_ SSet.{u}) _⦋n⦌) (s : ExtSimplex n) :
    value ((extSing.grpObj G).one.app (op ⦋n⦌) x) s = 1 :=
  rfl

/-- The inverse of a simplex of the simplicial group of a topological group is its pointwise
inverse. -/
theorem inv_value (n : ℕ) (a : (ContinuousMap.yonedaPresheaf extSimplexTop G) _⦋n⦌)
    (s : ExtSimplex n) :
    value ((extSing.grpObj G).inv.app (op ⦋n⦌) a) s = (value a s)⁻¹ :=
  rfl

/-- The product of the vertices at two elements of the group is the vertex at their product. -/
theorem mul_vertexAt (g h : G) :
    (extSing.grpObj G).mul.app (op ⦋0⦌) (vertexAt g, vertexAt h) = vertexAt (g * h) :=
  rfl

/-- A continuous homomorphism of topological groups induces a homomorphism of monoid objects
between their simplicial groups. -/
theorem isMonHom_map {H : Type u} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) : IsMonHom (extSing.map (φ : C(G, H))) :=
  inferInstance

/-- The simplicial group acts from the left: for a continuous left action of `G` on a space `X`,
the pointwise action of the simplices of `G` on the simplices of `X` of the same dimension is a
map of simplicial sets, and acting by a product, taken in the simplicial group of `G`, is acting
by the second factor and then by the first.  For a group that is not commutative this tells the
product from the product in the opposite order. -/
theorem exists_smul_mul (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    ∃ act : ContinuousMap.yonedaPresheaf extSimplexTop G ⊗
        ContinuousMap.yonedaPresheaf extSimplexTop X ⟶
          ContinuousMap.yonedaPresheaf extSimplexTop X,
      (∀ (n : ℕ) (a : (ContinuousMap.yonedaPresheaf extSimplexTop G) _⦋n⦌)
        (x : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋n⦌) (s : ExtSimplex n),
        value (act.app (op ⦋n⦌) (a, x)) s = value a s • value x s) ∧
      (extSing.grpObj G).mul ▷ ContinuousMap.yonedaPresheaf extSimplexTop X ≫ act =
        (α_ _ _ _).hom ≫ ContinuousMap.yonedaPresheaf extSimplexTop G ◁ act ≫ act :=
  ⟨(extSing.modObj G X).smul, fun _ _ _ _ => rfl, (extSing.modObj G X).mul_smul⟩

/-- The inverse of the vertex at an element of the group is the vertex at its inverse. -/
theorem inv_vertexAt (g : G) :
    (extSing.grpObj G).inv.app (op ⦋0⦌) (vertexAt g) = vertexAt g⁻¹ :=
  rfl

/-- The unit of the simplicial group of a topological group, in dimension `0`, is the vertex at
the unit of the group. -/
theorem one_vertexAt (x : (𝟙_ SSet.{u}) _⦋0⦌) :
    (extSing.grpObj G).one.app (op ⦋0⦌) x = vertexAt 1 :=
  rfl

end

/-! ### The orthogonal group of the plane -/

/-- The reflection of the plane in the first coordinate axis. -/
def reflection : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The rotation of the plane by a quarter turn. -/
def quarterTurn : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The simplicial group of the orthogonal group of the plane is not commutative: the vertices at
a reflection and at a quarter turn do not commute. -/
theorem orthogonal_two_not_comm :
    (extSing.grpObj (Matrix.orthogonalGroup (Fin 2) ℝ)).mul.app (op ⦋0⦌)
        (vertexAt reflection, vertexAt quarterTurn) ≠
      (extSing.grpObj (Matrix.orthogonalGroup (Fin 2) ℝ)).mul.app (op ⦋0⦌)
        (vertexAt quarterTurn, vertexAt reflection) := by
  rw [mul_vertexAt, mul_vertexAt]
  intro h
  have h1 : reflection * quarterTurn = quarterTurn * reflection := by
    have := congrArg (fun σ => value σ (ExtSimplex.vertex 0)) h
    exact this
  have h2 := congrArg (fun A : Matrix.orthogonalGroup (Fin 2) ℝ => A.1 0 1) h1
  simp [reflection, quarterTurn] at h2
  norm_num at h2

/-! ### Commutative groups and simplices that are not constant -/

/-- The simplicial group of a commutative topological group is commutative in every dimension;
for the orthogonal group of the plane it is not (`orthogonal_two_not_comm`). -/
theorem mul_comm_of_commGroup (G : Type u) [TopologicalSpace G] [CommGroup G]
    [IsTopologicalGroup G] (n : ℕ) (a b : (ContinuousMap.yonedaPresheaf extSimplexTop G) _⦋n⦌) :
    (extSing.grpObj G).mul.app (op ⦋n⦌) (a, b) = (extSing.grpObj G).mul.app (op ⦋n⦌) (b, a) :=
  ContinuousMap.ext fun s => mul_comm ((show C(ExtSimplex n, G) from a) s) _

/-- A product of simplices that are not constant: in the group of the real numbers under
addition, written multiplicatively, the two coordinate functions `x₀` and `x₁` of the extended
`1`-simplex are `1`-simplices, and their product is the constant simplex at the number `1`, since
`x₀ + x₁ = 1` on the extended simplex. -/
theorem mul_coordinates :
    ∃ a b : (ContinuousMap.yonedaPresheaf extSimplexTop (Multiplicative ℝ)) _⦋1⦌,
      (∀ s, value a s = Multiplicative.ofAdd (s.1 0)) ∧
        (∀ s, value b s = Multiplicative.ofAdd (s.1 1)) ∧
          ∀ s, value ((extSing.grpObj (Multiplicative ℝ)).mul.app (op ⦋1⦌) (a, b)) s =
            Multiplicative.ofAdd 1 := by
  have hc : ∀ i : Fin 2, Continuous fun s : ExtSimplex 1 => Multiplicative.ofAdd (s.1 i) :=
    fun i => continuous_ofAdd.comp ((continuous_apply i).comp continuous_subtype_val)
  refine ⟨(⟨_, hc 0⟩ : C(ExtSimplex 1, Multiplicative ℝ)),
    (⟨_, hc 1⟩ : C(ExtSimplex 1, Multiplicative ℝ)), fun s => rfl, fun s => rfl, fun s => ?_⟩
  have h := s.2
  rw [Fin.sum_univ_two] at h
  exact (ofAdd_add (s.1 0) (s.1 1)).symm.trans (congrArg Multiplicative.ofAdd h)

end HigherCat.SingularGroupSanity
