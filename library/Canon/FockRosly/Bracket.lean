/-
The Fock–Rosly bracket of a ciliated graph on the functions of graph connections.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Combinatorics.CiliatedGraph
import Canon.LinearAlgebraicGroup.LieAlgebra
import Canon.RingTheory.Poisson.DeformationQuantization

/-!
# The Fock–Rosly bracket of a ciliated graph

A ciliated graph `Γ` with oriented edges and a linear algebraic group `G` give the space `G^E` of
graph connections, one element of `G` for each edge. The Lie algebra acts at each half-edge: by
`U ↦ U x` at the source of an edge and by `U ↦ -x U` at its target. A classical r-matrix `r`, a
solution of the classical Yang–Baxter equation with invariant symmetric part, gives a bracket of
functions, in which the order of the half-edges at each vertex decides between `r` and `-r₂₁`.

## Main definitions

* `LinearAlgebraicGroup.powerRegularFunctions G E`: the algebra `O(G^E)`.
* `LinearAlgebraicGroup.entryFun G e i j`: the matrix entry `(i, j)` of the factor `e`.
* `Combinatorics.CiliatedGraph.IsFockRoslyBracket Γ S G r P`: `P` is the Fock–Rosly bracket.
-/

open TensorProduct Combinatorics

noncomputable section

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

/-- The algebra `O(G^E)` of regular functions on the power `G^E` of a linear algebraic group `G`:
the functions on the families `E → G` generated, as a complex algebra, by the functions
`g ↦ f (g e)` for a factor `e` and a regular function `f` on `GL n ℂ`, that is, the restrictions
of the regular functions of `(GL n ℂ)^E`.

See more: standard textbooks
Convention: as functions on the complex points, which determine them; meant for finite `E` and Zariski closed `G`, when it is the coordinate ring of the affine variety `G^E`; for another subgroup, a sound generalisation, it is that ring for a closed subgroup in which `G` is dense. -/
def powerRegularFunctions (E : Type*) : Subalgebra ℂ ((E → G) → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun (p : E × regularFunctions n ℂ) (g : E → G) =>
    (p.2 : GL n ℂ → ℂ) (g p.1))

/-- The matrix entry `(i, j)` of the factor `e`, as a function on `G^E`. -/
def entryFun {E : Type*} (e : E) (i j : n) : powerRegularFunctions G E :=
  ⟨fun g => ((g e : GL n ℂ) : Matrix n n ℂ) i j, Algebra.subset_adjoin
    ⟨(e, ⟨fun u => (u : Matrix n n ℂ) i j, Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)⟩), rfl⟩⟩

end LinearAlgebraicGroup

namespace Combinatorics.CiliatedGraph

open LinearAlgebraicGroup

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)

/-- The half-edges `h` and `h'` meet the same vertex and `h` comes first after the cilium. -/
def Before (h h' : H) : Prop :=
  ∃ hv : Γ.vert h = Γ.vert h', (Γ.order (Γ.vert h')).lt ⟨h, hv⟩ ⟨h', rfl⟩

/-- The set `S` of half-edges is an orientation of the edges: it holds one end of each edge, the
source of the edge; the elements of `S` are then the edges.

See more: standard textbooks
Convention: an orientation of a graph given by half-edges is recorded as the set of the sources, so that `Γ.flip` gives the targets. -/
def IsOrientation (S : Set H) : Prop :=
  ∀ h, h ∈ S ↔ Γ.flip h ∉ S

/-- An end of the edge with source half-edge `h`: the target half-edge for `true`, the source
half-edge for `false`. -/
def edgeEnd (h : H) (b : Bool) : H :=
  if b then Γ.flip h else h

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

attribute [local instance] LieRing.ofAssociativeRing in
/-- The derivative of the entry `(i, j)` of the matrix `U` of an edge along `x` in the Lie
algebra acting at an end of the edge: `(U x) i j` at the source, for `false`, and `-(x U) i j` at
the target, for `true`. -/
def endField (b : Bool) (U : Matrix n n ℂ) (i j : n) : lieAlgebra G →ₗ[ℂ] ℂ :=
  Matrix.entryLinearMap ℂ ℂ i j ∘ₗ
    (if b then -LinearMap.mulRight ℂ U else LinearMap.mulLeft ℂ U) ∘ₗ
      ((lieAlgebra G).incl : lieAlgebra G →ₗ[ℂ] Matrix n n ℂ)

open Classical in
/-- The tensor that couples two half-edges: at a common vertex `r` if the first comes first and
`-r₂₁` if it comes last, the antisymmetric part of `r` on a half-edge and itself, and `0` for
half-edges at different vertices. -/
def coupling (r : lieAlgebra G ⊗[ℂ] lieAlgebra G) (h h' : H) :
    lieAlgebra G ⊗[ℂ] lieAlgebra G :=
  if h = h' then (2 : ℂ)⁻¹ • (r - TensorProduct.comm ℂ _ _ r)
  else if Γ.Before h h' then r
  else if Γ.Before h' h then -TensorProduct.comm ℂ _ _ r else 0

attribute [local instance] LieRing.ofAssociativeRing in
/-- The Poisson structure `P` on `O(G^E)` is the **Fock–Rosly bracket** of the ciliated graph `Γ`
with edges oriented by `S` and of the classical r-matrix `r`. The three clauses are:

* `S` holds one half-edge of each edge, its source, so that `G^S` is one copy of `G` for each
  edge;
* `r` is a classical r-matrix, as is the classical limit of a quantum R-matrix: it solves the
  classical Yang–Baxter equation and its symmetric part `r + r₂₁` is invariant;
* `P` is given by the bivector `∑_v (∑_(h < h') r^ab ξ^h_a ∧ ξ^h'_b + ½ ∑_h r^ab ξ^h_a ∧ ξ^h_b)`,
  for the fields `ξ^h_x` that move the edge of the half-edge `h` by `U ↦ U x` at its source and by
  `U ↦ -x U` at its target. As the matrix entries and the inverse determinants generate `O(G^E)`
  and a bracket is a derivation in each argument, the bracket is determined by its values on
  entries: for entries of the edges `e`, `f` it is the sum over the ends of `e` and `f` of the
  coupling tensor contracted with the derivatives of the two entries.

See more: bzbj-integrating-quantum-groups p.51 ; bzbj-integrating-quantum-groups p.50
Convention: any ciliated graph and r-matrix (source: one vertex, r the limit of that of a reductive group); `ξ ∧ η (f, g) = ξf ηg - ξg ηf`, so a pair `h < h'` carries `r` and a half-edge with itself `(r - r₂₁) / 2`; the fields differentiate the left action `f ↦ f (h(target)⁻¹ U h(source))` of the gauge group. -/
def IsFockRoslyBracket (S : Set H) (r : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    (P : PoissonAlgebra ℂ (powerRegularFunctions G S)) : Prop :=
  Γ.IsOrientation S ∧
  (LieAlgebra.IsClassicalYangBaxter ℂ r ∧
    ∀ x : lieAlgebra G, ⁅x, r + TensorProduct.comm ℂ _ _ r⁆ = 0) ∧
  ∀ (e f : S) (i j k l : n) (g : S → G),
    (P.bracket (entryFun G e i j) (entryFun G f k l)).1 g =
      ∑ a : Bool, ∑ b : Bool,
        TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
            (endField G a ((g e : GL n ℂ) : Matrix n n ℂ) i j)
            (endField G b ((g f : GL n ℂ) : Matrix n n ℂ) k l))
          (coupling Γ G r (Γ.edgeEnd e.1 a) (Γ.edgeEnd f.1 b))

end Combinatorics.CiliatedGraph
