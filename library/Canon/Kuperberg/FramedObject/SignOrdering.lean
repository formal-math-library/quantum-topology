/-
The canonical sign-ordering of the circles of a Heegaard diagram.
-/
import Canon.Manifold3.HeegaardCode
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The canonical sign-ordering of the circles of a Heegaard diagram

A sign-ordering of a finite set is an order of its elements up to even permutations. The circles of
a minimal Heegaard diagram of an oriented 3-manifold have a canonical sign-ordering, once they are
oriented. It decides about the sign with which odd integrals enter Kuperberg's invariant.

Let `R` be the Heegaard surface. The lower circles are a basis of a Lagrangian subspace `L_l` of
`H₁(R; ℝ)`, the upper circles of a Lagrangian subspace `L_u`. If these are transverse, an order of
the circles is canonical when it is a positive basis of `H₁(R; ℝ)`. In general the circles are
replaced by bases of `L_l` and `L_u` which share a basis of `L_l ∩ L_u`.

## Main definitions

* `Kuperberg.IsSignOrdered o H₁ H₂ α β`: the order `α 0, β 0, α 1, β 1, …` of the circles of the
  Heegaard diagram `(α, β)` belongs to the canonical sign-ordering.
-/

open scoped Manifold ContDiff Real

namespace Kuperberg

/-- The integer `w` is the winding number of the circle-valued function `f` along the closed curve
`c`: the values `f (c (exp (i s)))` have a continuous angle `φ s` with `φ (2π) = φ 0 + 2π w`. -/
def HasWinding {M : Type*} (f : M → Circle) (c : Circle → M) (w : ℤ) : Prop :=
  ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ s, f (c (Circle.exp s)) = Circle.exp (φ s)) ∧
    φ (2 * π) = φ 0 + 2 * π * w

/-- The cycles `∑ u j • α j` and `∑ v j • β j` with real coefficients on the surface `R`, made of
closed curves `α j` and `β j`, are *homologous in `R`*: every continuous function from `R` to the
circle has the same total winding number along both. A class of `H₁(R; ℝ)` is determined by these
numbers, since the functions represent the classes of `H¹(R; ℤ)`. -/
def AreHomologous {M : Type*} [TopologicalSpace M] (R : Set M) {g : ℕ} (α β : Fin g → Circle → M)
    (u v : Fin g → ℝ) : Prop :=
  ∀ (f : M → Circle) (a b : Fin g → ℤ), ContinuousOn f R →
    (∀ j, HasWinding f (α j) (a j)) → (∀ j, HasWinding f (β j) (b j)) →
      ∑ j, u j * a j = ∑ j, v j * b j

/-- The intersection numbers of the lower and the upper circles of a Heegaard diagram: the entry
`(i, j)` is the sum of the signs `ε x` of the crossings `x` of the lower circle `i` and the upper
circle `j`, which stand in both lists `lower i` and `upper j`. -/
def intersectionMatrix {g c : ℕ} (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ) :
    Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun i j => ∑ x with x ∈ lower i ∧ x ∈ upper j, ((ε x : ℤ) : ℝ)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The order `α 0, β 0, α 1, β 1, …` of the oriented circles of the minimal Heegaard diagram
`(α, β)`, on the splitting of the oriented 3-manifold `M` into the lower handlebody `H₁` and the
upper handlebody `H₂`, belongs to the *canonical sign-ordering*: it is a positive basis of
`L_l ⊕ L_u`, the subspaces of `H₁(R; ℝ)` spanned by the lower and by the upper circles on
`R = H₁ ∩ H₂`, in the orientation which the symplectic one of `H₁(R; ℝ)` induces through the exact
sequence `0 → L_l ∩ L_u → L_l ⊕ L_u → H₁(R; ℝ) → (L_l ∩ L_u)* → 0`.  This is
proved in `Kuperberg.isSignOrdered_iff_exact_sequence`, for smooth circles and singular homology.

In detail, there are bases `∑ U i j • α j` of `L_l` and `∑ V i j • β j` of `L_u`, which together
have the orientation of the circles (`0 < det U * det V`), and a set `K` of indices, such that
* for `i` in `K` the `i`-th vectors of both are the same class of `H₁(R; ℝ)`, so that these vectors
  form a basis of `L_l ∩ L_u`;
* the intersection numbers of the remaining vectors, in this order, have a positive determinant.

See more: kuperberg-noninvolutory-hopf p.9
Convention: the order is `α₁, β₁, α₂, β₂, …`; base points lie off the crossings, else it is false (signs: `Manifold3.IsHeegaardCrossing`). The sequence of p.9 has the maps `x ↦ (x, -x)`, `(x, y) ↦ x + y`, `z ↦ (x ↦ x · z)`, so `x₁, x₁, x₂, x₂, …` is positive for a basis `x₁, x₂, …` of `L_l ∩ L_u`. -/
def IsSignOrdered (o : Manifold.Orientation I M) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) : Prop :=
  ∃ (c : ℕ) (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ) (K : Finset (Fin g))
    (U V : Matrix (Fin g) (Fin g) ℝ),
    Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε ∧ 0 < U.det * V.det ∧
    (∀ i ∈ K, AreHomologous (H₁ ∩ H₂) α β (U i) (V i)) ∧
    0 < ((U * intersectionMatrix lower upper ε * V.transpose).toSquareBlockProp (· ∉ K)).det

end Kuperberg
