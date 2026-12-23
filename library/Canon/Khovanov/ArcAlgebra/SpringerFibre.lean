import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The Springer fibre of a nilpotent endomorphism

For an endomorphism `z` of a finite-dimensional complex inner product space `E` of dimension `N`,
the Springer fibre is the space of complete flags `0 = V₀ < V₁ < ⋯ < V_N = E` such that `z` maps
each `Vᵢ` into `Vᵢ₋₁`. It is given the classical (complex) topology of the flag variety: two flags
are close when the orthogonal projections onto their members are close.

The `(n,n)` Springer fibre is `SpringerFibre (twoBlockNilpotent n)`, where `twoBlockNilpotent n`
is the nilpotent operator of `ℂ²ⁿ` with two Jordan blocks of size `n`.

## Main definitions

* `Khovanov.SpringerFlag z`: the points of the Springer fibre.
* `Khovanov.SpringerFibre z`: the Springer fibre of `z`, a topological space.
* `Khovanov.twoBlockNilpotent n`: the standard nilpotent operator with two Jordan blocks of size
  `n`.
-/

universe u

open Module

namespace Khovanov

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The flags `0 = V₀ < V₁ < ⋯ < V_N = E`, `dim Vᵢ = i`, with `z Vᵢ₊₁ ⊆ Vᵢ` for all `i`,
continued by `Vᵢ = E` for `i ≥ N`, where the condition on `z` holds trivially. -/
def SpringerFlag (z : E →ₗ[ℂ] E) : Type u :=
  {V : ℕ → Submodule ℂ E // (∀ i, finrank ℂ (V i) = min i (finrank ℂ E)) ∧ Monotone V ∧
    ∀ i, (V (i + 1)).map z ≤ V i}

namespace SpringerFlag

variable {z : E →ₗ[ℂ] E}

/-- The member `Vᵢ` of the flag. -/
def space (V : SpringerFlag z) : ℕ → Submodule ℂ E :=
  V.1

@[simp]
theorem space_mk (V : ℕ → Submodule ℂ E) (h) : space (⟨V, h⟩ : SpringerFlag z) = V :=
  rfl

/-- `Vᵢ` has dimension `i`, up to the dimension of `E`. -/
theorem finrank_space (V : SpringerFlag z) (i : ℕ) :
    finrank ℂ (V.space i) = min i (finrank ℂ E) :=
  V.2.1 i

/-- The members increase. -/
theorem monotone_space (V : SpringerFlag z) : Monotone V.space :=
  V.2.2.1

/-- `z` lowers the position in the flag. -/
theorem map_space_succ_le (V : SpringerFlag z) (i : ℕ) : (V.space (i + 1)).map z ≤ V.space i :=
  V.2.2.2 i

@[ext]
theorem ext {V W : SpringerFlag z} (h : V.space = W.space) : V = W :=
  Subtype.ext h

variable [FiniteDimensional ℂ E]

/-- The classical topology on flags, that of a subspace of the product of Grassmannians: the
coarsest one for which the orthogonal projection onto each member depends continuously on the
flag. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (SpringerFlag z) :=
  TopologicalSpace.induced (fun V i => (V.space i).starProjection) inferInstance

end SpringerFlag

variable [FiniteDimensional ℂ E]

/-- The **Springer fibre** of an endomorphism `z` of a finite-dimensional complex inner product
space `E`: the topological space of the complete flags with `z Vᵢ ⊆ Vᵢ₋₁`, a subspace of the flag
variety with its classical topology. For `z` nilpotent these are the flags stabilised by `z`;
otherwise there are none.

See more: khovanov-crossingless-matchings-cohomology p.1
Convention: the condition on a flag is `z Vᵢ ⊆ Vᵢ₋₁`, and flags are indexed by the natural numbers, with `Vᵢ = E` for `i` at least the dimension; of the variety only the underlying space with its classical topology is kept. -/
noncomputable abbrev SpringerFibre (z : E →ₗ[ℂ] E) : TopCat.{u} :=
  TopCat.of (SpringerFlag z)

/-- The standard **nilpotent operator with two Jordan blocks of size `n`** on `ℂ²ⁿ`, with the
orthonormal basis `e (b, j)`, `b < 2`, `j < n`: it sends `e (b, j + 1)` to `e (b, j)` and
`e (b, 0)` to `0`.

See more: khovanov-crossingless-matchings-cohomology p.1
Convention: the fixed operator with two Jordan blocks of size `n` is the shift lowering the second index on `EuclideanSpace ℂ (Fin 2 × Fin n)`; any other choice has a homeomorphic Springer fibre. -/
noncomputable def twoBlockNilpotent (n : ℕ) :
    EuclideanSpace ℂ (Fin 2 × Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin n) where
  toFun v := WithLp.toLp 2 fun p =>
    if h : (p.2 : ℕ) + 1 < n then v (p.1, ⟨(p.2 : ℕ) + 1, h⟩) else 0
  map_add' v w := by ext p; by_cases h : (p.2 : ℕ) + 1 < n <;> simp [h]
  map_smul' c v := by ext p; by_cases h : (p.2 : ℕ) + 1 < n <;> simp [h]

end Khovanov
