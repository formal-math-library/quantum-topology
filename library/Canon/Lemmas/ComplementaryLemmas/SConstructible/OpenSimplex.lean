import Canon.AlgebraicTopology.SimplicialComplex.Constructible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Open simplices of a polyhedron

The open simplex of a face is convex, so it is contractible and locally path-connected.

## Main results

* `ComplementaryLemmas.SConstructible.contractibleSpace_openSimplex`
* `ComplementaryLemmas.SConstructible.locallyPathConnectedSpace_openSimplex`
-/

open AbstractSimplicialComplex

namespace ComplementaryLemmas.SConstructible

variable {ι : Type}

/-- An open simplex is convex. -/
theorem convex_openSimplex (σ : Finset ι) : Convex ℝ (openSimplex σ) := by
  rintro x ⟨hx, hx', hx''⟩ y ⟨hy, hy', hy''⟩ a b ha hb hab
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ convex_Ioi (0 : ℝ) (hx' p hp) (hy' p hp) ha hb hab, ?_⟩
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hx p hp, hy p hp, smul_zero, smul_zero,
      add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx'', hy'', mul_one, hab]

/-- The open simplex of a nonempty set of vertices is nonempty: it contains the barycentre. -/
theorem nonempty_openSimplex {σ : Finset ι} (hσ : σ.Nonempty) : (openSimplex σ).Nonempty := by
  classical
  refine ⟨fun p ↦ if p ∈ σ then (σ.card : ℝ)⁻¹ else 0, fun p hp ↦ if_neg hp, fun p hp ↦ ?_, ?_⟩
  · refine lt_of_lt_of_eq ?_ (if_pos hp).symm
    exact inv_pos.2 (Nat.cast_pos.2 hσ.card_pos)
  · rw [Finset.sum_congr rfl fun p hp ↦ if_pos hp, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hσ.card_pos.ne')]

variable (K : AbstractSimplicialComplex ι)

/-- The open simplex of a face, as a subspace of the polyhedron and of the vector space. -/
def openSimplexHomeomorph {σ : Finset ι} (hσ : σ ∈ K) :
    {x : K.polyhedron // x.1 ∈ openSimplex σ} ≃ₜ openSimplex σ where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, σ, hσ, x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {K}

/-- The open simplex of a face is contractible. -/
theorem contractibleSpace_openSimplex {σ : Finset ι} (hσ : σ ∈ K) :
    ContractibleSpace {x : K.polyhedron // x.1 ∈ openSimplex σ} :=
  (openSimplexHomeomorph K hσ).contractibleSpace_iff.2
    ((convex_openSimplex σ).contractibleSpace
      (nonempty_openSimplex (K.isRelLowerSet_faces (show σ ∈ K.faces from hσ)).1))

/-- The open simplex of a face is locally path-connected. -/
theorem locallyPathConnectedSpace_openSimplex {σ : Finset ι} (hσ : σ ∈ K) :
    LocallyPathConnectedSpace {x : K.polyhedron // x.1 ∈ openSimplex σ} :=
  have := (convex_openSimplex σ).locallyPathConnectedSpace
  (openSimplexHomeomorph K hσ).isOpenEmbedding.locallyPathConnectedSpace

end ComplementaryLemmas.SConstructible
