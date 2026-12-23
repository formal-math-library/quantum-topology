import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.Card

open CategoryTheory Simplicial

namespace SemiSimplexCategory

/-- Morphisms of `(Δ)₊` form a finite set.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
instance finite_hom (n m : SemiSimplexCategory) : Finite (n ⟶ m) :=
  Finite.of_injective (fun f ↦ (homEquiv f : Fin (n.len + 1) → Fin (m.len + 1)))
    (fun _ _ h ↦ homEquiv.injective (DFunLike.coe_injective h))

/-- Factorisations `a = γ ≫ β` of a morphism of `(Δ)₊` (the index set of the sum in 3.2.7).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
def Factorization {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : Type :=
  {x : Σ k : Fin (m + 1), (⦋n⦌ₛ ⟶ ⦋(k : ℕ)⦌ₛ) × (⦋(k : ℕ)⦌ₛ ⟶ ⦋m⦌ₛ) // x.2.1 ≫ x.2.2 = a}

/-- Finitely many factorisations.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
instance {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : Finite (Factorization a) := by
  unfold Factorization; infer_instance

/-- `(-1)^i` for a face map `δ_i` (the sum of the indices missed by an injection), as in
`∂_i^* = (-1)^i d(∂_i)` (printed page 89).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.8.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
def faceSign {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) : ℤ :=
  (-1) ^ (∑ j ∈ Finset.univ \ Finset.univ.image f, (j : ℕ))

end SemiSimplexCategory
