import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Trivialised

/-!
# Matrix models of affine groups

A normalised integral and a comatrix whose entries generate the functions on an affine group.

## Main definitions

* `HopfAlgebra.MatrixModel`: a normalised integral and a generating comatrix.
-/

noncomputable section

universe u

open TensorProduct Matrix RightComodule

namespace HopfAlgebra

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- A normalised integral and a comatrix generating the functions on the group. -/
structure MatrixModel where
  /-- The size of the matrices. -/
  n : ℕ
  /-- The comatrix. -/
  c : Fin n → Fin n → H
  /-- It is a comatrix. -/
  isComatrix : FDComod.IsComatrix (k := k) c
  /-- Its entries generate. -/
  adjoin_eq_top : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤
  /-- The integral. -/
  μ : H →ₗ[k] k
  /-- It is normalised and invariant. -/
  isIntegral : IsNormalizedIntegral μ

end HopfAlgebra
