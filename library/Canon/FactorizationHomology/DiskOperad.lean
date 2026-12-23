import Canon.FactorizationHomology.MfldOperad
import Canon.InfinityCat.FullSubcomplex

/-!
# The symmetric monoidal ∞-category of disks

The full symmetric monoidal subcategory of the ∞-category of finitary manifolds of dimension `n`
spanned by the finite disjoint unions of copies of `ℝ^n`.
-/

universe u

open CategoryTheory Simplicial

namespace FactorizationHomology

/-- The symmetric monoidal topological category of `n`-disks, as a simplicial subset of
`MfldOp n`: the full simplicial subset spanned by the finite families of manifolds each of
whose members is homeomorphic to a disjoint union of finitely many copies of `ℝ^n`, that is,
to `Fin m × ℝ^n` for some natural number `m` (possibly `0`).  Its vertices over the pointed set
`⟨1⟩` are these disjoint unions, and the morphisms between two of them form the space of all
embeddings, with the compact-open topology; no tangential structure is carried.

See more: ayala-francis-factorization-homology p.5 ; ayala-francis-factorization-homology p.12
Convention: the topologized category Disk_n (objects as in Definition 2.18, spaces of embeddings as in the list of notation), as an ∞-category by the coherent nerve, inside `MfldOp n`, so its structure map is the restriction of that of `MfldOp n`; ℝ^n is `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def DiskOp (n : ℕ) : (MfldOp.{u} n).Subcomplex :=
  InfinityCat.fullSubcomplex (MfldOp.{u} n)
    {S | ∀ i, ∃ m : ℕ, Nonempty (((MfldOp.family S).2 i) ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))}

end FactorizationHomology
