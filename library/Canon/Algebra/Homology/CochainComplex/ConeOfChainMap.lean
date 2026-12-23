import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The mapping cone of a chain map, by its matrix

The cone of a chain map `f : M ⟶ N` of cochain complexes, written out: `M` shifted by one plus
`N` in each degree, with differential `(m, n) ↦ (-d m, f m + d n)`.
`ConeOfChainMap/Sanity.lean` compares it with Mathlib's `CochainComplex.mappingCone`.
-/

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable {S : Type*} [Category S] [Preadditive S] [HasBinaryBiproducts S]

/-- The mapping cone of a chain map `f : M ⟶ N` of cochain complexes (differentials of degree
`+1`) over a preadditive category with binary biproducts: its object in degree `i` is
`M^{i+1} ⊕ N^i`, and its differential `M^{i+1} ⊕ N^i ⟶ M^{i+2} ⊕ N^{i+1}` has the matrix entries
`-d_M : M^{i+1} ⟶ M^{i+2}`, `f : M^{i+1} ⟶ N^{i+1}`, `0 : N^i ⟶ M^{i+2}` and `d_N : N^i ⟶ N^{i+1}`;
on elements, `(m, n) ↦ (-d m, f m + d n)`. The complexes need not be bounded.

See more: khovanov-functor-valued-tangles p.20
See more: bar-natan-tangles-cobordisms p.18 -/
noncomputable def coneOfChainMap {M N : CochainComplex S ℤ} (f : M ⟶ N) : CochainComplex S ℤ :=
  CochainComplex.of (fun i ↦ M.X (i + 1) ⊞ N.X i)
    (fun i ↦ biprod.desc (biprod.lift (-M.d (i + 1) (i + 1 + 1)) (f.f (i + 1)))
      (biprod.lift 0 (N.d i (i + 1))))
    (fun i ↦ by
      ext <;> simp)

end CochainComplex
