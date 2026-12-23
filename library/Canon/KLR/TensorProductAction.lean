import Canon.KLR.StrandAddition
import Canon.KLR.TensorProductGrading
import Canon.GradedModule.Restriction
import Canon.GradedModule.Shift
import Canon.Lemmas.KLR.StrandAddition

/-!
# Induction and restriction functors of Webster's tensor product algebras

Adding a black strand with label `j` at the far right of a diagram is a homomorphism
`ν_j : T^λ_ν → T^λ_{ν + j}` between the blocks of Webster's tensor product algebra that
preserves the degrees but not the unit. Along it, graded modules are induced and restricted.

## Main definitions

* `KLR.TensorProductAlgebra.induction c d Q lam ν j`: the functor `F_j`, induction along `ν_j`.
* `KLR.TensorProductAlgebra.restriction c d Q lam ν j`: the functor `E_j`, restriction along
  `ν_j` followed by a shift of the grading.
-/

universe u v

open CategoryTheory

namespace KLR

namespace TensorProductAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)

/-- The induction functor `F_j` of Webster's tensor product algebra, from the graded modules
over the block `T^λ_ν` to the graded modules over the block `T^λ_{ν + j}`: the extension of
scalars `M ↦ T^λ_{ν + j} e ⊗ M` along the homomorphism `ν_j : T^λ_ν → T^λ_{ν + j}` that adds a
black strand with label `j` at the far right, where `e = ν_j(1)`. The grading is not shifted:
the class of `b ⊗ m` has the sum of the degrees of `b` and `m`.

Convention: modules are left modules, where the source has right modules and writes `- ⊗ β`; the functor is defined on all graded modules, finite-dimensional or not.

See more: webster-knot-invariants-higher-rep p.43 -/
noncomputable def induction (j : I) :
    GradedModuleCatB (grading c d Q lam ν) ⥤ GradedModuleCatB (grading c d Q lam (ν + {j})) :=
  GradedModuleCatB.induce (A := TensorProductAlgebra Q lam ν)
    (B := TensorProductAlgebra Q lam (ν + {j})) (σ := Submodule k (TensorProductAlgebra Q lam ν))
    (τ := Submodule k (TensorProductAlgebra Q lam (ν + {j}))) (𝒜 := grading c d Q lam ν)
    (ℬ := grading c d Q lam (ν + {j})) (addStrand Q lam ν j)
    fun _ _ ha => addStrand_mem_grading Q lam j c d ha

/-- The restriction functor `E_j` of Webster's tensor product algebra, from the graded modules
over the block `T^λ_{ν + j}` to the graded modules over the block `T^λ_ν`: the restriction of
scalars `N ↦ e N` along the homomorphism `ν_j : T^λ_ν → T^λ_{ν + j}` that adds a black strand
with label `j` at the far right, where `e = ν_j(1)`, followed by the shift of the grading down
by `⟨μ, α_j⟩ - d_j`. Here `μ = λ₁ + ⋯ + λ_ℓ - ∑_{i ∈ ν} α_i` is the weight of the block `ν`,
so that `⟨μ, α_j⟩ = ∑_m d_j ⟨h_j, λ_m⟩ - ∑_{i ∈ ν} j · i`: an element of degree `n` of `e N`
has degree `n - (⟨μ, α_j⟩ - d_j)` in `E_j N`.

Convention: left modules, as in Khovanov–Lauda's `N ↦ e N`; Webster's `- ⊗ β` is on right modules, which are left ones by reflecting diagrams in a horizontal line (fixes `ν_j` and degrees). The shift lowers degrees by `⟨μ, α_j⟩ - d_j` (Def. 3.15; `⟦a⟧` raises by `a`); `c j i` is `j · i`.

See more: webster-knot-invariants-higher-rep p.43
See more: webster-knot-invariants-higher-rep p.23
See more: khovanov-lauda-i p.31 -/
noncomputable def restriction (j : I) :
    GradedModuleCatB (grading c d Q lam (ν + {j})) ⥤ GradedModuleCatB (grading c d Q lam ν) :=
  GradedModuleCatB.restrict (A := TensorProductAlgebra Q lam ν)
      (B := TensorProductAlgebra Q lam (ν + {j})) (σ := Submodule k (TensorProductAlgebra Q lam ν))
      (τ := Submodule k (TensorProductAlgebra Q lam (ν + {j}))) (𝒜 := grading c d Q lam ν)
      (ℬ := grading c d Q lam (ν + {j})) (addStrand Q lam ν j)
      (fun _ _ ha => addStrand_mem_grading Q lam j c d ha) ⋙
    shiftFunctor (GradedModuleCatB (grading c d Q lam ν))
      (-(∑ m, d j * (lam m j : ℤ) - (ν.map fun i => c j i).sum - d j))

end TensorProductAlgebra

end KLR
