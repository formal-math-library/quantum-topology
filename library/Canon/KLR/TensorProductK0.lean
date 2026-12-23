import Canon.KLR.TensorProductGrading
import Canon.KTheory.GradedK0
import Canon.Lemmas.GradedModule.Linear
import Canon.Lemmas.KTheory.IdemSingle
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.LaurentSeries

/-!
# Grothendieck groups of Webster's tensor product algebras

For a list `lam = (λ₁, …, λ_ℓ)` of weights, the algebra `T^λ` is the direct sum of its blocks
`T^λ_ν = KLR.TensorProductAlgebra Q lam ν`, one for each multiset `ν` of labels of black
strands, and a finitely generated graded projective `T^λ`-module is a finite direct sum of
such modules over the blocks. The Grothendieck group `K₀(T^λ)` is therefore the direct sum
`⨁ ν, KTheory.GradedK0 (KLR.TensorProductAlgebra.grading c d Q lam ν)` of the Grothendieck
groups of the blocks. It is a module over `ℤ[q, q⁻¹]`, it contains the classes of the
projective modules of the idempotents `e(i, κ)`, and it carries the Euler form.

## Main definitions

* `KLR.TensorProductAlgebra.projModule c d Q lam s`: the projective module `P^κ_i` of the
  idempotent `e(s)` of a Stendhal triple `s = (i, κ)`; its class in the Grothendieck group is
  `KTheory.SplitK0.of (projModule c d Q lam s)`.
* `KLR.TensorProductAlgebra.K0.IsEulerForm c d Q lam B`: the biadditive map `B` on `K₀(T^λ)`
  with values in the Laurent series `ℤ((q))` is the Euler form, the graded dimension of the
  spaces of homomorphisms.
-/

universe u v

open CategoryTheory DirectSum

namespace KLR

namespace TensorProductAlgebra

section Class

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin l → I → ℕ)

/-- The projective module `P^κ_i` of Webster's tensor product algebra `T^λ` for a sequence
`i = (i₁, …, i_n)` of labels of black strands and a placement `κ` of the red strands among them,
that is, for a Stendhal triple `s = (i, κ)`; the sequence is a plain one, without divided powers. A
map from this module to a graded module is a choice of a vector of degree `0` fixed by `e(i, κ)`
(`KLR.TensorProductAlgebra.exists_generator_projModule`).

Convention: a plain sequence `i`, without divided powers; the source's right module `e(i, κ) T^λ` is read as a left module, as for `KTheory.GradedK0`, twisting the action by the reflection of diagrams `a ↦ ȧ`, an anti-automorphism with `ė = e`: this is `T^λ e(i, κ)`, a module over the block `T^λ_ν` of `T^λ` that contains `e(i, κ)`.

These are the modules whose classes `[P^κ_i]` span `K₀(T^λ)` and go to the standard vectors `p^κ_i`
under the isomorphism of `K₀(T^λ)` with `V_λ^ℤ`. The module is the graded left module
`T^λ_ν e(i, κ)` over the block `T^λ_ν` of the multiset `ν` of the labels `i₁, …, i_n`, cut out of
`T^λ_ν` by the idempotent `e(i, κ)` of straight vertical strands, which has degree `0`, without
shift of the grading. It is finitely generated and projective, and it is given as an object of the
category of the finitely generated graded projective modules over the block, so that
`KTheory.SplitK0.of` gives its class `[P^κ_i]` in the Grothendieck group of the block. The source
writes `P^κ_i` as the right module `e(i, κ) T^λ`; a right module `M` becomes a left module `Ṁ` when
the action is twisted by the reflection of diagrams `a ↦ ȧ`, an anti-automorphism which fixes
`e(i, κ)`, and `x ↦ ẋ` is an isomorphism of left modules from `Ṗ^κ_i` onto `T^λ e(i, κ)`
(`KLR.TensorProductAlgebra.exists_addEquiv_projModule`). This twist identifies the Grothendieck
groups of right and of left modules, and takes the class of the source's module to the class of this
one: `KLR.TensorProductAlgebra.K0.exists_addEquiv_rightModules`.


See more: webster-knot-invariants-higher-rep p.46
See more: standard textbooks -/
noncomputable def projModule {ν : Multiset I} (s : StendhalTriple lam ν) :
    (GradedModuleCatB.isFGProjective (grading c d Q lam ν)).FullSubcategory :=
  ⟨IdemModule.gradedModule (grading c d Q lam ν) (fun _ : Unit => 0)
      (Matrix.of fun _ _ : Unit => idem Q lam s)
      (IdemModule.isHomog_single (grading c d Q lam ν)
        (mk_mem_grading Q lam c d (StendhalAlgebra.idem_mem_grading Q lam c d s)) 0),
    IdemModule.finite (IdemModule.single_mul_self (idem_mul_idem Q lam s)),
    IdemModule.projective (IdemModule.single_mul_self (idem_mul_idem Q lam s))⟩

end Class

section Euler

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin l → I → ℕ)

/-- The biadditive map `B` on the Grothendieck group `K₀(T^λ) = ⨁_ν K₀(T^λ_ν)` of Webster's tensor
product algebra over a field `k`, with values in the Laurent series `ℤ((q))` with integer
coefficients, is the Euler form `⟨[P], [P']⟩ = dim_q Hom(P, P')`, the graded dimension
`∑_n dim_k Hom(P, P'⟨n⟩) q ^ n` of the homomorphisms. The source has right modules, which give the
same group and the same form: `KLR.TensorProductAlgebra.K0.exists_addEquiv_rightModules`. There is
at most one such map, and for parameter polynomials of a Cartan datum there is one:
`KLR.TensorProductAlgebra.K0.existsUnique_isEulerForm`.

Convention: left modules, as for `KTheory.GradedK0`: an equivalent form of the source's right modules through the anti-automorphism reflecting diagrams, with equal values; the coefficient of `q ^ n` of the series counts the homomorphisms raising the degree by `n`, so `dim_q Hom(T^λ e, T^λ e') = dim_q e T^λ e'`; the variable `T` of `KTheory.GradedK0` shifts a module up, so on `K₀` it is the inverse of the source's `q`, and `B [P] (T • [P']) = q * B [P] [P']`; a dimension is `Module.finrank`, whose default `0` for an infinite-dimensional space is never used, every space of homomorphisms of one degree being required to be finite-dimensional.

The summands of different blocks are orthogonal, since there are no nonzero homomorphisms between
modules over different blocks. For finitely generated graded projective modules `P` and `P'` over
one block and every integer `n`, the space of the homomorphisms `P → P'` that raise the degree by
`n` is finite-dimensional over `k`, and its dimension is the coefficient of `q ^ n` in `B [P] [P']`;
these are the degree-preserving homomorphisms `P⟦n⟧ ⟶ P'` from the shift of `P` up by `n`, which are
those from `P` to the shift `P'⟨n⟩` of `P'` down by `n`.

See more: webster-knot-invariants-higher-rep p.27
See more: standard textbooks
See more: webster-knot-invariants-higher-rep p.44 -/
def K0.IsEulerForm
    (B : (⨁ ν, KTheory.GradedK0 (grading c d Q lam ν)) →+
      (⨁ ν, KTheory.GradedK0 (grading c d Q lam ν)) →+ LaurentSeries ℤ) : Prop :=
  (∀ (ν ν' : Multiset I) (x : KTheory.GradedK0 (grading c d Q lam ν))
      (y : KTheory.GradedK0 (grading c d Q lam ν')), ν ≠ ν' →
      B (DirectSum.of (fun ν => KTheory.GradedK0 (grading c d Q lam ν)) ν x)
        (DirectSum.of (fun ν => KTheory.GradedK0 (grading c d Q lam ν)) ν' y) = 0) ∧
    ∀ (ν : Multiset I) (P P' : GradedModuleCatB (grading c d Q lam ν))
      (hP : GradedModuleCatB.isFGProjective (grading c d Q lam ν) P)
      (hP' : GradedModuleCatB.isFGProjective (grading c d Q lam ν) P') (n : ℤ),
      Module.Finite k (P⟦n⟧ ⟶ P') ∧
        (B (DirectSum.of (fun ν => KTheory.GradedK0 (grading c d Q lam ν)) ν
              (KTheory.GradedK0.of P hP))
            (DirectSum.of (fun ν => KTheory.GradedK0 (grading c d Q lam ν)) ν
              (KTheory.GradedK0.of P' hP'))).coeff n =
          (Module.finrank k (P⟦n⟧ ⟶ P') : ℤ)

end Euler

end TensorProductAlgebra

end KLR
