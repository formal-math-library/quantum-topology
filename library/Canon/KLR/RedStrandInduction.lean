import Canon.GradedModule.Restriction
import Canon.KLR.TensorProductGrading
import Canon.Lemmas.KLR.RedStrandAddition

/-!
# Induction and restriction along a new red strand

Let `lam = (λ₁, …, λ_ℓ)` be a list of weights and `λ⁻ = (λ₁, …, λ_{ℓ-1})` the list without its
last weight, `Fin.init lam`. Drawing one more red strand, with the weight `λ_ℓ`, on the right of
all strands of a Stendhal diagram is a homomorphism `T^{λ⁻}_ν → T^λ_ν` between the blocks of
Webster's tensor product algebras with black strands `ν`. It preserves the degrees but not the
unit, which goes to the sum `e_ℓ` of the idempotents of the triples whose last strand is red.
Along it, graded modules are induced and restricted.

## Main definitions

* `KLR.TensorProductAlgebra.redStrandFunctors.hom Q lam ν`: the homomorphism `T^{λ⁻}_ν → T^λ_ν`.
* `KLR.TensorProductAlgebra.redStrandFunctors c d Q lam ν`: the induction functor `I^ℓ_λ` and the
  restriction functor `I^R_λ`, as a pair.
-/

universe u v

open CategoryTheory

namespace KLR

namespace TensorProductAlgebra

section Hom

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin (l + 1) → I → ℕ) (ν : Multiset I)

/-- The homomorphism `T^{λ⁻}_ν → T^λ_ν` that draws one more red strand, with the last weight of
`lam`, on the right of all strands: the class of a diagram of `T̃^{λ⁻}` goes to the class of the
diagram `StendhalAlgebra.addRed Q lam` makes of it. The map is linear and multiplicative; it
is defined on the quotient because a violated triple stays violated when a red strand is added
on its right. -/
noncomputable def redStrandFunctors.hom :
    TensorProductAlgebra Q (Fin.init lam) ν →ₙₐ[k] TensorProductAlgebra Q lam ν :=
  (KLRAlgebra.quotLift (Rel Q (Fin.init lam) ν)
    ((mk Q lam (ν := ν)).toNonUnitalAlgHom.comp (StendhalAlgebra.addRed Q lam))
    (by
      rintro _ _ ⟨s, hs, rfl, rfl⟩
      change mk Q lam (StendhalAlgebra.addRed Q lam (StendhalAlgebra.idem Q (Fin.init lam) s)) =
        mk Q lam (StendhalAlgebra.addRed Q lam 0)
      rw [StendhalAlgebra.addRed_idem, map_zero, map_zero]
      exact idem_eq_zero_of_isViolated Q lam (hs.addRed lam)) :)

/-- Adding a red strand keeps the degrees. -/
theorem redStrandFunctors.hom_mem_grading (c : I → I → ℤ) (d : I → ℤ)
    {x : TensorProductAlgebra Q (Fin.init lam) ν} {n : ℤ}
    (hx : x ∈ grading c d Q (Fin.init lam) ν n) :
    redStrandFunctors.hom Q lam ν x ∈ grading c d Q lam ν n := by
  obtain ⟨x, hx, rfl⟩ := hx
  have h1 : redStrandFunctors.hom Q lam ν (mk Q (Fin.init lam) x) =
      mk Q lam (StendhalAlgebra.addRed Q lam x) :=
    KLRAlgebra.quotLift_mk (Rel Q (Fin.init lam) ν) _ _ x
  exact h1 ▸ mk_mem_grading Q lam c d (StendhalAlgebra.addRed_mem_grading Q lam c d hx)

end Hom

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin (l + 1) → I → ℕ) (ν : Multiset I)

/-- The induction functor `I^ℓ_λ` and the restriction functor `I^R_λ` of Webster's tensor
product algebras, as a pair of functors between the graded modules over the blocks `T^{λ⁻}_ν`
and `T^λ_ν`, where `λ⁻ = Fin.init lam` is the list `lam` without its last weight. Both are taken
along the homomorphism `redStrandFunctors.hom Q lam ν : T^{λ⁻}_ν → T^λ_ν` that draws the last
red strand on the right of all strands. Write `e_ℓ` for the image of the unit, the sum of the
idempotents of the triples whose last strand is red. The first functor sends a module `M` over
`T^{λ⁻}_ν` to `T^λ_ν e_ℓ ⊗ M`, the tensor product over `T^{λ⁻}_ν`, in which the class of
`b ⊗ m` has the sum of the degrees of `b` and `m`. The second functor sends a module `N` over
`T^λ_ν` to `e_ℓ N` with its degrees in `N`, on which `T^{λ⁻}_ν` acts through the homomorphism.

See more: webster-knot-invariants-higher-rep p.37
See more: webster-knot-invariants-higher-rep p.37
Convention: graded left modules: the source's right modules, read as left modules through the reflection of diagrams (its Ṁ), which commutes with the homomorphism, so M ⊗ e_ℓ T^λ is T^λ e_ℓ ⊗ M and N e_ℓ is e_ℓ N; all graded modules of one block ν; I_μ is the first functor for Fin.snoc lam μ. -/
noncomputable def redStrandFunctors :
    (GradedModuleCatB (grading c d Q (Fin.init lam) ν) ⥤ GradedModuleCatB (grading c d Q lam ν)) ×
      (GradedModuleCatB (grading c d Q lam ν) ⥤
        GradedModuleCatB (grading c d Q (Fin.init lam) ν)) :=
  (GradedModuleCatB.induce (A := TensorProductAlgebra Q (Fin.init lam) ν)
      (B := TensorProductAlgebra Q lam ν)
      (σ := Submodule k (TensorProductAlgebra Q (Fin.init lam) ν))
      (τ := Submodule k (TensorProductAlgebra Q lam ν)) (𝒜 := grading c d Q (Fin.init lam) ν)
      (ℬ := grading c d Q lam ν) (redStrandFunctors.hom Q lam ν)
      fun _ _ ha => redStrandFunctors.hom_mem_grading Q lam ν c d ha,
    GradedModuleCatB.restrict (A := TensorProductAlgebra Q (Fin.init lam) ν)
      (B := TensorProductAlgebra Q lam ν)
      (σ := Submodule k (TensorProductAlgebra Q (Fin.init lam) ν))
      (τ := Submodule k (TensorProductAlgebra Q lam ν)) (𝒜 := grading c d Q (Fin.init lam) ν)
      (ℬ := grading c d Q lam ν) (redStrandFunctors.hom Q lam ν)
      fun _ _ ha => redStrandFunctors.hom_mem_grading Q lam ν c d ha)

end TensorProductAlgebra

end KLR
