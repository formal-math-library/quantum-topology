import Canon.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.ParameterPolynomials
import Canon.Lemmas.KLR.TensorProductGrading

/-!
# Webster's tensor product algebras as graded algebras

The instances that make the algebra `T̃^λ` of Stendhal diagrams and Webster's tensor product
algebra `T^λ` (in each block) `ℤ`-graded algebras, for a homogeneous matrix `Q` and integers
`d i` with `i · i = 2 * d i`, in particular for a choice of parameter polynomials of a Cartan
datum (`KLR.IsParameterPolynomials`). With them the graded modules over these algebras
(`GradedModuleCatB`) and their Grothendieck groups (`KTheory.GradedK0`) are available.
-/

universe u v

namespace KLR

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)
  [hQ : Fact (KLRAlgebra.IsHomogeneous c Q)] [hd : Fact (∀ i, c i i = 2 * d i)]

/-- For a homogeneous matrix `Q` and integers `d i` with `i · i = 2 * d i`, the degrees of the
diagrams (a dot on a strand with label `i` has degree `2 * d i`, a crossing of black strands
with labels `i`, `j` has degree `-(i · j)`, a crossing of a black strand with label `i` and
the red strand `λ_m` has degree `d i * lam m i`) make `T̃^λ` a `ℤ`-graded algebra: it is the
internal direct sum of its homogeneous components, which determines the decomposition. -/
noncomputable instance StendhalAlgebra.instGradedAlgebra :
    GradedAlgebra (StendhalAlgebra.grading c d Q lam ν) where
  toGradedMonoid := StendhalAlgebra.gradedMonoid c d Q lam
  toDecomposition :=
    { decompose' := (Equiv.ofBijective _ (StendhalAlgebra.isInternal_grading hQ.out hd.out)).symm
      left_inv := (Equiv.ofBijective _ (StendhalAlgebra.isInternal_grading hQ.out hd.out)).right_inv
      right_inv :=
        (Equiv.ofBijective _ (StendhalAlgebra.isInternal_grading hQ.out hd.out)).left_inv }

/-- For a homogeneous matrix `Q` and integers `d i` with `i · i = 2 * d i`, the degrees of the
diagrams make each block `T^λ_ν` of Webster's tensor product algebra a `ℤ`-graded algebra: it
is the internal direct sum of its homogeneous components, which determines the
decomposition. -/
noncomputable instance TensorProductAlgebra.instGradedAlgebra :
    GradedAlgebra (TensorProductAlgebra.grading c d Q lam ν) where
  toGradedMonoid := TensorProductAlgebra.gradedMonoid c d Q lam
  toDecomposition :=
    { decompose' :=
        (Equiv.ofBijective _ (TensorProductAlgebra.isInternal_grading hQ.out hd.out)).symm
      left_inv :=
        (Equiv.ofBijective _ (TensorProductAlgebra.isInternal_grading hQ.out hd.out)).right_inv
      right_inv :=
        (Equiv.ofBijective _ (TensorProductAlgebra.isInternal_grading hQ.out hd.out)).left_inv }

/-- The pairing of a Cartan datum has `i · i = 2 d_i`: with this instance the gradings of
`T̃^λ` and `T^λ` are available for the pairing `C.pairing` and the integers `d_i` of a Cartan
datum `C`. -/
instance instFactPairingSelf (C : QuantumGroup.CartanDatum I) :
    Fact (∀ i, C.pairing i i = 2 * (C.d i : ℤ)) :=
  ⟨CartanPairing.pairing_self C⟩

/-- A choice of parameter polynomials for a Cartan datum is homogeneous for the pairing of the
datum: with this instance the gradings of `T̃^λ` and `T^λ` are available for such a choice. -/
instance instFactIsHomogeneousPairing (C : QuantumGroup.CartanDatum I)
    (Q : I → I → MvPolynomial (Fin 2) k) [h : Fact (IsParameterPolynomials C Q)] :
    Fact (KLRAlgebra.IsHomogeneous C.pairing Q) :=
  ⟨CartanPairing.isHomogeneous_pairing C fun i j _ => h.out.isWeightedHomogeneous_pairing i j⟩

end KLR
