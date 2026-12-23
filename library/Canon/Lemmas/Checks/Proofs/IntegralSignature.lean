/-
The signature of a closed manifold is that of the integral intersection form modulo torsion.
-/
import Canon.Bridge.Proofs.Manifold.PoincareDualMap
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Checks.Manifold.Signature
import Canon.Lemmas.Manifold.SignatureExistsUnique

/-!
# The signature and the integral intersection form

The source defines the signature of a closed oriented manifold `M` of dimension `4k` by the
intersection form on `H^{2k}(M; ℤ)` modulo torsion: it is the number of positive minus the number of
negative eigenvalues of the matrix of that form in a basis.  `Manifold.IsSignature` takes the form
on `H^{2k}(M; ℝ)`.  The two agree.

## Main result

* `Checks.IntegralSignature.isSignature_iff`
-/

open AlgebraicTopology BordismB Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks.IntegralSignature

/-- The cohomology of degree `p` of a closed oriented manifold modulo its torsion subgroup. -/
abbrev CohomologyModTorsion {m : ℕ} (M : ClosedOrientedManifold m) (p : ℕ) : Type :=
  singularCohomologyB ℤ M.carrier ℤ p ⧸ Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ p)

/-- The intersection form on the middle cohomology modulo torsion exists. -/
theorem exists_intersectionForm {m : ℕ} (M : ClosedOrientedManifold (m + 1 + (m + 1))) :
    ∃ Q : LinearMap.BilinForm ℤ (CohomologyModTorsion M (m + 1)),
      M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) := by
  obtain ⟨z, hz⟩ := M.exists_isFundamentalCycle
  exact ⟨LinearMap.torsionQuotient₂
    ((singularCohomologyB.kronecker ℤ M.carrier ℤ (m + 1)).compl₂ M.poincareDualMap), z, hz,
    fun φ ψ => (ClosedOrientedManifold.isPoincareDual_poincareDualMap
      (Submodule.Quotient.mk ψ)).kronecker_eq_linearCombination φ hz⟩

/-- The signature of a closed oriented manifold `M` of dimension `4k`, `k ≥ 1`, is the number of
positive minus the number of negative eigenvalues of the matrix `vᵢ · vⱼ` of its intersection form
in a basis `v` of `H^{2k}(M; ℤ)` modulo torsion. -/
theorem isSignature_iff {k : ℕ} (M : ClosedOrientedManifold (2 * (k + 1) + 2 * (k + 1))) (s : ℤ) :
    IsSignature (k + 1) M.orientation s ↔
      ∃ (Q : LinearMap.BilinForm ℤ (CohomologyModTorsion M (2 * (k + 1)))) (n : ℕ)
        (v : Basis (Fin n) ℤ (CohomologyModTorsion M (2 * (k + 1)))),
        M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) ∧
          s = ((LinearMap.BilinForm.toMatrix v Q).map (Int.cast : ℤ → ℝ)).signature := by
  have key {z : singularChain M.carrier (2 * (k + 1) + 2 * (k + 1))}
      (hz : IsFundamentalCycle M.orientation z)
      {R : QuadraticForm ℝ (relativeCohomology ℝ M.carrier ℝ
        ((𝓡 (2 * (k + 1) + 2 * (k + 1))).boundary M.carrier) (2 * (k + 1)))}
      (hR : ∀ φ, R (Submodule.Quotient.mk φ) = Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * (k + 1)) (2 * (k + 1)) φ.1 φ.1) z)
      {Q : LinearMap.BilinForm ℤ (CohomologyModTorsion M (2 * (k + 1)))}
      (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
      {n : ℕ} (v : Basis (Fin n) ℤ (CohomologyModTorsion M (2 * (k + 1)))) :
      ((LinearMap.BilinForm.toMatrix v Q).map (Int.cast : ℤ → ℝ)).signature =
        (sigPos R : ℤ) - (sigNeg R : ℤ) :=
    Signature.signature_toMatrix_eq hz.boundary_eq_zero (even_two_mul _)
      (Signature.span_range_intClassMap_of_compactSpace (𝓡 (2 * (k + 1) + 2 * (k + 1))) (by omega))
      (ClosedOrientedManifold.IsCupPairing.apply_mk_mk hQ hz) v
      ModelWithCorners.Boundaryless.boundary_eq_empty hR
  rw [isSignature_iff_exists_sigPos_sub_sigNeg]
  constructor
  · rintro ⟨z, R, hz, hR, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_intersectionForm (m := 2 * k + 1) M
    obtain ⟨n, ⟨v⟩⟩ := Signature.exists_basis_quotient_torsion (X := M.carrier)
      (m := 2 * (k + 1)) (𝓡 (2 * (k + 1) + 2 * (k + 1))) (by omega)
    exact ⟨Q, n, v, hQ, (key hz hR hQ v).symm⟩
  · rintro ⟨Q, n, v, hQ, rfl⟩
    obtain ⟨z, hz⟩ := M.exists_isFundamentalCycle
    obtain ⟨R, hR⟩ := IntersectionForm.exists_quadraticForm_of_boundary_mem hz.2.1
    exact ⟨z, R, hz, hR, key hz hR hQ v⟩

end Checks.IntegralSignature
