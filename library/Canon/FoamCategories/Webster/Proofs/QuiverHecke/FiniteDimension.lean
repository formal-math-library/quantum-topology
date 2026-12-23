/-
Lemmas only: bounded projective dimension over the quiver Hecke algebras of a finite type.
-/
import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Lemmas.YangianWord.ColourBound
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.Bridge
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.GlobalDimension

/-!
# Finite projective resolutions in finite type

In finite type every non-zero weight pairs positively with some simple coroot, so the
finite-dimensional modules of each quiver Hecke algebra on which the dots are nilpotent have
bounded projective dimension.

## Main results

* `FloerLinks.Webster.QuiverHecke.exists_forall_hasProjectiveDimensionLT`
-/

noncomputable section

namespace FloerLinks.Webster.QuiverHecke

open CategoryTheory Matrix

universe u v

variable {I : Type u} [Fintype I] {C : QuantumGroup.CartanDatum I}

/-- In finite type every non-zero weight pairs positively with some simple coroot. -/
theorem exists_pos_pairing (hC : C.IsFiniteType) (μ : I →₀ ℕ) (hμ : μ ≠ 0) :
    ∃ i, 0 < ∑ j, (μ j : ℤ) * C.toOther.a i j := by
  by_contra h
  simp only [not_exists, not_lt, QuantumGroup.CartanDatum.toOther_a] at h
  have hne : (fun i => (μ i : ℤ)) ≠ 0 := fun h0 =>
    hμ (Finsupp.ext fun i => by simpa using congrFun h0 i)
  refine (hC _ hne).not_ge ?_
  rw [QuantumGroup.CartanDatum.rootNorm_eq_dotProduct]
  refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  show ∑ j, (C.d i : ℤ) * C.cartan i j * (μ j : ℤ) ≤ 0
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (by simpa only [mul_comm] using h i)

/-- **Finite projective resolutions**: in finite type the finite-dimensional modules of a quiver
Hecke algebra on which the dots are nilpotent have bounded projective dimension. -/
theorem exists_forall_hasProjectiveDimensionLT {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} (hC : C.IsFiniteType)
    (hQ : KLR.IsParameterPolynomials C Q) (ν : Multiset I) :
    ∃ b : ℕ, ∀ (M : Type (max u v)) [AddCommGroup M] [Module (KLRAlgebra Q ν) M] [Module k M]
      [IsScalarTower k (KLRAlgebra Q ν) M] [FiniteDimensional k M],
      (∀ (a : Fin (Multiset.card ν)) (i : KLRAlgebra.Seq ν),
        IsNilpotent (Algebra.lsmul k k M (KLRAlgebra.dot Q a i))) →
      HasProjectiveDimensionLT (ModuleCat.of (KLRAlgebra Q ν) M) b := by
  obtain ⟨b, hb⟩ := exists_hasNilpotentBound_sizeAlgebra (P := hQ.toOther)
    (exists_pos_pairing hC) (Multiset.card ν)
  exact ⟨b + 1, fun M _ _ _ _ _ hM => hasProjectiveDimensionLT_klrAlgebra hQ hb M hM⟩

end FloerLinks.Webster.QuiverHecke

end
