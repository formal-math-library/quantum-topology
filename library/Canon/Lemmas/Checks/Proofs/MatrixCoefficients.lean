/-
The coefficients of the finite-dimensional corepresentations of a compact quantum group.
-/
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Decomposition.FiniteMultiplier
import Canon.QuantumGroup.Woronowicz.Proofs.MatrixCoefficients

/-!
# The coefficients of finite-dimensional corepresentations

The coefficients `⟪ξ, v η⟫` of all finite-dimensional unitary corepresentations `v` of a compact
quantum group form a linear space: a sum of two coefficients is a coefficient of the direct sum.
This space is spanned by the coefficients of the irreducible corepresentations, and for a compact
matrix quantum group it is a dense unital `*`-subalgebra.

## Main results

* `Checks.MatrixCoefficients.mem_matrixCoefficients_iff`: the span of the entries of the
  irreducible corepresentations is the set of all coefficients in the sense of
  `CompactMatrixQuantumGroup.IsMatrixCoefficient`.
* `Checks.MatrixCoefficients.exists_starSubalgebra`: these coefficients form a dense
  `*`-subalgebra.
-/

noncomputable section

open CompactMatrixQuantumGroup CStarMinTensor MultiplierAlgebra QuantumHaar
open StandardForms.CompactQuantumGroup
open scoped InnerProductSpace

universe u

namespace Checks.MatrixCoefficients

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- The coefficients of a finite-dimensional unitary corepresentation lie in the span of the
entries of the irreducible ones. -/
theorem mem_of_isMatrixCoefficient {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] {v : 𝓜(ℂ, compactTensor H A)}
    (hv : IsUnitaryCorepresentation Δ v) {ξ η : H} {c : A} (hc : IsMatrixCoefficient v ξ η c) :
    c ∈ matrixCoefficients Δ := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [hc.2 (Subsingleton.elim _ _)]
    exact zero_mem _
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  have hb := (stdOrthonormalBasis ℂ H).orthonormal
  have hzero : ∀ x : H, (∀ k, ⟪stdOrthonormalBasis ℂ H k, x⟫_ℂ = 0) → x = 0 := fun x hx => by
    rw [← (stdOrthonormalBasis ℂ H).sum_repr' x]
    simp [hx]
  have hcol : ∀ x : H, (∀ k, ⟪stdOrthonormalBasis ℂ H k, x⟫_ℂ = 0) →
      ∀ k, QuantumCorep.coeff e v x (stdOrthonormalBasis ℂ H k) = 0 := fun x hx k => by
    simp [hzero x hx]
  have hrow : ∀ x : H, (∀ k, ⟪stdOrthonormalBasis ℂ H k, x⟫_ℂ = 0) →
      ∀ k, QuantumCorep.coeff e v (stdOrthonormalBasis ℂ H k) x = 0 := fun x hx k => by
    simp [hzero x hx]
  have hmem := mem_irredSpan (Δ := Δ)
    (v := Matrix.of fun k l => QuantumCorep.coeff e v (stdOrthonormalBasis ℂ H k)
      (stdOrthonormalBasis ℂ H l))
    (fun i j => QuantumCorep.comul_coeff he hb hcol hv i j)
    (QuantumCorep.coeffMatrix_mem_unitary he hb hcol hrow hv.1)
  rw [QuantumCorep.eq_coeff_of_isMatrixCoefficient he hc, matrixCoefficients_eq_irredSpan,
    ← (stdOrthonormalBasis ℂ H).sum_repr' ξ, ← (stdOrthonormalBasis ℂ H).sum_repr' η]
  simp only [map_sum, map_smulₛₗ, sum_apply, smul_apply]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (sum_mem fun j _ =>
    Submodule.smul_mem _ _ (hmem j i))

/-- Every element of the span is a combination, with the product of two families of scalars, of
the entries of one unitary comultiplicative matrix: matrices are added along the diagonal. -/
theorem exists_eq_sum_smul {c : A} (hc : c ∈ irredSpan Δ) :
    ∃ (m : ℕ) (w : Matrix (Fin m) (Fin m) A) (x y : Fin m → ℂ), IsUnitaryCorepMatrix Δ w ∧
      c = ∑ i, ∑ j, (x i * y j) • w i j := by
  suffices h : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (w : Matrix ι ι A) (x y : ι → ℂ),
      IsComulMat Δ w ∧ w ∈ unitary (Matrix ι ι A) ∧ c = ∑ i, ∑ j, (x i * y j) • w i j by
    obtain ⟨ι, _, _, w, x, y, hw, hwu, rfl⟩ := h
    set e := (Fintype.equivFin ι).symm
    refine ⟨_, w.submatrix e e, x ∘ e, y ∘ e, ⟨submatrix_equiv_mem_unitary hwu e,
      hw.submatrix_equiv e⟩, ?_⟩
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (e.sum_comp _).symm
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨m, w, hw, hwu, -, k, l, rfl⟩ := hc
    refine ⟨Fin m, inferInstance, inferInstance, w, Pi.single k 1, Pi.single l 1, hw, hwu, ?_⟩
    simp [Pi.single_apply]
  | zero =>
    refine ⟨Fin 0, inferInstance, inferInstance, 0, 0, 0, fun i => i.elim0, ?_, by simp⟩
    exact Unitary.mem_iff.2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | add c d _ _ hc hd =>
    obtain ⟨ι, _, _, w, x, y, hw, hwu, rfl⟩ := hc
    obtain ⟨κ, _, _, w', x', y', hw', hwu', rfl⟩ := hd
    refine ⟨ι ⊕ κ, inferInstance, inferInstance, Matrix.fromBlocks w 0 0 w', Sum.elim x x',
      Sum.elim y y', ?_, ?_, ?_⟩
    · rintro (i | i) (j | j) <;> simp [hw _ _, hw' _ _, tmul]
    · refine Unitary.mem_iff.2 ?_
      rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, ← Matrix.star_eq_conjTranspose,
        ← Matrix.star_eq_conjTranspose]
      simp [hwu.1, hwu.2, hwu'.1, hwu'.2]
    · simp
  | smul r c _ hc =>
    obtain ⟨ι, _, _, w, x, y, hw, hwu, rfl⟩ := hc
    refine ⟨ι, inferInstance, inferInstance, w, r • x, y, hw, hwu, ?_⟩
    simp [Finset.smul_sum, smul_smul, mul_assoc]

/-- The span of the entries of the irreducible unitary corepresentations is the set of the
coefficients, at all pairs of vectors, of all finite-dimensional unitary corepresentations. -/
theorem mem_matrixCoefficients_iff {c : A} :
    c ∈ matrixCoefficients Δ ↔
      ∃ (m : ℕ) (v : 𝓜(ℂ, compactTensor (EuclideanSpace ℂ (ULift.{u} (Fin m))) A))
        (ξ η : EuclideanSpace ℂ (ULift.{u} (Fin m))),
        IsUnitaryCorepresentation Δ v ∧ IsMatrixCoefficient v ξ η c := by
  constructor
  · intro hc
    rw [matrixCoefficients_eq_irredSpan] at hc
    obtain ⟨m, w, x, y, hw, rfl⟩ := exists_eq_sum_smul hc
    set b := (EuclideanSpace.basisFun (ULift.{u} (Fin m)) ℂ).reindex Equiv.ulift
    refine ⟨m, _, ∑ i, star (x i) • b i, ∑ j, y j • b j,
      isUnitaryCorepresentation_matrixElement b hw, ?_⟩
    rcases m.eq_zero_or_pos with rfl | hm
    · refine ⟨fun e => Subtype.ext ?_, fun _ => by simp⟩
      simp [Subsingleton.elim e 0, QuantumCorep.coe_rankOneTmul, tmul]
    have he : ‖b ⟨0, hm⟩‖ = 1 := b.norm_eq_one _
    convert QuantumCorep.isMatrixCoefficient_coeff he _ _
    simp only [map_sum, map_smulₛₗ, sum_apply, smul_apply, coeff_matrixElement b he]
    rw [Finset.sum_comm]
    simp [Finset.smul_sum, smul_smul, mul_comm]
  · rintro ⟨m, v, ξ, η, hv, hc⟩
    exact mem_of_isMatrixCoefficient hv hc

/-- The coefficients of the finite-dimensional unitary corepresentations of a compact matrix
quantum group form a dense unital `*`-subalgebra. -/
theorem exists_starSubalgebra [Nontrivial A] {n : ℕ} {w : Matrix (Fin n) (Fin n) A}
    (hw : IsCompactMatrixQuantumGroup Δ w) :
    ∃ S : StarSubalgebra ℂ A, Dense (S : Set A) ∧ ∀ c, c ∈ S ↔
      ∃ (m : ℕ) (v : 𝓜(ℂ, compactTensor (EuclideanSpace ℂ (ULift.{u} (Fin m))) A))
        (ξ η : EuclideanSpace ℂ (ULift.{u} (Fin m))),
        IsUnitaryCorepresentation Δ v ∧ IsMatrixCoefficient v ξ η c := by
  obtain ⟨S, hS, hd, -⟩ := exists_hopfStarSubalgebra_matrixCoefficients_proved hw
  refine ⟨S, hd, fun c => ?_⟩
  rw [← mem_matrixCoefficients_iff, ← SetLike.mem_coe, hS, SetLike.mem_coe]

end Checks.MatrixCoefficients

end
