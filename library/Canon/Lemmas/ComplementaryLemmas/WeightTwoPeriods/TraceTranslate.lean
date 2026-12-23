import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.EichlerIntegral
import Canon.NumberTheory.ModularForms.HeckeAlgebra.WeightTwo

/-!
# Pull-back of cusp forms of weight two along a matrix

If `g Γ₀(M) g⁻¹ ⊆ Γ₀(N)`, then `CuspForm.traceTranslate N M g` is `f ↦ f ∣[2] g`. This holds for the
matrix `w_N` and for the matrices `(t 0; 0 1)` of the degeneracy maps.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.coe_traceTranslate`
* `ComplementaryLemmas.WeightTwoPeriods.slash_eq_of_smul`
-/

noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Pointwise

namespace ComplementaryLemmas.WeightTwoPeriods

variable {N M : ℕ} [NeZero N] [NeZero M] {g : GL (Fin 2) ℚ}

/-- If `g Γ₀(M) g⁻¹ ⊆ Γ₀(N)`, the trace in `CuspForm.traceTranslate` has a single term. -/
theorem coe_traceTranslate (hg : 0 < (g.map (Rat.castHom ℝ)).det.val)
    (hΓ : ∀ γ : Gamma0 M, ∃ δ : Gamma0 N, g.map (Rat.castHom ℝ) * mapGL ℝ (γ : SL(2, ℤ)) =
      mapGL ℝ (δ : SL(2, ℤ)) * g.map (Rat.castHom ℝ)) (f : CuspForm (Gamma0 N) 2) :
    ⇑(CuspForm.traceTranslate N M g hg f) = ⇑f ∣[(2 : ℤ)] g.map (Rat.castHom ℝ) := by
  set α := g.map (Rat.castHom ℝ)
  set Γ : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct α⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
  have hle : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ≤ Γ := by
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨δ, hδ⟩ := hΓ ⟨γ, hγ⟩
    refine Subgroup.mem_pointwise_smul_iff_inv_smul_mem.2 ⟨δ, δ.2, ?_⟩
    rw [← ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul, eq_mul_inv_iff_mul_eq]
    exact hδ.symm
  have hone (q : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ⧸
      Γ.subgroupOf (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) : q = QuotientGroup.mk 1 := by
    refine QuotientGroup.induction_on q fun x => ?_
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (hle (x⁻¹ * 1).2))
  have key {_ : Fintype ((Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ⧸
      Γ.subgroupOf (Gamma0 M : Subgroup (GL (Fin 2) ℝ)))} :
      ∑ q : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ⧸
          Γ.subgroupOf (Gamma0 M : Subgroup (GL (Fin 2) ℝ)),
        SlashInvariantForm.quotientFunc (CuspForm.translate f α) q = ⇑f ∣[(2 : ℤ)] α := by
    refine (Fintype.sum_eq_single _ fun q hq => absurd (hone q) hq).trans ?_
    change (⇑f ∣[(2 : ℤ)] α) ∣[(2 : ℤ)] (1 : GL (Fin 2) ℝ)⁻¹ = _
    rw [inv_one, SlashAction.slash_one]
  exact key

/-- In weight two, proportional matrices of positive determinant act alike. -/
theorem slash_eq_of_smul {A B : GL (Fin 2) ℝ} {c : ℝ} (h : A.val = c • B.val)
    (f : UpperHalfPlane → ℂ) : f ∣[(2 : ℤ)] A = f ∣[(2 : ℤ)] B := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact A.ne_zero (h.trans (zero_smul _ _))
  have hAB : A = .scalar (Fin 2) (Units.mk0 c hc) * B := Matrix.GeneralLinearGroup.ext fun i j => by
    rw [h]
    simp
  have hone : f ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c hc) = f := by
    ext τ
    have hdet : (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c hc)).det.val = c ^ 2 := by
      simp [sq]
    rw [ModularForm.slash_apply, UpperHalfPlane.denom_scalar, UpperHalfPlane.glScalar_smul, hdet,
      UpperHalfPlane.σ, if_pos (by rw [hdet]; positivity), abs_of_pos (by positivity)]
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
    simp
    field_simp
  rw [hAB, SlashAction.slash_mul, hone]

/-- The matrix `w_N` over the real numbers. -/
theorem map_atkinLehnerMatrix (N : ℕ+) :
    ((ModularForm.atkinLehnerMatrix N).map (Rat.castHom ℝ)).val = !![0, -1; ((N : ℕ) : ℝ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularForm.atkinLehnerMatrix, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]

/-- The matrix `(t 0; 0 1)` over the real numbers. -/
theorem map_degeneracyMatrix (t : ℕ+) :
    ((ModularForm.degeneracyMatrix t).map (Rat.castHom ℝ)).val = !![((t : ℕ) : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularForm.degeneracyMatrix, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]

/-- The matrix `w_N` has positive determinant. -/
theorem det_atkinLehnerMatrix_pos (N : ℕ+) :
    0 < ((ModularForm.atkinLehnerMatrix N).map (Rat.castHom ℝ)).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, map_atkinLehnerMatrix, Matrix.det_fin_two_of]
  simp

/-- The matrix `(t 0; 0 1)` has positive determinant. -/
theorem det_degeneracyMatrix_pos (t : ℕ+) :
    0 < ((ModularForm.degeneracyMatrix t).map (Rat.castHom ℝ)).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, map_degeneracyMatrix, Matrix.det_fin_two_of]
  simp

/-- The matrix `w_N` normalises `Γ₀(N)`. -/
theorem exists_atkinLehnerMatrix_mul (γ : Gamma0 N) : ∃ δ : Gamma0 N,
    (ModularForm.atkinLehnerMatrix ⟨N, NeZero.pos N⟩).map (Rat.castHom ℝ) *
      mapGL ℝ (γ : SL(2, ℤ)) = mapGL ℝ (δ : SL(2, ℤ)) *
        (ModularForm.atkinLehnerMatrix ⟨N, NeZero.pos N⟩).map (Rat.castHom ℝ) :=
  exists_fricke_mul_eq (map_atkinLehnerMatrix ⟨N, NeZero.pos N⟩) γ

omit [NeZero N] [NeZero M] in
/-- Conjugation by `(t 0; 0 1)` maps `Γ₀(M)` into `Γ₀(N)`, if `N t` divides `M`. -/
theorem exists_degeneracyMatrix_mul {t : ℕ+} (h : N * t ∣ M) (γ : Gamma0 M) : ∃ δ : Gamma0 N,
    (ModularForm.degeneracyMatrix t).map (Rat.castHom ℝ) * mapGL ℝ (γ : SL(2, ℤ)) =
      mapGL ℝ (δ : SL(2, ℤ)) * (ModularForm.degeneracyMatrix t).map (Rat.castHom ℝ) :=
  exists_diagonal_mul_eq h (map_degeneracyMatrix t) γ

end ComplementaryLemmas.WeightTwoPeriods
