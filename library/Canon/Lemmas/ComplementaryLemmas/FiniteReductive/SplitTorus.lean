import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoCocharacter

/-!
# The diagonal torus of `GL₂` as a torus stable under Frobenius

The cocharacter `t ↦ diag(t, 1)` of `GL₂` over an algebraically closed field of characteristic `p`
gives the diagonal torus, which is stable under every Frobenius endomorphism.
-/

noncomputable section

open scoped LaurentPolynomial
open HopfAlgebra HopfPoint Matrix

namespace ComplementaryLemmas.GLTwoFrobenius

variable (k : Type) [Field k]

/-- The cocharacter `t ↦ diag(t, 1)`. -/
def diagonalCocharacter : GLTwo k →ₐc[k] k[T;T⁻¹] :=
  BialgHom.ofAlgHom (pointsEquiv k k[T;T⁻¹] (monomialDiag k ![1, 0])).val.ofConv
    (GLTwo.algHom_ext fun i j ↦ by
      rw [AlgHom.comp_apply, pointsEquiv_x, Bialgebra.counitAlgHom_apply,
        Bialgebra.counitAlgHom_apply, GLTwo.counit_x]
      fin_cases i <;> fin_cases j <;> simp [monomialDiag])
    (GLTwo.algHom_ext fun i j ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, pointsEquiv_x, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply, GLTwo.comul_x]
      simp only [Fin.sum_univ_two, map_add, Algebra.TensorProduct.map_tmul, pointsEquiv_x]
      fin_cases i <;> fin_cases j <;> simp [monomialDiag, Algebra.TensorProduct.one_def])

/-- The centraliser of the cocharacter is the diagonal torus. -/
theorem dynamicLevi_diagonalCocharacter : dynamicLevi (diagonalCocharacter k) k =
    (diagonalTorus k).map (pointsEquiv k k).toMonoidHom := by
  have hl : Points.ofAlgHom k (GLTwo k) (diagonalCocharacter k : GLTwo k →ₐ[k] k[T;T⁻¹]) =
      pointsEquiv k k[T;T⁻¹] (GeneralLinearGroup.map LaurentPolynomial.C 1 *
        monomialDiag k ![1, 0] * (GeneralLinearGroup.map LaurentPolynomial.C 1)⁻¹) := by
    rw [map_one, one_mul, inv_one, mul_one]
    exact Units.ext rfl
  ext g
  obtain ⟨g, rfl⟩ := (pointsEquiv k k).surjective g
  have h := mem_dynamicLevi_iff hl g
  rw [one_mul, inv_one, mul_one] at h
  rw [h, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, mem_diagonalTorus]
  refine ⟨fun h ↦ ⟨h 0 1 one_ne_zero, h 1 0 zero_ne_one⟩, fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h.1
  · exact h.2
  · exact (hij rfl).elim

/-- The diagonal torus, with a Borel subgroup of triangular matrices. -/
def splitTorus [IsAlgClosed k] (p f : ℕ) [Fact p.Prime] [CharP k p] :
    FrobeniusTorus (frobenius k p f) where
  cocharacter := diagonalCocharacter k
  comm := by
    rw [dynamicLevi_diagonalCocharacter]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ _ ⟨_, ⟨b, rfl⟩, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm a b, map_mul, map_mul]
  map_torus := by
    have hF : (pointsEnd (frobenius k p f) k).comp (pointsEquiv k k).toMonoidHom =
        (pointsEquiv k k).toMonoidHom.comp (GeneralLinearGroup.map (iterateFrobenius k p f)) :=
      MonoidHom.ext (pointsEnd_pointsEquiv p f)
    let e := RingEquiv.ofBijective _ (bijective_iterateFrobenius k p f)
    rw [dynamicLevi_diagonalCocharacter, Subgroup.map_map, hF, ← Subgroup.map_map]
    congr 1
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h01, h10⟩ := mem_diagonalTorus.1 hx
      exact mem_diagonalTorus.2 ⟨(congrArg e h01).trans (map_zero e),
        (congrArg e h10).trans (map_zero e)⟩
    · intro hg
      obtain ⟨h01, h10⟩ := mem_diagonalTorus.1 hg
      exact ⟨GeneralLinearGroup.map (e.symm : k →+* k) g,
        mem_diagonalTorus.2 ⟨(congrArg e.symm h01).trans (map_zero e.symm),
          (congrArg e.symm h10).trans (map_zero e.symm)⟩,
        Units.ext (Matrix.ext fun i j ↦ e.apply_symm_apply (g i j))⟩

end ComplementaryLemmas.GLTwoFrobenius
