import Canon.Geometry.Manifold.ChernSimons.PhaseSpace

open scoped Matrix MatrixGroups

noncomputable section

namespace ChernSimonsWidening.NoncommutingEigenvalues

open ChernSimons

/-- The element `(2, 1; 0, 1/2)` of `SL(2, ℂ)`, an upper triangular matrix that is not diagonal.
See more: gukov-a-polynomial, §2.2, eq. (2.10).
Catalogue: qt-def-eigenvalue-coordinates-on-the-character-variety-of-the-perip. -/
def upperTwo : SL(2, ℂ) :=
  ⟨!![2, 1; 0, 2⁻¹], by norm_num [Matrix.det_fin_two_of]⟩

/-- The diagonal element `(3, 0; 0, 1/3)` of `SL(2, ℂ)`.
See more: gukov-a-polynomial, §2.2, eq. (2.10).
Catalogue: qt-def-eigenvalue-coordinates-on-the-character-variety-of-the-perip. -/
def diagThree : SL(2, ℂ) :=
  ⟨!![3, 0; 0, 3⁻¹], by norm_num [Matrix.det_fin_two_of]⟩

/-- The widened instance: with `Γ = SL(2, ℂ)`, `ρ = id`, `γ_l = (2, 1; 0, 1/2)` and
`γ_m = (3, 0; 0, 1/3)`, the pair `(2, 3)` is a peripheral eigenvalue pair (common eigenvector
`e₀ = (1, 0)`).
See more: gukov-a-polynomial, §2.2, eq. (2.10).
Catalogue: qt-def-eigenvalue-coordinates-on-the-character-variety-of-the-perip. -/
theorem two_three_mem :
    (Units.mk0 (2 : ℂ) two_ne_zero, Units.mk0 (3 : ℂ) three_ne_zero) ∈
      peripheralEigenvalues upperTwo diagThree (MonoidHom.id SL(2, ℂ)) := by
  refine ⟨![1, 0], fun h ↦ by simpa using congr_fun h 0, ?_, ?_⟩
  · have e : upperTwo • ![(1 : ℂ), 0] = (upperTwo : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] :=
      rfl
    rw [MonoidHom.id_apply, e]
    ext i
    fin_cases i <;> simp [upperTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have e : diagThree • ![(1 : ℂ), 0] = (diagThree : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] :=
      rfl
    rw [MonoidHom.id_apply, e]
    ext i
    fin_cases i <;> simp [diagThree, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The source's assumption fails at this instance: in `π₁(T²) = ℤ × ℤ` the longitude and the
meridian commute, while `γ_l = (2, 1; 0, 1/2)` and `γ_m = (3, 0; 0, 1/3)` do not
(the `(0, 1)` entries of the two products are `1/3` and `3`).
See more: gukov-a-polynomial, §2.2, eq. (2.10).
Catalogue: qt-def-eigenvalue-coordinates-on-the-character-variety-of-the-perip. -/
theorem upperTwo_mul_diagThree_ne : upperTwo * diagThree ≠ diagThree * upperTwo := by
  intro h
  have h01 := congrArg (fun g : SL(2, ℂ) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  simp only [Matrix.SpecialLinearGroup.coe_mul] at h01
  simp [upperTwo, diagThree, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end ChernSimonsWidening.NoncommutingEigenvalues
