/-
The Chern–Simons functional of a compact group of matrices is real.
-/
import Canon.Gauge.ChernSimonsValues.Witnesses.AlgHom
import Canon.Gauge.ChernSimonsValues.Witnesses.InvariantForm
import Canon.Gauge.ChernSimons.Witnesses.Unitary

/-!
# The Chern–Simons functional of a compact group of matrices is real

A compact group `G` of invertible complex matrices preserves a positive definite Hermitian form
(`Gauge.exists_forall_conjTranspose_mul_mul_eq`).  Writing the form as `Sᴴ S`, the matrices
`S exp (t X) S⁻¹` are unitary for `X` in the Lie algebra of `G`
(`Gauge.exists_conj_exp_mem_unitaryGroup`, Weyl's unitarian trick).  A connection of `G` is
therefore conjugate to a connection of the unitary group, with the same Chern–Simons
functional, which is a real number (`Gauge.chernSimons_mem_range_ofReal_of_isCompact`).
-/

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Manifold ContDiff

noncomputable section

namespace Gauge

variable {n : ℕ}

/-- **Weyl's unitarian trick.**  For a compact group `G` of matrices there is an invertible
matrix `S`, with inverse `T`, such that the matrix `S exp (t X) T` is unitary for every `X` in
the Lie algebra of `G` and every real number `t`. -/
theorem exists_conj_exp_mem_unitaryGroup (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
    (hG : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) :
    ∃ S T : Matrix (Fin n) (Fin n) ℂ, S * T = 1 ∧ T * S = 1 ∧
      ∀ X ∈ lieAlgebra G, ∀ t : ℝ,
        S * NormedSpace.exp (t • X) * T ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  obtain ⟨P, hP, hinv⟩ := exists_forall_conjTranspose_mul_mul_eq G hG
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.posSemidef.nonneg
  have hdet : IsUnit S.det := by
    have h1 : IsUnit (star S * S).det := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
    rw [Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  have hST : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hTS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  refine ⟨S, S⁻¹, hST, hTS, fun X hX t => ?_⟩
  have hcomm : Commute (t • X) ((-t) • X) := ((Commute.refl X).smul_left t).smul_right (-t)
  have e1 : NormedSpace.exp (t • X) * NormedSpace.exp ((-t) • X) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_smul, add_neg_cancel, NormedSpace.exp_zero]
  have e2 : NormedSpace.exp ((-t) • X) * NormedSpace.exp (t • X) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm.symm, neg_smul, neg_add_cancel,
      NormedSpace.exp_zero]
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨NormedSpace.exp (t • X), NormedSpace.exp ((-t) • X), e1, e2⟩
  have hu : u ∈ G.units := ⟨hX t, hX (-t)⟩
  have h1 : (NormedSpace.exp (t • X)).conjTranspose * (star S * S) * NormedSpace.exp (t • X) =
      star S * S := hinv u hu
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul]
  calc (S⁻¹).conjTranspose * ((NormedSpace.exp (t • X)).conjTranspose * S.conjTranspose) *
        (S * NormedSpace.exp (t • X) * S⁻¹)
      = (S⁻¹).conjTranspose * ((NormedSpace.exp (t • X)).conjTranspose * (star S * S) *
          NormedSpace.exp (t • X)) * S⁻¹ := by
        rw [Matrix.star_eq_conjTranspose]
        simp only [mul_assoc]
    _ = (S * S⁻¹).conjTranspose * (S * S⁻¹) := by
        rw [h1, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
        simp only [mul_assoc]
    _ = 1 := by rw [hST, Matrix.conjTranspose_one, one_mul]

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- **The functional of a compact group is real.**  The Chern–Simons functional of a connection
of a compact group of matrices is a real number: the group is conjugate to a group whose Lie
algebra consists of skew-Hermitian matrices, and conjugation does not change the functional. -/
theorem chernSimons_mem_range_ofReal_of_isCompact
    (hG : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (o : Manifold.Orientation I M)
    (A : Connection I M G) : ∃ r : ℝ, chernSimons o A = r := by
  obtain ⟨S, T, hST, hTS, hU⟩ := exists_conj_exp_mem_unitaryGroup G hG
  have hD := conjAlgHom_injective hST hTS
  have hmem : ∀ (x : M) (v : Fin 1 → TangentSpace I x),
      (A.mapAlgHom hD).toFun x v ∈ lieAlgebra (Matrix.unitaryGroup (Fin n) ℂ) := by
    intro x v t
    show NormedSpace.exp (t • conjAlgHom hST hTS (A.toFun x v)) ∈ _
    rw [exp_smul_algHom]
    exact hU _ (A.mem_lieAlgebra' x v) t
  let C : Connection I M (Matrix.unitaryGroup (Fin n) ℂ) :=
    ⟨(A.mapAlgHom hD).toFun, (A.mapAlgHom hD).smooth', hmem⟩
  have h1 : chernSimons o C = chernSimons o A := by
    have h2 := chernSimons_mapAlgHom hD (trace_conjAlgHom hST hTS) o A
    rw [Complex.ofReal_one, one_mul] at h2
    exact h2
  exact ⟨_, h1.symm.trans (chernSimons_eq_ofReal_of_le_unitaryGroup le_rfl o C)⟩

end Connection

end Gauge

end
