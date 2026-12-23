/-
Faithful orthogonal representations of compact linear groups.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.Gauge.ChernSimonsValues.Witnesses.InvariantForm

/-!
# Compact linear groups are orthogonal

A compact group with a faithful continuous representation on `ℂ^N` preserves a positive definite
Hermitian form (`Gauge.exists_forall_conjTranspose_mul_mul_eq`), so it has a faithful continuous
unitary representation on `ℂ^N`, and, forgetting the complex structure, a faithful continuous
orthogonal representation on `ℝ^{2N}`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace MonoidHom

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {N : ℕ}

/-- A compact group with a faithful continuous representation in `GL(N, ℂ)` has one in the
unitary group `U(N)`, conjugate to it. -/
theorem exists_faithful_unitaryGroup (f : G →* GL (Fin N) ℂ) (hf : Continuous f)
    (hinj : Function.Injective f) :
    ∃ u : G →* unitaryGroup (Fin N) ℂ, Continuous u ∧ Function.Injective u := by
  have hfc : Continuous fun g => (f g : Matrix (Fin N) (Fin N) ℂ) :=
    Units.continuous_val.comp hf
  have hG : IsCompact (MonoidHom.mrange ((Units.coeHom _).comp f) :
      Set (Matrix (Fin N) (Fin N) ℂ)) := by
    rw [MonoidHom.coe_mrange]
    exact isCompact_range hfc
  obtain ⟨P, hP, hinv⟩ := Gauge.exists_forall_conjTranspose_mul_mul_eq _ hG
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.posSemidef.nonneg
  have hdet : IsUnit S.det := by
    have h1 : IsUnit (star S * S).det := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
    rw [Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  have hST : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hTS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hform : ∀ g, (f g : Matrix (Fin N) (Fin N) ℂ)ᴴ * (star S * S) * (f g) = star S * S :=
    fun g => hinv (f g) ⟨⟨g, rfl⟩, ⟨g⁻¹, by simp⟩⟩
  have hmem : ∀ g, S * (f g : Matrix (Fin N) (Fin N) ℂ) * S⁻¹ ∈ unitaryGroup (Fin N) ℂ :=
    fun g => by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_mul,
        conjTranspose_mul]
      calc (S⁻¹)ᴴ * ((f g : Matrix (Fin N) (Fin N) ℂ)ᴴ * Sᴴ) * (S * (f g) * S⁻¹)
          = (S⁻¹)ᴴ * ((f g : Matrix (Fin N) (Fin N) ℂ)ᴴ * (star S * S) * (f g)) * S⁻¹ := by
            rw [Matrix.star_eq_conjTranspose]
            simp only [mul_assoc]
        _ = (S * S⁻¹)ᴴ * (S * S⁻¹) := by
            rw [hform, Matrix.star_eq_conjTranspose, conjTranspose_mul]
            simp only [mul_assoc]
        _ = 1 := by rw [hST, conjTranspose_one, one_mul]
  refine ⟨{ toFun := fun g => ⟨S * (f g : Matrix (Fin N) (Fin N) ℂ) * S⁻¹, hmem g⟩
            map_one' := Subtype.ext (by simp [hST])
            map_mul' := fun g h => Subtype.ext ?_ }, ?_, fun g h e => hinj (Units.ext ?_)⟩
  · change S * (f (g * h) : Matrix (Fin N) (Fin N) ℂ) * S⁻¹ =
      S * (f g : Matrix (Fin N) (Fin N) ℂ) * S⁻¹ * (S * (f h) * S⁻¹)
    rw [map_mul, Units.val_mul]
    simp only [mul_assoc]
    rw [← mul_assoc S⁻¹ S, hTS, one_mul]
  · exact Continuous.subtype_mk ((continuous_const.mul hfc).mul continuous_const) _
  · have e' : S * (f g : Matrix (Fin N) (Fin N) ℂ) * S⁻¹ = S * (f h) * S⁻¹ := congrArg Subtype.val e
    calc (f g : Matrix (Fin N) (Fin N) ℂ) = S⁻¹ * (S * (f g) * S⁻¹) * S := by
          simp only [mul_assoc, hTS, mul_one]
          rw [← mul_assoc, hTS, one_mul]
      _ = S⁻¹ * (S * (f h) * S⁻¹) * S := by rw [e']
      _ = f h := by
          simp only [mul_assoc, hTS, mul_one]
          rw [← mul_assoc, hTS, one_mul]

/-- A compact group with a faithful continuous representation in `GL(N, ℂ)` has one in an
orthogonal group. -/
theorem exists_faithful_orthogonalGroup (f : G →* GL (Fin N) ℂ) (hf : Continuous f)
    (hinj : Function.Injective f) :
    ∃ (M : ℕ) (φ : G →* orthogonalGroup (Fin M) ℝ), Continuous φ ∧ Function.Injective φ := by
  obtain ⟨u, hu, hui⟩ := exists_faithful_unitaryGroup f hf hinj
  refine ⟨N * 2, (OrthogonalSpectrum.realifyHom N).comp u, ?_, ?_⟩
  · exact Continuous.subtype_mk
      ((OrthogonalSpectrum.realifyMatrix N).toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp hu)) _
  · intro g h e
    refine hui (Subtype.ext ?_)
    exact (Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv).injective.comp
      ((Matrix.compAlgEquiv (Fin N) (Fin 2) ℝ ℝ).injective.comp
        (Matrix.map_injective (Algebra.leftMulMatrix_injective Complex.basisOneI)))
      (congrArg Subtype.val e)

end MonoidHom
