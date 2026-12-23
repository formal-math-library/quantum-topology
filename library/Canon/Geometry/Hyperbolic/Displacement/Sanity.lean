import Canon.Geometry.Hyperbolic.Displacement
import Canon.Geometry.Manifold.Teichmuller.Basic

noncomputable section

open scoped MatrixGroups UpperHalfPlane
open Matrix.SpecialLinearGroup UpperHalfPlane

namespace HyperbolicDisplacement.Sanity

/-- The hyperbolic element `diag(2, 1/2)`, acting on `ℍ` by `z ↦ 4 z`. -/
def hypDiag : SL(2, ℝ) := ⟨!![2, 0; 0, 1 / 2], by norm_num [Matrix.det_fin_two_of]⟩

/-- The parabolic element `[[1, 1], [0, 1]]`, acting on `ℍ` by `z ↦ z + 1`. -/
def parabolic : SL(2, ℝ) := ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

theorem bddBelow_dist_smul (A : SL(2, ℝ)) : BddBelow (Set.range fun z : ℍ => dist z (A • z)) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact dist_nonneg⟩

theorem coe_hypDiag_smul (z : ℍ) : ((hypDiag • z : ℍ) : ℂ) = 4 * z := by
  rw [coe_specialLinearGroup_apply]
  simp [hypDiag]
  field_simp
  ring

theorem coe_parabolic_smul (z : ℍ) : ((parabolic • z : ℍ) : ℂ) = z + 1 := by
  rw [coe_specialLinearGroup_apply]
  simp [parabolic]

/-- `diag(2, 1/2)` (`z ↦ 4 z`) has displacement length `log 4 = 2 log 2`: every point moves
at least `log 4` (the imaginary part is multiplied by `4`), and `i` moves exactly that far along
the imaginary axis.
Catalogue: qt-def-displacement-translation-length. -/
theorem displacementLength_hypDiag : displacementLength hypDiag = Real.log 4 := by
  have hre : ∀ z : ℍ, (hypDiag • z).re = 4 * z.re := fun z => by
    rw [← coe_re, coe_hypDiag_smul]; simp
  have him : ∀ z : ℍ, (hypDiag • z).im = 4 * z.im := fun z => by
    rw [← coe_im, coe_hypDiag_smul]; simp
  have hlog : ∀ z : ℍ, Real.log (4 * z.im) = Real.log 4 + Real.log z.im := fun z =>
    Real.log_mul (by norm_num) z.im_pos.ne'
  refine le_antisymm ?_ ?_
  · refine (ciInf_le (bddBelow_dist_smul _) I).trans (le_of_eq ?_)
    rw [dist_of_re_eq (by rw [hre]; simp), him, hlog, Real.dist_eq]
    simp [abs_of_pos (Real.log_pos (by norm_num : (1:ℝ) < 4))]
  · refine le_ciInf fun z => le_trans (le_of_eq ?_) (dist_log_im_le z _)
    rw [him, hlog, Real.dist_eq]
    simp [abs_of_pos (Real.log_pos (by norm_num : (1:ℝ) < 4))]

/-- Degenerate: the parabolic `z ↦ z + 1` fixes no point of `ℍ`, yet its displacement length is
`0`. The infimum is approached as `Im z → ∞` and is not attained.
Catalogue: qt-def-displacement-translation-length. -/
theorem displacementLength_parabolic : displacementLength parabolic = 0 := by
  refine le_antisymm ?_ (le_ciInf fun _ => dist_nonneg)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let z : ℍ := ⟨(ε⁻¹ : ℝ) * Complex.I, by simp [hε]⟩
  have hz : z.im = ε⁻¹ := by simp [z, UpperHalfPlane.im]
  calc displacementLength parabolic ≤ dist z (parabolic • z) :=
        ciInf_le (bddBelow_dist_smul _) z
    _ ≤ dist (z : ℂ) ((parabolic • z : ℍ) : ℂ) / √(z.im * (parabolic • z).im) :=
        dist_le_dist_coe_div_sqrt _ _
    _ = ε := by
        have him : (parabolic • z).im = z.im := by
          rw [← coe_im, coe_parabolic_smul]; simp
        rw [him, coe_parabolic_smul, Real.sqrt_mul_self z.im_pos.le, hz, dist_eq_norm]
        simp
    _ = 0 + ε := (zero_add ε).symm

/-- Characterisation (conjugation invariance): `l(g A g⁻¹) = l(A)` for all `g, A ∈ SL(2, ℝ)`.
This is what makes `l` an invariant function on `G`.
Catalogue: qt-def-displacement-translation-length. -/
theorem displacementLength_conj (g A : SL(2, ℝ)) :
    displacementLength (g * A * g⁻¹) = displacementLength A := by
  unfold Matrix.SpecialLinearGroup.displacementLength
  have h : ∀ z : ℍ, dist z ((g * A * g⁻¹) • z) = dist (g⁻¹ • z) (A • g⁻¹ • z) := fun z => by
    rw [← dist_smul g (g⁻¹ • z), smul_inv_smul, mul_smul, mul_smul]
  simp_rw [h]
  exact Equiv.iInf_comp (g := fun w : ℍ => dist w (A • w)) (MulAction.toPerm g⁻¹)

/-- Agreement: on `diag(2, 1/2)` the displacement length in `H²` equals Thurston's translation
length `2 arcosh ((|tr - 2| + |tr + 2|) / 4)` of its image in `SL(2, ℂ)` acting on `H³`.
Catalogue: qt-def-displacement-translation-length. -/
theorem displacementLength_hypDiag_eq_translationLength :
    displacementLength hypDiag = translationLength (map Complex.ofRealHom hypDiag) := by
  have ht : ((map Complex.ofRealHom hypDiag : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace
      = ((5 / 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two]
    show Complex.ofRealHom 2 + Complex.ofRealHom (1 / 2) = ((5 / 2 : ℝ) : ℂ)
    simp only [Complex.ofRealHom_eq_coe]
    push_cast
    norm_num
  have h1 : ‖((5 / 2 : ℝ) : ℂ) - 2‖ = 1 / 2 := by
    rw [show ((5 / 2 : ℝ) : ℂ) - 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num
  have h2 : ‖((5 / 2 : ℝ) : ℂ) + 2‖ = 9 / 2 := by
    rw [show ((5 / 2 : ℝ) : ℂ) + 2 = ((9 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num
  have hc : (1 / 2 + 9 / 2 : ℝ) / 4 = Real.cosh (Real.log 2) := by
    rw [Real.cosh_log (by norm_num)]; norm_num
  rw [displacementLength_hypDiag, translationLength, ht, h1, h2, hc,
    Real.arcosh_cosh (Real.log_nonneg (by norm_num)), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.log_pow]
  norm_num

/-- Agreement: the displacement length of `A ∈ SL(2, ℝ)` is the library's existing
`UpperHalfPlane.displacementLength` (`inf_z d(g z, z)` for `g ∈ PGL(2, ℝ)`,
`Canon.Geometry.Manifold.Teichmuller.Basic`) of its image
in `PGL(2, ℝ)`: the two declarations are the same infimum.
Catalogue: qt-def-displacement-translation-length. -/
theorem displacementLength_eq_upperHalfPlane_displacementLength (A : SL(2, ℝ)) :
    Matrix.SpecialLinearGroup.displacementLength A =
      UpperHalfPlane.displacementLength (Matrix.SpecialLinearGroup.toPGL A) := by
  unfold Matrix.SpecialLinearGroup.displacementLength UpperHalfPlane.displacementLength
  congr 1; funext z; rw [dist_comm]; congr 1

/-- The hyperbolic element `diag(2, 1/2)` lies in the hyperbolic locus.
Catalogue: qt-def-displacement-translation-length. -/
theorem hypDiag_mem_hyperbolicLocus : hypDiag ∈ hyperbolicLocus := by
  rw [mem_hyperbolicLocus, displacementLength_hypDiag]
  exact Real.log_pos (by norm_num)

/-- Non-instance: the parabolic `z ↦ z + 1` moves every point but is not in the hyperbolic
locus: its displacement length is `0`, and the locus is cut out by strict positivity.
Catalogue: qt-def-displacement-translation-length. -/
theorem parabolic_not_mem_hyperbolicLocus : parabolic ∉ hyperbolicLocus := by
  show ¬ 0 < displacementLength parabolic
  rw [displacementLength_parabolic]
  exact lt_irrefl 0

end HyperbolicDisplacement.Sanity
