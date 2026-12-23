import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# States that attain the norm of a positive element

In a nonzero unital C*-algebra every positive element `s` has a state `f` with `f s = ‖s‖`
(Hahn–Banach applied to `1 + s`).  The GNS representation of such a state gives, for every
element, a representation and a unit vector on which the norm of the element is attained.

## Main statements

* `CStarAlgebra.exists_state_apply_eq_norm`
* `CStarAlgebra.exists_unit_vector_norm_apply`
-/

open scoped ComplexOrder InnerProductSpace

namespace CStarAlgebra

universe u

variable {A : Type u} [CStarAlgebra A]

/-- A functional of norm one that takes the value one at the unit is real on self-adjoint
elements. -/
theorem im_apply_eq_zero_of_norm_le_one {g : StrongDual ℂ A} (hg : ‖g‖ ≤ 1) (h1 : g 1 = 1)
    {a : A} (ha : IsSelfAdjoint a) : (g a).im = 0 := by
  have : Nontrivial A := nontrivial_of_ne 1 0 fun h ↦ by simp [h] at h1
  have key : ∀ r : ℝ, 2 * r * (g a).im + r ^ 2 ≤ ‖a‖ ^ 2 + r ^ 2 := by
    intro r
    set z := a + ((r : ℂ) * Complex.I) • (1 : A)
    have hz : ‖z‖ ^ 2 ≤ ‖a‖ ^ 2 + r ^ 2 := by
      have h2 : star z * z = a * a + ((r : ℂ) ^ 2) • (1 : A) := by
        simp only [z, star_add, star_smul, star_one, ha.star_eq, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one, star_mul', Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I]
        match_scalars <;> ring_nf
        simp [Complex.I_sq]
      calc ‖z‖ ^ 2 = ‖star z * z‖ := by rw [CStarRing.norm_star_mul_self, sq]
        _ ≤ ‖a * a‖ + ‖((r : ℂ) ^ 2) • (1 : A)‖ := h2 ▸ norm_add_le _ _
        _ ≤ ‖a‖ ^ 2 + r ^ 2 := by
          rw [norm_smul, norm_one, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          gcongr
          rw [sq]
          exact norm_mul_le a a
    have hgz : g z = g a + (r : ℂ) * Complex.I := by
      simp [z, h1]
    have h := (g.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hg)
    have h' : ‖g z‖ ^ 2 ≤ ‖a‖ ^ 2 + r ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hz
    rw [hgz, Complex.sq_norm, Complex.normSq_apply] at h'
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at h'
    nlinarith [mul_self_nonneg (g a).re, mul_self_nonneg (g a).im]
  by_contra hne
  have := key ((‖a‖ ^ 2 + 1) / (2 * (g a).im))
  have h' : 2 * ((‖a‖ ^ 2 + 1) / (2 * (g a).im)) * (g a).im = ‖a‖ ^ 2 + 1 := by field_simp
  linarith

variable [PartialOrder A] [StarOrderedRing A]

/-- A functional of norm one that takes the value one at the unit is positive. -/
theorem apply_nonneg_of_norm_le_one {g : StrongDual ℂ A} (hg : ‖g‖ ≤ 1) (h1 : g 1 = 1) {a : A}
    (ha : 0 ≤ a) : 0 ≤ g a := by
  refine Complex.nonneg_iff.mpr ⟨?_, (im_apply_eq_zero_of_norm_le_one hg h1
    (IsSelfAdjoint.of_nonneg ha)).symm⟩
  set t := algebraMap ℝ A ‖a‖
  have ht : 0 ≤ t - a := sub_nonneg.mpr (IsSelfAdjoint.le_algebraMap_norm_self
    (IsSelfAdjoint.of_nonneg ha))
  have hb : ‖t - a‖ ≤ ‖a‖ :=
    (norm_le_iff_le_algebraMap _ (norm_nonneg a) ht).mpr (sub_le_self _ ha)
  have h := ((g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg)).trans hb
  have hgt : g t = (‖a‖ : ℂ) := by
    rw [show t = ((‖a‖ : ℝ) : ℂ) • (1 : A) by
      rw [Complex.coe_smul]; exact Algebra.algebraMap_eq_smul_one ‖a‖, map_smul, h1, smul_eq_mul,
      mul_one]
  rw [map_sub, hgt] at h
  have := (Complex.re_le_norm _).trans h
  simp only [Complex.sub_re, Complex.ofReal_re] at this
  linarith

/-- Every positive element has a state that takes its norm as a value. -/
theorem exists_state_apply_eq_norm [Nontrivial A] {s : A} (hs : 0 ≤ s) :
    ∃ f : A →ₚ[ℂ] ℂ, f 1 = 1 ∧ f s = ‖s‖ := by
  have hlow : 1 + ‖s‖ ≤ ‖(1 : A) + s‖ := by
    have hmem := spectrum.add_mem_add_iff (R := ℝ) (a := s) (r := ‖s‖) (s := 1) |>.mpr
      (norm_mem_spectrum_of_nonneg hs)
    rw [map_one] at hmem
    have := spectrum.norm_le_norm_of_mem hmem
    rwa [Real.norm_eq_abs, add_comm, abs_of_nonneg (by positivity)] at this
  have hz : ‖(1 : A) + s‖ = 1 + ‖s‖ := le_antisymm ((norm_add_le _ _).trans_eq (by rw [norm_one]))
    hlow
  obtain ⟨g, hg, hgz⟩ := exists_dual_vector ℂ ((1 : A) + s) (by rw [hz]; positivity)
  have hb1 : ‖g 1‖ ≤ 1 := by simpa [hg] using g.le_opNorm 1
  have hbs : ‖g s‖ ≤ ‖s‖ := by simpa [hg] using g.le_opNorm s
  rw [map_add, hz] at hgz
  have hre : (g 1).re + (g s).re = 1 + ‖s‖ := by simpa using congrArg Complex.re hgz
  have h1re : (g 1).re = 1 := by linarith [(g 1).re_le_norm, (g s).re_le_norm]
  have hg1 : g 1 = 1 := by
    refine Complex.ext (by simpa using h1re) ?_
    have := pow_le_pow_left₀ (norm_nonneg (g 1)) hb1 2
    rw [Complex.sq_norm, Complex.normSq_apply, h1re] at this
    have h0 : (g 1).im * (g 1).im = 0 :=
      le_antisymm (by linarith) (mul_self_nonneg _)
    simpa using h0
  refine ⟨.mk₀ g.toLinearMap fun a ha ↦ apply_nonneg_of_norm_le_one hg.le hg1 ha, hg1, ?_⟩
  have := eq_sub_of_add_eq' hgz
  rw [hg1] at this
  change g s = _
  simpa using this

/-- Every element attains its norm on a unit vector in some representation. -/
theorem exists_unit_vector_norm_apply [Nontrivial A] (b : A) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ : K), ‖ξ‖ ≤ 1 ∧ ‖ρ b ξ‖ = ‖b‖ := by
  obtain ⟨f, hf1, hfs⟩ := exists_state_apply_eq_norm (star_mul_self_nonneg b)
  refine ⟨f.GNS, inferInstance, inferInstance, inferInstance, f.gnsStarAlgHom,
    ((f.toPreGNS 1 : f.PreGNS) : f.GNS), ?_, ?_⟩
  · rw [UniformSpace.Completion.norm_coe, PositiveLinearMap.preGNS_norm_def]
    simp [hf1]
  · change ‖f.gnsNonUnitalStarAlgHom b ((f.toPreGNS 1 : f.PreGNS) : f.GNS)‖ = ‖b‖
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
      UniformSpace.Completion.norm_coe, PositiveLinearMap.preGNS_norm_def]
    simp [PositiveLinearMap.leftMulMapPreGNS, hfs, CStarRing.norm_star_mul_self,
      Real.sqrt_mul_self]

end CStarAlgebra
