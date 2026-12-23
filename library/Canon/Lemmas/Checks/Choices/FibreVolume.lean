/-
The gradings of Lagrangian submanifolds do not depend on the basis behind the volume forms.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.SymplecticKhovanov.Slice

/-!
# The volume forms of the fibres up to a constant

The volume forms of the fibres of the slice are determinants in one basis of it.  Any other basis
multiplies all of them by one constant.  A constant factor moves all gradings of all Lagrangian
submanifolds by one real number, and leaves the degrees as they are.
-/

open SymplecticKhovanov EmbeddedKahler

namespace Checks

/-- Another basis of the slice multiplies the volume forms of all fibres by one constant. -/
theorem exists_fixLast_det_eq_smul_fibreVolume {n : ℕ}
    (b : Module.Basis (Fin (2 * n + (2 * n - 1))) ℂ (Slice n)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (y : Slice n) (h : Function.Surjective (fderiv ℂ (adjointQuotient n) y)),
      fixLast b.det (fun k => (h (Pi.single k 1)).choose) = c • fibreVolume n y := by
  set e := Module.finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)
  refine ⟨b.det e, (b.isUnit_det e).ne_zero, fun y h => ?_⟩
  ext v
  rw [fibreVolume, dif_pos h]
  exact DFunLike.congr_fun (b.det.eq_smul_basis_det e) _

/-- A constant factor of the volume forms moves all gradings by one real number, and a common
shift of the gradings changes no degree. -/
theorem exists_isGrading_smul_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} {c : ℂ} (hc : c ≠ 0) :
    ∃ s : ℝ, (∀ (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (L : Set E) (θ : E → ℝ),
      IsGrading (fun y => c • η y) L (fun y => θ y + s) ↔ IsGrading η L θ) ∧
        ∀ (Y : Set E) (y : E) (Λ₀ Λ₁ : Submodule ℝ E) (a₀ a₁ : ℝ) (k : ℤ),
          HasMaslovDegree Y y Λ₀ (a₀ + s) Λ₁ (a₁ + s) k ↔ HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k := by
  have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc
  have hs : (Circle.exp (2 * Real.pi * (c.arg / Real.pi)) : ℂ) = c ^ 2 / (‖c‖ : ℂ) ^ 2 := by
    rw [Circle.coe_exp, show 2 * Real.pi * (c.arg / Real.pi) = 2 * c.arg by
      field_simp, eq_div_iff (pow_ne_zero 2 hn)]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
    rw [mul_pow, ← Complex.exp_nat_mul, mul_comm]
    push_cast
    ring_nf
  refine ⟨c.arg / Real.pi, fun η L θ => and_congr ?_ (forall₂_congr fun y _ =>
    exists_congr fun b => ?_), fun Y y Λ₀ Λ₁ a₀ a₁ k => by
      simp only [HasMaslovDegree, add_sub_add_right_eq_sub]⟩
  · refine ⟨fun h => ?_, fun h => h.add continuousOn_const⟩
    exact (h.sub (continuousOn_const (c := c.arg / Real.pi))).congr fun y _ => by simp
  · rw [AlternatingMap.smul_apply, smul_eq_mul, mul_ne_zero_iff_left hc, mul_add, Circle.exp_add,
      Circle.coe_mul, hs, norm_mul, Complex.ofReal_mul, mul_pow, mul_pow, mul_div_mul_comm]
    refine and_congr_right fun _ => Iff.trans ?_
      (mul_right_inj' (div_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hn)))
    exact iff_of_eq (congrArg (· = _) (mul_comm _ _))

end Checks
