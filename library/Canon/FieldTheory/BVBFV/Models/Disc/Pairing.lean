/-
The BV pairing of the residual fields of the disc.
-/
import Canon.FieldTheory.BVBFV.Models.Disc.Cohomology
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.FurtherNotions.BVBFV.DarbouxBasis

/-!
# The residual fields of the disc

On the closed disc whose circle carries the `A`-representation the residual fields have two
coordinates: the value of a constant, of degree `0`, and the integral of a two-form, of degree `-1`.
These are conjugate for the BV pairing, so the Laplacian is the mixed second derivative.

## Main definitions and results

* `BVBFV.ClosedDisc.pairing`: value times integral.
* `BVBFV.ClosedDisc.isResidualPairing_pairing`: it is the BV pairing.
* `BVBFV.ClosedDisc.laplacian_pairing`: its Laplacian.
-/

open Module FurtherNotions.OddSymplectic

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.ClosedDisc

/-- The value of the residual constant, zero on fields of other degrees. -/
def fieldValue (g : ℤ) : ResidualFields disc g →ₗ[ℝ] ℝ :=
  valueClass ∘ₗ compB disc g 0

/-- The integral of the residual two-form, zero on fields of other degrees. -/
def fieldIntegral (g : ℤ) : ResidualFields disc g →ₗ[ℝ] ℝ :=
  integralClass ∘ₗ compA disc g 2

/-- The value of one residual field times the integral of the other. -/
def pairing (g h : ℤ) : ResidualFields disc g →ₗ[ℝ] ResidualFields disc h →ₗ[ℝ] ℝ :=
  (fieldValue g).smulRight (fieldIntegral h) + (fieldIntegral g).smulRight (fieldValue h)

theorem pairing_apply (g h : ℤ) (v : ResidualFields disc g) (w : ResidualFields disc h) :
    pairing g h v w = fieldValue g v * fieldIntegral h w + fieldIntegral g v * fieldValue h w :=
  rfl

/-- The pairing of a constant with a two-form. -/
theorem classPairing_two_zero (y : disc.cohomologyB 0) (x : disc.cohomologyA 2) :
    classPairing disc 2 0 y x = valueClass y * integralClass x := by
  obtain ⟨β, rfl⟩ := classB_surjective disc _ y
  obtain ⟨α, rfl⟩ := classA_surjective disc _ x
  rw [classPairing_apply, wedgeIntegral_zero_two]

/-- One order of the BV pairing. -/
theorem orderedPairing_eq (g h : ℤ) (v : ResidualFields disc g) (w : ResidualFields disc h) :
    orderedPairing disc g h v w = fieldValue g v * fieldIntegral h w := by
  rw [orderedPairing_apply]
  refine (Finset.sum_eq_single_of_mem 2 (Finset.mem_range.2 (by norm_num)) fun p _ hp => ?_).trans
    ?_
  · rw [(subsingleton_cohomologyA hp).elim (compA disc h p w) 0, map_zero, mul_zero]
  · refine (congrArg (_ * ·) (classPairing_two_zero (compB disc g 0 v) (compA disc h 2 w))).trans ?_
    norm_num
    rfl

/-- **The BV pairing of the disc** is value times integral. -/
theorem isResidualPairing_pairing : IsResidualPairing disc pairing := by
  have h : pairing = residualPairing disc := by
    funext g h
    refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    rw [residualPairing_apply, orderedPairing_eq, orderedPairing_eq, pairing_apply, mul_comm
      (fieldIntegral g v)]
  exact h ▸ isResidualPairing_residualPairing disc

/-- The constant one as a residual field. -/
def fieldOne : ResidualFields disc ((1 : ℕ) - 1 - (0 : ℕ)) :=
  residualB disc 0 (disc.classB 0 constantOne)

/-- The area form as a residual field. -/
def fieldArea : ResidualFields disc (1 - (2 : ℕ)) :=
  residualA disc 2 (disc.classA 2 areaForm)

theorem fieldValue_fieldOne : fieldValue _ fieldOne = 1 :=
  (congrArg valueClass (compB_residualB_self disc 0 _)).trans (valueClass_classB constantOne)

theorem fieldIntegral_fieldOne : fieldIntegral _ fieldOne = 0 :=
  (congrArg integralClass (compA_residualB disc 0 2 _)).trans (map_zero _)

theorem fieldValue_fieldArea : fieldValue _ fieldArea = 0 :=
  (congrArg valueClass (compB_residualA disc 2 0 _)).trans (map_zero _)

theorem fieldIntegral_fieldArea : fieldIntegral _ fieldArea = 1 :=
  (congrArg integralClass (compA_residualA_self disc 2 _)).trans
    ((integralClass_classA areaForm).trans integral_area)

/-- Value and integral determine a residual field. -/
theorem eq_zero_of_fieldValue {g : ℤ} {v : ResidualFields disc g} (h₁ : fieldValue g v = 0)
    (h₂ : fieldIntegral g v = 0) : v = 0 :=
  isResidualPairing_pairing.isOddSymplectic.2.2.2.2 g v fun h w => by
    rw [pairing_apply, h₁, h₂, zero_mul, zero_mul, add_zero]

/-- **The constant one and the area form are conjugate.** -/
theorem isDarbouxBasis_pairing :
    IsDarbouxBasis pairing (fun _ : Unit => fieldOne) (fun _ => fieldArea) fun _ => 1 where
  degree _ := by norm_num
  sign _ := Or.inl rfl
  pairing _ _ := by
    rw [pairing_apply, fieldValue_fieldOne, fieldIntegral_fieldArea, fieldIntegral_fieldOne]
    simp
  pairing_left _ _ := by
    rw [pairing_apply, fieldIntegral_fieldOne, mul_zero, zero_mul, add_zero]
  pairing_right _ _ := by
    rw [pairing_apply, fieldValue_fieldArea, mul_zero, zero_mul, add_zero]
  span g := by
    refine top_le_iff.1 fun v _ => ?_
    by_cases h₀ : g = (1 : ℕ) - 1 - (0 : ℕ)
    · subst h₀
      have h : v - fieldValue _ v • fieldOne = 0 := eq_zero_of_fieldValue (by
        rw [map_sub, map_smul, fieldValue_fieldOne, smul_eq_mul, mul_one, sub_self]) (by
        rw [fieldIntegral, LinearMap.comp_apply, compA, dif_neg (by norm_num),
          LinearMap.zero_apply, map_zero])
      rw [sub_eq_zero.1 h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), Or.inl rfl⟩)
    · by_cases h₁ : g = 1 - (2 : ℕ)
      · subst h₁
        have h : v - fieldIntegral _ v • fieldArea = 0 := eq_zero_of_fieldValue (by
          rw [fieldValue, LinearMap.comp_apply, compB, dif_neg (by norm_num),
            LinearMap.zero_apply, map_zero]) (by
          rw [map_sub, map_smul, fieldIntegral_fieldArea, smul_eq_mul, mul_one, sub_self])
        rw [sub_eq_zero.1 h]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), Or.inr rfl⟩)
      · rw [eq_zero_of_fieldValue (v := v) (by
          rw [fieldValue, LinearMap.comp_apply, compB, dif_neg (by push_cast at h₀ ⊢; omega),
            LinearMap.zero_apply, map_zero]) (by
          rw [fieldIntegral, LinearMap.comp_apply, compA, dif_neg (by push_cast at h₁ ⊢; omega),
            LinearMap.zero_apply, map_zero])]
        exact Submodule.zero_mem _

/-- **The BV Laplacian of the disc** is the second derivative in the value and the integral. -/
theorem laplacian_pairing {B : GradedSpace.{0}}
    {f : List ((GradedSpace.ofDegrees (ResidualFields disc)).prod B).Point → ℂ}
    (hf : f ∈ formalFunctionals _ ℂ)
    (l : List ((GradedSpace.ofDegrees (ResidualFields disc)).prod B).Point) :
    laplacian pairing f l = f (leftPoint B fieldArea :: leftPoint B fieldOne :: l) := by
  rw [isDarbouxBasis_pairing.laplacian_eq isResidualPairing_pairing.isOddSymplectic hf,
    Fintype.sum_unique, map_one, one_smul]
  rfl

end BVBFV.ClosedDisc
