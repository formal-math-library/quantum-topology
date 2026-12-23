/-
Almost complex structures as conjugates of one of them.
-/
import Canon.Lemmas.BareCurves.ConjugateStructures
import Canon.Lemmas.BareCurves.StructureNorm

/-!
# Coefficients of almost complex structures

If the sum of two complex structures of a vector space is invertible, they are conjugates by the sum
of the identity and a coefficient, which depends smoothly on them.  So near one structure the others
are an open set in a vector space.

## Main definition

* `BareCurves.coefficient`: the coefficient.

## Main results

* `BareCurves.conjugateStructure_coefficient`: it gives the structure back.
* `BareCurves.contMDiffAt_coefficient`: it is smooth.
-/

open Bundle Filter Manifold SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A A' B B' J : E →L[ℝ] E}

/-- The structure `B` is the conjugate of the structure `A` by `1 + coefficient A B`. -/
def coefficient (A B : E →L[ℝ] E) : E →L[ℝ] E :=
  Ring.inverse (A + B) * (A - B)

/-- The conjugate by the coefficient of a structure is this structure. -/
theorem conjugateStructure_coefficient (hA : A * A = -1) (hB : B * B = -1) (h : IsUnit (A + B)) :
    conjugateStructure A (coefficient A B) = B := by
  obtain ⟨u, hu⟩ := h
  have h1 : 1 + coefficient A B = ↑u⁻¹ * (A + A) := by
    rw [coefficient, ← hu, Ring.inverse_unit, ← u.inv_mul, ← mul_add, hu]
    congr 1
    abel
  have h2 : IsUnit (A + A) := by
    refine ⟨⟨A + A, -(1 / 2 : ℝ) • A, ?_, ?_⟩, rfl⟩ <;>
      simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hA] <;> module
  have h3 : SemiconjBy (u : E →L[ℝ] E) B A := by
    rw [SemiconjBy, hu, add_mul, mul_add, hA, hB, add_comm]
  refine ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ (h1 ▸ u⁻¹.isUnit.mul h2)).2 ?_).symm
  rw [h1, ← mul_assoc, ← h3.units_inv_symm_left.eq, mul_assoc, mul_assoc, mul_add, add_mul]

/-- Coefficients in other coordinates. -/
theorem coefficient_conj (T : E ≃L[ℝ] E) (A B : E →L[ℝ] E) :
    coefficient ((T : E →L[ℝ] E) ∘L A ∘L (T.symm : E →L[ℝ] E))
      ((T : E →L[ℝ] E) ∘L B ∘L (T.symm : E →L[ℝ] E)) =
    (T : E →L[ℝ] E) ∘L coefficient A B ∘L (T.symm : E →L[ℝ] E) := by
  show coefficient (T.conjContinuousAlgEquiv A) (T.conjContinuousAlgEquiv B) =
    T.conjContinuousAlgEquiv (coefficient A B)
  simp only [coefficient, map_add, map_mul, map_sub, map_ringInverse]

section Norm

variable {p : Seminorm ℝ E} {a b η : ℝ}

/-- Conjugation by a map that is close to the identity moves a bounded map little. -/
theorem mul_conjugateStructure_sub_le (hB : IsUnit (1 + B)) (ha : 0 ≤ a) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) (hA : ∀ v, p (A v) ≤ a * p v) (hB' : ∀ v, p (B v) ≤ η * p v) (v : E) :
    (1 - η) * p ((conjugateStructure A B - A) v) ≤ 2 * a * η * p v := by
  obtain ⟨w, rfl⟩ : ∃ w, w + B w = v :=
    ⟨Ring.inverse (1 + B) v, congrArg (· v) (Ring.mul_inverse_cancel _ hB)⟩
  have h2 : (conjugateStructure A B - A) (w + B w) = B (A w) - A (B w) := by
    have h3 : Ring.inverse (1 + B) (w + B w) = w :=
      congrArg (· w) (Ring.inverse_mul_cancel _ hB)
    show (A (Ring.inverse (1 + B) (w + B w)) + B (A (Ring.inverse (1 + B) (w + B w)))) -
      A (w + B w) = _
    rw [h3, map_add]
    abel
  have h3 : (1 - η) * p w ≤ p (w + B w) := by
    have h4 := map_sub_le_add p (w + B w) (B w)
    rw [add_sub_cancel_right] at h4
    linarith [hB' w]
  have h4 : p (B (A w) - A (B w)) ≤ 2 * a * η * p w :=
    (map_sub_le_add p _ _).trans ((add_le_add
      ((hB' _).trans (mul_le_mul_of_nonneg_left (hA w) h0))
      ((hA _).trans (mul_le_mul_of_nonneg_left (hB' w) ha))).trans_eq (by ring))
  rw [h2]
  calc _ ≤ (1 - η) * (2 * a * η * p w) := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h1)
    _ = 2 * a * η * ((1 - η) * p w) := by ring
    _ ≤ _ := by gcongr

variable (hJ : ∀ v, p (J v) = p v)
include hJ

/-- Sums of two structures near `J` are bounded below. -/
theorem mul_le_add_apply (hA : ∀ v, p ((A - J) v) ≤ a * p v) (hB : ∀ v, p ((B - J) v) ≤ b * p v)
    (v : E) : (2 - a - b) * p v ≤ p ((A + B) v) := by
  have h1 : p ((2 : ℝ) • J v) = 2 * p v := by
    rw [map_smul_eq_mul, hJ, Real.norm_of_nonneg two_pos.le]
  have h2 : (2 : ℝ) • J v = (A + B) v - ((A - J) v + (B - J) v) := by
    simp only [add_apply, sub_apply]
    module
  rw [h2] at h1
  have h3 := map_sub_le_add p ((A + B) v) ((A - J) v + (B - J) v)
  have h4 := map_add_le_add p ((A - J) v) ((B - J) v)
  linarith [hA v, hB v]

variable [FiniteDimensional ℝ E] (hp : ∀ v, p v = 0 → v = 0)
include hp

/-- Sums of two structures near `J` are invertible. -/
theorem isUnit_add (hab : a + b < 2) (hA : ∀ v, p ((A - J) v) ≤ a * p v)
    (hB : ∀ v, p ((B - J) v) ≤ b * p v) : IsUnit (A + B) :=
  isUnit_of_le hp (by linarith : 0 < 2 - a - b) (mul_le_add_apply hJ hA hB)

/-- The coefficients of structures near `J` are small. -/
theorem mul_coefficient_le (hb : b < 2) (hB : ∀ v, p ((B - J) v) ≤ b * p v) (v : E) :
    (2 - b) * p (coefficient J B v) ≤ b * p v := by
  have h0 (v : E) : p ((J - J) v) ≤ 0 * p v := by simp
  have h1 : (J + B) (coefficient J B v) = (J - B) v :=
    congrArg (· v) (Ring.mul_inverse_cancel_left _ _ (isUnit_add hJ hp (by simpa) h0 hB))
  have h2 := mul_le_add_apply hJ h0 hB (coefficient J B v)
  rw [h1, sub_zero, show (J - B) v = -(B - J) v by simp, map_neg_eq_map] at h2
  exact h2.trans (hB v)

/-- Coefficients depend continuously on the structures. -/
theorem coefficient_sub_le (h0 : 0 ≤ η) (hη : η ≤ 1 / 4) (hB : ∀ v, p ((B - J) v) ≤ 1 / 4 * p v)
    (hA' : ∀ v, p ((A' - J) v) ≤ η * p v) (hB' : ∀ v, p ((B' - B) v) ≤ η * p v) (v : E) :
    p ((coefficient A' B' - coefficient J B) v) ≤ 2 * η * p v := by
  have h1 (v : E) : p ((B' - J) v) ≤ (1 / 4 + η) * p v := by
    have h2 := map_add_le_add p ((B' - B) v) ((B - J) v)
    rw [← add_apply, sub_add_sub_cancel] at h2
    linarith [hB v, hB' v]
  have h2 : (A' + B') (coefficient A' B' v) = (A' - B') v := congrArg (· v)
    (Ring.mul_inverse_cancel_left _ _ (isUnit_add hJ hp (by linarith) hA' h1))
  have h3 : (J + B) (coefficient J B v) = (J - B) v :=
    congrArg (· v) (Ring.mul_inverse_cancel_left _ _ (isUnit_add hJ hp (a := 0) (by norm_num)
      (by simp) hB))
  have h4 : (A' + B') ((coefficient A' B' - coefficient J B) v) = (A' - J) v - (B' - B) v -
      ((A' - J) (coefficient J B v) + (B' - B) (coefficient J B v)) := by
    rw [sub_apply (coefficient A' B'), map_sub, h2]
    have h5 : (A' + B') (coefficient J B v) = (J - B) v +
        ((A' - J) (coefficient J B v) + (B' - B) (coefficient J B v)) := by
      rw [← h3]
      simp only [add_apply, sub_apply]
      abel
    rw [h5]
    simp only [sub_apply]
    abel
  have h5 := mul_le_add_apply hJ hA' h1 ((coefficient A' B' - coefficient J B) v)
  rw [h4] at h5
  have h6 := mul_coefficient_le hJ hp (by norm_num) hB v
  have h7 := map_sub_le_add p ((A' - J) v - (B' - B) v)
    ((A' - J) (coefficient J B v) + (B' - B) (coefficient J B v))
  have h8 := map_sub_le_add p ((A' - J) v) ((B' - B) v)
  have h9 := map_add_le_add p ((A' - J) (coefficient J B v)) ((B' - B) (coefficient J B v))
  have h10 := apply_nonneg p ((coefficient A' B' - coefficient J B) v)
  have h11 := mul_le_mul_of_nonneg_left h6 h0
  have h12 := mul_nonneg h0 (apply_nonneg p v)
  nlinarith [hA' v, hB' v, hA' (coefficient J B v), hB' (coefficient J B v)]

end Norm

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {F H Y : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace Y] [ChartedSpace H Y]

/-- **The coefficients** of two structures depend smoothly on them. -/
theorem contMDiffAt_coefficient {A B : Y → EndoField E X} {q : Y × X}
    (hA : ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) q)
    (hB : ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (B q.1 q.2)) q)
    (hu : IsUnit (structureAt (A q.1) q.2 + structureAt (B q.1) q.2 : E →L[ℝ] E)) :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (coefficient (E := E) (A q.1 q.2) (B q.1 q.2))) q := by
  have := FiniteDimensional.complete ℝ E
  refine StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := coefficient) coefficient_conj
    (fun T => ?_) hA hB
  obtain ⟨g, hg⟩ := (MulEquiv.isUnit_map T.conjContinuousAlgEquiv).2 hu
  rw [map_add] at hg
  exact ContDiffAt.mul (ContDiffAt.comp (g := Ring.inverse)
    (f := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1 + p.2) _ (hg ▸ contDiffAt_ringInverse ℝ g)
      (by fun_prop)) (by fun_prop)

end BareCurves
