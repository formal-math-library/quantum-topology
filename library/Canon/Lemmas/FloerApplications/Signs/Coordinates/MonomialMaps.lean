/-
Complex linear maps that keep the real vectors, and those with one real entry in each column.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate

/-!
# Monomial maps

A map of the complex coordinate space is monomial if it permutes the coordinates up to nonzero real
factors.  Along a continuous path of monomial maps the permutation and the signs of the factors do
not vary, so that the straight segments between two members consist of monomial maps.

## Main definitions

* `FarFloer.Signs.IsRealMap`: invertible complex linear maps that keep the real vectors.
* `FarFloer.Signs.IsMonomial`: the monomial maps.

## Main results

* `FarFloer.Signs.isMonomial_interpolate`: segments between members of a continuous path.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Topology

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- An invertible complex linear map that keeps the real vectors. -/
structure IsRealMap (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  isUnit : IsUnit A
  commute : Commute A (Gauge.mulI d)
  mem_realVectors : ∀ v ∈ realVectors d, A v ∈ realVectors d

/-- Products keep the real vectors. -/
theorem IsRealMap.mul (hA : IsRealMap A) (hB : IsRealMap B) : IsRealMap (A * B) :=
  ⟨hA.isUnit.mul hB.isUnit, hA.commute.mul_left hB.commute,
    fun v hv => hA.mem_realVectors _ (hB.mem_realVectors v hv)⟩

/-- Inverses keep the real vectors. -/
theorem IsRealMap.inverse (hA : IsRealMap A) : IsRealMap (Ring.inverse A) :=
  ⟨hA.isUnit.ringInverse, commute_inverse hA.commute hA.isUnit,
    fun _ hv => inverse_mem_realVectors hA.isUnit hA.mem_realVectors hv⟩

/-- Invertible real matrices keep the real vectors. -/
theorem isRealMap_ofMatrix {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) :
    IsRealMap (ofMatrix (M.map fun x : ℝ => (x : ℂ))) := by
  refine ⟨isUnit_ofMatrix ?_, commute_ofMatrix _, fun v hv k => ?_⟩
  · rw [show (M.map fun x : ℝ => (x : ℂ)).det = (M.det : ℂ) from (Complex.ofRealHom.map_det M).symm]
    exact_mod_cast hM
  · simp only [ofMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ => by simp [hv j]

/-- The map permutes the coordinates up to nonzero real factors. -/
def IsMonomial (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  ∃ (ρ : Equiv.Perm (Fin d)) (r : Fin d → ℝ), (∀ j, r j ≠ 0) ∧ ∀ w j, A w (ρ j) = r j * w j

/-- Monomial maps are complex linear and keep the real vectors. -/
theorem IsMonomial.isRealMap (hA : IsMonomial A) : IsRealMap A := by
  obtain ⟨ρ, r, hr, h⟩ := hA
  have hinj : Function.Injective A := fun v w e => funext fun j =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr j)) (by rw [← h, ← h, e])
  refine ⟨ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj,
    LinearMap.surjective_of_injective (f := A.toLinearMap) hinj⟩, ?_, fun v hv k => ?_⟩
  · ext v k
    obtain ⟨j, rfl⟩ := ρ.surjective k
    show A (Complex.I • v) (ρ j) = Complex.I * A v (ρ j)
    rw [h, h, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  · obtain ⟨j, rfl⟩ := ρ.surjective k
    simp [h, hv j]

/-- **Segments between monomial maps** of a continuous path are monomial. -/
theorem isMonomial_interpolate {P : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hP : Continuous P)
    (h : ∀ t, IsMonomial (P t)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t t' : ℝ) :
    IsMonomial ((1 - u) • P t + u • P t') := by
  choose ρ r hr h using h
  have h0 : ∀ s i j, i ≠ ρ s j → P s (Pi.single j 1) i = 0 := fun s i j hi => by
    obtain ⟨l, rfl⟩ := (ρ s).surjective i
    rw [h, Pi.single_eq_of_ne fun e => hi (by rw [e]), mul_zero]
  have h1 : ∀ s j, P s (Pi.single j 1) (ρ s j) = r s j := fun s j => by
    rw [h, Pi.single_eq_same, mul_one]
  -- the permutation and the signs do not vary
  have hloc : ∀ j, ρ t j = ρ t' j ∧ (0 < r t j ↔ 0 < r t' j) := fun j => by
    have hc : IsLocallyConstant fun s => (ρ s j, 0 < r s j) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
      have hcont : Continuous fun s' => (P s' (Pi.single j 1) (ρ s j)).re * r s j :=
        (Complex.continuous_re.comp ((continuous_apply (ρ s j)).comp
          (hP.clm_apply continuous_const))).mul continuous_const
      have hpos : 0 < (P s (Pi.single j 1) (ρ s j)).re * r s j := by
        rw [h1, Complex.ofReal_re]
        exact mul_self_pos.2 (hr s j)
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hpos)] with s' hs'
      have e : ρ s j = ρ s' j := by
        by_contra hne
        rw [h0 s' _ j hne, Complex.zero_re, zero_mul] at hs'
        exact lt_irrefl _ hs'
      rw [e, h1, Complex.ofReal_re] at hs'
      refine Prod.ext e.symm (propext ?_)
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs' with h' | h'
      · exact ⟨fun _ => h'.2, fun _ => h'.1⟩
      · exact ⟨fun h'' => absurd h'' h'.1.not_gt, fun h'' => absurd h'' h'.2.not_gt⟩
    have e := hc.apply_eq_of_preconnectedSpace t t'
    exact ⟨congrArg Prod.fst e, iff_of_eq (congrArg Prod.snd e)⟩
  refine ⟨ρ t, fun j => (1 - u) * r t j + u * r t' j, fun j e => ?_, fun w j => ?_⟩
  · have hu1 := sub_nonneg.2 hu.2
    rcases lt_or_gt_of_ne (hr t j) with h' | h'
    · have h'' : r t' j < 0 := lt_of_le_of_ne (not_lt.1 fun h3 => h'.not_gt ((hloc j).2.2 h3))
        (hr t' j)
      nlinarith [mul_nonneg hu1 (neg_nonneg.2 h'.le), mul_nonneg hu.1 (neg_nonneg.2 h''.le)]
    · have h'' := (hloc j).2.1 h'
      nlinarith [mul_nonneg hu1 h'.le, mul_nonneg hu.1 h''.le]
  · show ((1 - u) • P t w + u • P t' w) (ρ t j) = _
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h, (hloc j).1, h, Complex.real_smul,
      Complex.real_smul]
    push_cast
    ring

end FarFloer.Signs

end
