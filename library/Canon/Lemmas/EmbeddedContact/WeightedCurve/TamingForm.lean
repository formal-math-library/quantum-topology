/-
The energy of holomorphic currents is not negative.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Pieces

/-!
# The energy of currents

For a tamed almost complex structure the exterior derivative of the contact form is not negative on
complex lines. So the action of the negative ends of a current is at most that of the positive ones.

## Main results

* `EmbeddedContact.IsTamedStructure.extDeriv_nonneg`: the sign on complex lines.
* `EmbeddedContact.IsHolomorphicMap.tamingDensity_nonneg`: the sign on holomorphic maps.
* `EmbeddedContact.IsTiledCurrent.action_le`: the actions of the ends of a current.
-/

open scoped Manifold ContDiff
open Set MeasureTheory FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}

/-- The exterior derivative of the form is not negative on complex lines. -/
theorem IsTamedStructure.extDeriv_nonneg (hX : IsTamedStructure α X) (x : M) (w : ℝ × Space) :
    0 ≤ Manifold.extDeriv (𝓡 3) α x ![w.2, (X x w).2] := by
  by_cases h : ∃ c : ℝ, w.2 = c • (X x (1, 0)).2
  · obtain ⟨c, hc⟩ := h
    have h1 := (hX.apply_height x).2.2 (X x w).2
    rw [hc]
    exact (((Manifold.extDeriv (𝓡 3) α x).vecCons_smul ..).trans
      ((congrArg (c • ·) h1).trans (smul_zero c))).ge
  · exact (hX.extDeriv_pos x w (not_exists.1 h)).le

/-- The energy density of a holomorphic map is not negative. -/
theorem IsHolomorphicMap.tamingDensity_nonneg (hX : IsTamedStructure α X) {U : Set ℂ}
    {φ : ℂ → ℝ × M} (hφ : IsHolomorphicMap X U φ) {ζ : ℂ} (hζ : ζ ∈ U) :
    0 ≤ tamingDensity α 0 1 φ ζ := by
  have h1 := hφ.2 ζ hζ 1
  rw [mul_one] at h1
  simp only [tamingDensity, tamingForm, h1, Pi.zero_apply, zero_mul, zero_add, Pi.one_apply,
    one_mul]
  exact hX.extDeriv_nonneg _ _

variable {p m : Set M →₀ ℕ} {S : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ} {N : ℕ} {d : Fin N → ℕ}
  {A : Fin N → Set ℂ} {φ : Fin N → ℂ → ℝ × M}

/-- **The action of the negative ends** of a current is at most that of the positive ones. -/
theorem IsTiledCurrent.action_le (hX : IsTamedStructure α X)
    (h : IsTiledCurrent d A φ α X p m S c) : action α m ≤ action α p := by
  have h1 := (h.pieceIntegral_eq 1 1 1 contDiff_const (.of_forall fun _ => rfl)
    (.of_forall fun _ => rfl)).2
  rw [one_mul, one_mul] at h1
  refine sub_nonneg.1 (h1 ▸ Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
    (setIntegral_nonneg (h.measurableSet j) fun ζ hζ => ?_))
  obtain ⟨U, hU, hA, -, hφ⟩ := h.exists_isHolomorphicMap j
  have h2 : (fun x : ℝ × M => deriv (1 : ℝ → ℝ) x.1) = 0 := by
    ext x
    simp
  rw [h2]
  exact hφ.tamingDensity_nonneg hX (hA hζ)

end EmbeddedContact
