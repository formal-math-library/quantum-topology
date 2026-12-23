/-
Imaginary units near a point, from quaternions without zeros.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Transporter

/-!
# Imaginary units near a point

A continuous map to the imaginary units has near every point the form `ψ⁻¹ i ψ`.

## Main results

* `FloerAnalysis.exists_spinor_nhds`: the map `ψ`.
-/

open scoped Quaternion Topology
open Set

namespace FloerAnalysis

/-- **Imaginary units near a point.** -/
theorem exists_spinor_nhds {Y : Type*} [TopologicalSpace Y] {V : Set Y} (hV : IsOpen V) {y : Y}
    (hy : y ∈ V) {u : Y → ℍ[ℝ]} (hu : ContinuousOn u V) (hu2 : ∀ x ∈ V, u x * u x = -1) :
    ∃ W ⊆ V, IsOpen W ∧ y ∈ W ∧ ∃ ψ : Y → ℍ[ℝ], ContinuousOn ψ W ∧
      ∀ x ∈ W, ψ x ≠ 0 ∧ ψ x * u x = (Complex.I : ℍ[ℝ]) * ψ x := by
  have hI : (Complex.I : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) = -1 := by
    rw [← Quaternion.coeComplex_mul, Complex.I_mul_I]
    exact map_neg Quaternion.ofComplex 1 |>.trans (congrArg _ (map_one Quaternion.ofComplex))
  obtain ⟨a, ha⟩ := exists_sub_mul_mul_ne_zero (hu2 y hy) (Complex.I : ℍ[ℝ])
  have hψ : ContinuousOn (fun x => a - (Complex.I : ℍ[ℝ]) * a * u x) V :=
    continuousOn_const.sub (continuousOn_const.mul hu)
  refine ⟨V ∩ (fun x => a - (Complex.I : ℍ[ℝ]) * a * u x) ⁻¹' {0}ᶜ, inter_subset_left,
    hψ.isOpen_inter_preimage hV isOpen_compl_singleton, ⟨hy, ha⟩, _, hψ.mono inter_subset_left,
    fun x hx => ⟨hx.2, ?_⟩⟩
  rw [sub_mul, mul_assoc (_ * a), hu2 x hx.1, mul_sub, ← mul_assoc, ← mul_assoc, hI]
  noncomm_ring

end FloerAnalysis
