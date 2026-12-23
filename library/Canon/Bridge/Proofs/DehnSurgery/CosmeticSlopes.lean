/-
The elementary constraints on a purely cosmetic pair of slopes.
-/
import Canon.Bridge.Proofs.DehnSurgery.GordonLuecke
import Canon.Lemmas.DehnSurgery.SameOrder

/-!
# Two slopes with homeomorphic surgeries

For a non-trivial knot of the 3-sphere, two different slopes whose surgeries are homeomorphic are
both rational, non-zero, and have numerators equal up to sign.

## Main results

* `Manifold3.IsOrientedDehnSurgery.cosmetic_slopes`
* `Manifold3.IsOrientedDehnSurgery.exists_same_numerator`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace Manifold3

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q p' q' : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- Two different slopes with homeomorphic surgeries on a non-trivial knot are rational and
non-zero, and their numerators are equal up to sign. -/
theorem IsOrientedDehnSurgery.cosmetic_slopes
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oM)
    (h' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p') (fun _ => q') oM')
    (hT : T.IsZeroFramed) (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (hne : p * q' ≠ p' * q)
    (e : M ≃ₜ M') : p ≠ 0 ∧ q ≠ 0 ∧ q' ≠ 0 ∧ (p' = p ∨ p' = -p) := by
  have hS := h.nonempty_homeomorph_sphere_iff hT hK
  have hS' := h'.nonempty_homeomorph_sphere_iff hT hK
  have hq : q = 0 ↔ q' = 0 :=
    ⟨fun h0 => let ⟨g⟩ := hS.2 h0; hS'.1 ⟨e.symm.trans g⟩,
      fun h0 => let ⟨g⟩ := hS'.2 h0; hS.1 ⟨e.trans g⟩⟩
  have hp : p'.natAbs = p.natAbs := (h.natAbs_eq_of_homeomorph h' hT e).symm
  refine ⟨?_, fun h0 => hne (by simp [h0, hq.1 h0]), fun h0 => hne (by simp [h0, hq.2 h0]),
    Int.natAbs_eq_natAbs_iff.1 hp⟩
  rintro rfl
  exact hne (by simp [Int.natAbs_eq_zero.1 (hp.trans Int.natAbs_zero)])

/-- The second of two such slopes can be written with the numerator of the first; the
denominators then differ. -/
theorem IsOrientedDehnSurgery.exists_same_numerator
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oM)
    (h' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p') (fun _ => q') oM')
    (hT : T.IsZeroFramed) (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (hne : p * q' ≠ p' * q)
    (e : M ≃ₜ M') : p ≠ 0 ∧ q ≠ 0 ∧ ∃ r : ℤ, r ≠ 0 ∧ r ≠ q ∧ (p' : ℚ) / q' = (p : ℚ) / r ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => r) oM' := by
  obtain ⟨hp, hq, hq', rfl | rfl⟩ := h.cosmetic_slopes h' hT hK hne e
  · exact ⟨hp, hq, q', hq', fun hr => hne (hr ▸ rfl), rfl, h'⟩
  · exact ⟨hp, hq, -q', neg_ne_zero.2 hq', fun hr => hne (by rw [← hr]; ring),
      by push_cast; rw [neg_div, div_neg],
      h'.neg_coefficients fun _ => Or.inr ⟨(neg_neg p).symm, rfl⟩⟩

end Manifold3
