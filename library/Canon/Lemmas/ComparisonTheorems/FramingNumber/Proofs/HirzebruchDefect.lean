/-
The Pontryagin number of a framing is its Hirzebruch defect.
-/
import Canon.FurtherNotions.FramingNumber.Proofs

/-!
# The Pontryagin number of a framing and the Hirzebruch defect

## Main results

* `ComparisonTheorems.FramingNumber.isFramingNumber_iff_isHirzebruchDefect`: the two numbers agree, for
  every four-manifold that computes the defect.
-/

open Manifold
open scoped ContDiff

namespace ComparisonTheorems.FramingNumber

/-- **The Pontryagin number of a framing is its Hirzebruch defect.**  Let `τ` be a smooth positive
framing of a closed oriented three-manifold.  The real number `p` is its Pontryagin number, given by
the curvature of a connection, if and only if it is the integer `p₁(TW; τ) - 3 sign W`, given by the
relative first Pontryagin class, for any one compact oriented four-manifold `W` that is bounded by
the three-manifold. -/
theorem isFramingNumber_iff_isHirzebruchDefect {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ)
    (W : BordismB.Bounding (𝓡 3) M o) {p : ℝ} :
    IsFramingNumber o τ p ↔ ∃ h : ℤ, IsHirzebruchDefect W τ h ∧ p = h := by
  obtain ⟨-, _, n, s, -, -, -, hdefect, -, hp⟩ :=
    isFramingNumber_iff_eq_hirzebruchDefect_proved hτ hsmooth W
  refine (hp p).trans ⟨fun h => ⟨n - 3 * s, (hdefect W _).2 rfl, by exact_mod_cast h⟩, ?_⟩
  rintro ⟨h, hh, rfl⟩
  exact_mod_cast (hdefect W h).1 hh

end ComparisonTheorems.FramingNumber
