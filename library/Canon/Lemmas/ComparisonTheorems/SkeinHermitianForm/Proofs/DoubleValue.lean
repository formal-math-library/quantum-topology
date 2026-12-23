/-
The Hermitian form of the SO(3) theory pairs links of a handlebody to the invariant of its double.
-/
import Canon.FurtherNotions.SkeinHermitianForm.Proofs

/-!
# The Hermitian form and the invariant of the double

The Hermitian form of the `SO(3)` theory pairs two fillings of a surface to the invariant of the
closed manifold that the first and the mirror image of the second make.  For a handlebody `H` with
links `L₁` and `L₂` in it this manifold is the double `H ∪ -H`.

## Main results

* `WRT.isBHMVHermitianForm_iff_forall_double`: the condition on brackets with coloured meridians
  says that the form has these values.
-/

open scoped Manifold ContDiff
open BordismB ComparisonTheorems.SkeinHermitianForm Metric Skein

namespace WRT

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- **The Hermitian form is the one by gluing.**  The form `B` on the space of a Heegaard splitting
`S³ = H ∪_Σ H'` is the Hermitian form of the theory exactly when
`⟨[L₁], [L₂]⟩ = τ(H ∪_Σ -H, L₁ ∪ L̄₂)` for all framed links `L₁` and `L₂` in `H`: the invariant `τ`
of the double `N` of `H`, with `L₁` in the first copy `i₁` of `H` and `L₂` in the second, reversed
copy `i₂`. -/
theorem isBHMVHermitianForm_iff_forall_double (s : HeegaardSplitting oF g) {p : ℕ} (hp : Odd p)
    (hp3 : 3 ≤ p) {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * p))
    {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ} :
    IsBHMVHermitianForm s p A B ↔ ∀ (N : ClosedOrientedManifold 3)
      (i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier), IsHandlebodyDouble s N i₁ i₂ →
        ∀ (L₁ L₂ : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡 3) N.carrier) (z : ℂ),
          (K : Set N.carrier) = i₁ '' (Subtype.val '' (L₁ : Set s.lower)) ∪
              i₂ '' (Subtype.val '' (L₂ : Set s.lower)) →
            IsSurgeryValue p A (√p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ : ℝ) N.carrier
              N.orientation K z →
            B (BHMVSpace.ofLink s ℂ A L₁) (BHMVSpace.ofLink s ℂ A L₂) = z := by
  obtain ⟨B', hB', hG⟩ := exists_isBHMVHermitianForm s hp hp3 hA
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h.eq_of_cyclic hB' (exists_isMeridianSystem s) (exists_skeinOperator_ofLink_empty_eq s)]
    exact hG.2
  · exact IsGluingForm.eq ⟨hG.1, h⟩ hG ▸ hB'

end WRT
