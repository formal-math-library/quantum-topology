/-
Forms smooth on pairs of points are the smooth forms on the two-point space.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Coordinates
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Criterion
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Distinct
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Lift

/-!
# Smooth forms on the compactified configuration space of two points

A form on the pairs of points of a manifold `M` with boundary, read in the coordinates of nearby
pairs, is smooth up to vanishing scales (`BVBFV.IsSmoothOnTwoPoints`) if and only if it extends from
the pairs of distinct points to a smooth form on the manifold with corners `C₂(M)`.

## Main results

* `BVBFV.isSmoothOnTwoPoints_iff_exists_isSmoothForm`: the equivalence.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n q : ℕ} {P : PolarisedManifold n}

/-- The map from the two-point space to the pairs of points is a blow-down of pairs. -/
theorem isPairBlowDown_blowDown :
    IsPairBlowDown (P := P) (twoPointModel n) (TwoPointSpace.blowDown n P.M) where
  contMDiff := TwoPointSpace.contMDiff_blowDown n P.M
  dense := TwoPointSpace.dense_blowDown_preimage n P.M
  exists_inverse z hz := by
    obtain ⟨ℓ, hℓ⟩ := TwoPointSpace.exists_blowDown_inverse (n := n) hz
    obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 hℓ
    exact ⟨U, ℓ, hUo, hzU, fun y hy => (hU y hy).1, fun y hy => (hU y hy).2⟩
  exists_section c hc := by
    obtain ⟨x₀, σ, hσ, h⟩ := TwoPointSpace.exists_nearbyPair c hc
    exact ⟨x₀, univ, σ, isOpen_univ, mem_univ _, hσ.contDiffOn, fun z hz => h z hz.2⟩
  exists_lift x₀ _ ha h0 := TwoPointSpace.exists_lift x₀ ha h0

/-- **Smoothness on the two-point space.** A form on the pairs of points of `M` is smooth on the
two-point space, in the coordinates of nearby pairs, if and only if its pull-back to the points of
`C₂(M)` over the pairs of distinct points extends to a smooth form on `C₂(M)`. -/
theorem isSmoothOnTwoPoints_iff_exists_isSmoothForm {η : P.PairForm q} :
    IsSmoothOnTwoPoints P η ↔
      ∃ θ : (c : TwoPointSpace n P.M) → TangentSpace (twoPointModel n) c [⋀^Fin q]→L[ℝ] ℝ,
        Manifold.IsSmoothForm (twoPointModel n) θ ∧
          ∀ c, (TwoPointSpace.blowDown n P.M c).1 ≠ (TwoPointSpace.blowDown n P.M c).2 →
            θ c = Manifold.pullback (twoPointModel n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
              (TwoPointSpace.blowDown n P.M) η c :=
  isPairBlowDown_blowDown.isSmoothOnTwoPoints_iff

end BVBFV
