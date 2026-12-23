/-
Lemmas only: confined curves and tests of loops of frames in open parts.
-/
import Canon.Lemmas.BareCurves.PhaseSpinTest
import Canon.Lemmas.BareCurves.Value.OpenPush

/-!
# Confined curves in open parts

## Main results

* `BareCurves.IsOpenPart.isSpinTest`: the tests of loops of frames in an open part.
* `BareCurves.IsOpenPart.isConfined_preimage`: curves that are confined in the whole manifold are
  confined in an open part.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Orientation (𝓡 3) M'} {o : Orientation (𝓡 3) M}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X} {φ : X' → X} {ψ : M' → M}

namespace IsOpenPart

variable (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)
include h

/-- The loops of frames that close up in an open part. -/
theorem isSpinTest (hcl : IsSpinTest closes) : IsSpinTest closes' := by
  rw [show closes' = _ from funext fun c => propext (h.closes_iff c)]
  exact hcl.comp_pushMap h.contMDiff h.preserves

/-- **Confined curves** in an open part. -/
theorem isConfined_preimage (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
    {a ε : ℝ} (hε : 0 < ε) (hA : IsConfined σ J 𝒜 n K a ε)
    {𝒜' : Set (relativeHomology ℤ (univ : Set X') (range i') (subset_univ _) 2)}
    (h𝒜 : ∀ u : BareMap (range i'), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun →
      (∃ A ∈ 𝒜', HasClass (range i') u.toFun A) →
        ∃ A ∈ 𝒜, HasClass (range i) (h.push u).toFun A) :
    IsConfined σ' J' 𝒜' n (φ ⁻¹' K) a (min (ε / 4) (1 / 2)) := by
  intro u J₁ h1 h2 h3 h4
  obtain ⟨J₂, -, h6, h7⟩ :=
    h.exists_isHolomorphic_push hJ hσ (by positivity) (min_le_right _ _) h1 h2
  obtain ⟨h8, h9⟩ := hA (h.push u) J₂ (fun p => isWithin_mono hσ (by positivity)
    (by linarith [min_le_left (ε / 4) (1 / 2)]) (h6 p)) h7 h3 (h𝒜 u h2.1 h4)
  exact ⟨h8, (h.area_push h2.1).symm.trans_le h9⟩

end IsOpenPart

end BareCurves
