/-
Heights of the reversed sutured manifold, and the compressed height below.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Compressed
import Canon.Lemmas.Sutured.CornerCoordinates
import Canon.Lemmas.Sutured.Reversal

/-!
# Reversed heights

Balance, coordinates across the annuli and sided heights pass to the reversed sutured manifold,
the coordinate and the height with a minus sign.  So what is proved for `R₊` holds for `R₋`.

## Main results

* `Sutured.SuturedManifold.IsReversal.isBalanced`: the reversal of a balanced one is balanced.
* `Sutured.NotTaut.IsCoordinate.reversal`, `Sutured.NotTaut.IsSidedHeight.reversal`.
* `Sutured.NotTaut.exists_compressed_height_rMinus`: the compressed height for a loop of `R₋`.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

section Reversal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o o' : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}

/-- The reversal of a balanced sutured manifold is balanced. -/
theorem SuturedManifold.IsReversal.isBalanced (h : γ.IsReversal γ') (hγ : γ.IsBalanced) :
    γ'.IsBalanced := by
  refine ⟨hγ.1, ?_, h.annuli_eq ▸ hγ.2.2⟩
  rw [h.rPlus_eq, h.rMinus_eq]
  exact hγ.2.1.symm

namespace NotTaut

/-- The negated coordinate is one for the reversal. -/
theorem IsCoordinate.reversal {T : (𝓡∂ 3).boundary M → ℝ} (hT : IsCoordinate γ T)
    (h : γ.IsReversal γ') : IsCoordinate γ' fun y => -T y where
  contMDiff := contDiff_neg.contMDiff.comp hT.contMDiff
  apply_collar i' p := by
    obtain ⟨i, hi⟩ := h.exists_collar i'
    rw [show γ'.collarToBoundary i' p = γ.collarToBoundary i (p.1, -p.2) from
      Subtype.ext (hi p.1 p.2), hT.apply_collar, saturate_neg, neg_neg]
  one_lt y hy := by
    rw [h.rPlus_eq, h.annuli_eq] at hy
    linarith [hT.lt_neg_one y hy]
  lt_neg_one y hy := by
    rw [h.rMinus_eq, h.annuli_eq] at hy
    linarith [hT.one_lt y hy]

/-- The negative of a sided height is sided for the reversal. -/
theorem IsSidedHeight.reversal {G : M → ℝ} (hG : IsSidedHeight γ G) (h : γ.IsReversal γ') :
    IsSidedHeight γ' fun x => -G x :=
  ⟨hG.toIsRegularHeight.neg,
    fun x hx => neg_lt_zero.2 (hG.pos_of_mem x (h.rMinus_eq ▸ hx)),
    fun x hx => neg_pos.2 (hG.neg_of_mem x (h.rPlus_eq ▸ hx))⟩

end NotTaut

end Reversal

namespace NotTaut

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **The compressed height below.**  A loop of `R₋` that is essential there and null-homotopic
in the manifold gives a straight sided height whose zero level has Euler characteristic two more
than `R₋`, its parts away from the boundary having Euler characteristic at most zero. -/
theorem exists_compressed_height_rMinus (hγ : γ.IsBalanced)
    {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} (hc : IsCollar c)
    {T : (𝓡∂ 3).boundary M → ℝ} (hTc : IsCoordinate γ T) (ℓ : C(Circle, γ.rMinus))
    (hnull : ((⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, M)).comp ℓ).Nullhomotopic)
    (hne : ¬ ℓ.Nullhomotopic) {χ : ℤ} (hχ : Canon.HasEulerChar γ.rMinus χ) :
    ∃ G : M → ℝ, IsSidedHeight γ G ∧ IsStraight c G (fun y => Profile.rise (T y)) ∧
      Canon.HasEulerChar (G ⁻¹' {0}) (χ + 2) ∧
      ∀ U ⊆ G ⁻¹' {0}, IsClosed U → (∃ O, IsOpen O ∧ U = G ⁻¹' {0} ∩ O) →
        Disjoint U ((𝓡∂ 3).boundary M) → ∃ χ', Canon.HasEulerChar U χ' ∧ χ' ≤ 0 := by
  have h := γ.isReversal_reversed
  obtain ⟨G, hG, ⟨δ, hδ, hu⟩, hGχ, hparts⟩ := exists_compressed_height (γ := γ.reversed)
    (h.isBalanced hγ) hc (hTc.reversal h) ℓ hnull hne hχ
  have hzero : (fun x => -G x) ⁻¹' {0} = G ⁻¹' {0} := Set.ext fun x => neg_eq_zero
  refine ⟨fun x => -G x, hG.reversal h.symm, ⟨δ, hδ, fun q hq => ?_⟩, ?_, ?_⟩
  · show -G (c q) = Profile.rise (T q.2)
    rw [hu q hq]
    show -Profile.rise (-T q.2) = Profile.rise (T q.2)
    rw [rise_neg, neg_neg]
  · rw [hzero]
    exact hGχ
  · rw [hzero]
    exact hparts

end NotTaut

end Sutured
