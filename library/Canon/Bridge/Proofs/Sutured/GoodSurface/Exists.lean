/-
One step from a nice surface towards a good one, and the induction.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.ShearDecomposition
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Angle
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.GoodBend

/-!
# Removing the bad curves

A finger move in a thin window around bad curves keeps the decomposition and the outer classes and
leaves fewer bad curves.  So when such windows can always be found, finitely many finger moves
make the surface good.

## Main results

* `Sutured.GoodSurface.Window.exists_bent`: one step.
* `Sutured.GoodSurface.exists_isGood_of_windows`: the induction.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'}

/-- **One step:** the finger move in a thin window around bad curves. -/
theorem Window.exists_bent (hγ : γ.IsBalanced) {S : DecomposingSurface γ} (W : Window S)
    (hw : W.width ≤ fingerWidth) (hW : W.IsAroundBadCurves)
    (hne : ∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty)
    (hdec : S.IsDecomposition γ') :
    ∃ S' : DecomposingSurface γ,
      (∀ x : S'.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S'.Surface).Nonempty) ∧
        badCurves S' ⊂ badCurves S ∧ (HasReachingCurves S → HasReachingCurves S') ∧
        S'.IsDecomposition γ' ∧ ∀ s, S'.IsOuter s ↔ S.IsOuter s := by
  obtain ⟨B, h, hlt, hreach, -⟩ := W.exists_goodBend hγ.tori_eq_empty hw hW
  obtain ⟨θ, hθ⟩ := W.exists_isAngle
  exact ⟨S.withTube _ h, hne, hlt, hreach, B.isDecomposition_moved hγ h hdec,
    fun s => B.isOuter_moved_iff h hγ.tori_eq_empty hθ⟩

/-- **The induction:** when every surface with bad curves and reaching curves can be given a thin
window around bad curves, a surface with reaching curves can be made good. -/
theorem exists_isGood_of_windows (hγ : γ.IsBalanced)
    (hwin : ∀ S : DecomposingSurface γ, HasReachingCurves S → (badCurves S).Nonempty →
      S.IsDecomposition γ' → ∃ (S₁ : DecomposingSurface γ) (W : Window S₁),
        ((∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty) →
          ∀ x : S₁.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S₁.Surface).Nonempty) ∧
        (badCurves S₁).ncard ≤ (badCurves S).ncard ∧ HasReachingCurves S₁ ∧
        S₁.IsDecomposition γ' ∧ (∀ s, S₁.IsOuter s ↔ S.IsOuter s) ∧
        W.width ≤ fingerWidth ∧ W.IsAroundBadCurves)
    (S : DecomposingSurface γ)
    (hne : ∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty)
    (hR : HasReachingCurves S) (hdec : S.IsDecomposition γ') :
    ∃ S' : DecomposingSurface γ, S'.IsGood ∧ S'.IsDecomposition γ' ∧
      ∀ s, S'.IsOuter s ↔ S.IsOuter s := by
  induction hn : (badCurves S).ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases (badCurves S).eq_empty_or_nonempty with hb | hb
    · exact ⟨S, (isGood_iff_badCurves_eq_empty S).2 ⟨hne, hb⟩, hdec, fun _ => Iff.rfl⟩
    obtain ⟨S₁, W, hne₁, hle, hR₁, hdec₁, hout₁, hw, hW⟩ := hwin S hR hb hdec
    obtain ⟨S₂, hne₂, hlt, hR₂, hdec₂, hout₂⟩ := W.exists_bent hγ hw hW (hne₁ hne) hdec₁
    obtain ⟨S', hgood, hdec', hout'⟩ :=
      ih _ (lt_of_lt_of_le (Set.ncard_lt_ncard hlt (finite_badCurves S₁)) (hle.trans hn.le)) S₂
        hne₂ (hR₂ hR₁) hdec₂ rfl
    exact ⟨S', hgood, hdec', fun s => (hout' s).trans ((hout₂ s).trans (hout₁ s))⟩

end Sutured.GoodSurface
